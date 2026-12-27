//! Generic weighted-threshold quorum and batch verification for BLINCS signatures.
//!
//! Designed for any multi-party approval workflow (threshold multisigs, release sign-offs,
//! governance votes, or BFT quorums):
//! - exact overflow-free `u128` threshold arithmetic across all `0..=u128::MAX`
//! - upfront `O(1)` header, bounds, and duplicate pre-screening before hashing any message bytes
//! - descending-weight scheduling using the Lean-verified [`verify_parsed_with`] engine
//! - dual-direction short-circuiting (stops as soon as quorum is guaranteed met or impossible)
//! - `#![no_std]` zero-allocation entry point ([`verify_quorum_no_alloc`]) and all-valid batch helper
//!   ([`verify_batch`])

use crate::VerifyingKey;
use crate::shape::{MAX_CTX_LEN, VERIFYING_KEY_LEN};
use crate::verified_path::{ParsedHeader, parse_and_validate_header, verify_parsed_with};

/// Weighted approval threshold evaluated in exact overflow-free `u128` arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Threshold {
    /// Strictly greater than two-thirds of total weight (`3 * valid_weight > 2 * total_weight`).
    StrictTwoThirds,
    /// At least two-thirds of total weight (`3 * valid_weight >= 2 * total_weight`).
    AtLeastTwoThirds,
    /// Strictly greater than half of total weight (`2 * valid_weight > total_weight`).
    StrictMajority,
    /// At least an explicit non-zero weight target (`valid_weight >= required`).
    /// Fails closed if `required == 0` or `required > total_weight`.
    AtLeast(u128),
}

impl Threshold {
    /// Return the exact minimum `valid_weight` required to satisfy this threshold against
    /// `total_weight`, or `None` if no valid weight can satisfy it (fail-closed when
    /// `total_weight == 0`, or when `AtLeast(req)` has `req == 0` or `req > total_weight`).
    #[inline]
    pub const fn required_weight(self, total_weight: u128) -> Option<u128> {
        if total_weight == 0 {
            return None;
        }
        match self {
            Self::StrictTwoThirds => {
                let q = total_weight / 3;
                let r = total_weight % 3;
                Some(2 * q + (2 * r) / 3 + 1)
            }
            Self::AtLeastTwoThirds => {
                let q = total_weight / 3;
                let r = total_weight % 3;
                Some(2 * q + (2 * r + 2) / 3)
            }
            Self::StrictMajority => Some(total_weight / 2 + 1),
            Self::AtLeast(req) => {
                if req == 0 || req > total_weight {
                    None
                } else {
                    Some(req)
                }
            }
        }
    }

    /// Returns `true` iff `valid_weight` satisfies this threshold against `total_weight`,
    /// computed in exact overflow-free arithmetic across all `0..=u128::MAX`.
    #[inline]
    pub const fn meets(self, valid_weight: u128, total_weight: u128) -> bool {
        match self.required_weight(total_weight) {
            Some(required) => valid_weight >= required,
            None => false,
        }
    }

    /// Returns `true` iff `max_possible_weight = valid_weight + remaining_weight` can still reach
    /// this threshold.
    #[inline]
    pub const fn can_reach(self, max_possible_weight: u128, total_weight: u128) -> bool {
        self.meets(max_possible_weight, total_weight)
    }
}

/// 64-byte cache-line aligned verifying key and weight for a member of a weighted signer set.
#[repr(C, align(64))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedKey {
    /// 24-byte BLINCS verifying key.
    pub key: VerifyingKey,
    /// Non-negative weight assigned to this key (summed in exact `u128`).
    pub weight: u64,
}

impl WeightedKey {
    /// Construct a cache-line aligned `WeightedKey`.
    #[inline]
    pub const fn new(key: VerifyingKey, weight: u64) -> Self {
        Self { key, weight }
    }
}

/// A submitted signature referencing a member of the `&[WeightedKey]` set by index.
#[derive(Clone, Copy, Debug)]
pub struct IndexedSignature<'a> {
    /// Zero-based index into the `keys: &[WeightedKey]` slice.
    pub signer_index: usize,
    /// Raw BLINCS wire signature bytes.
    pub signature: &'a [u8],
}

impl<'a> IndexedSignature<'a> {
    /// Construct an `IndexedSignature` pairing `signer_index` with raw wire `signature` bytes.
    #[inline]
    pub const fn new(signer_index: usize, signature: &'a [u8]) -> Self {
        Self { signer_index, signature }
    }
}

/// Detailed result of weighted quorum verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuorumOutcome {
    /// Whether the threshold was satisfied (`true`) or failed (`false`).
    pub accepted: bool,
    /// Exact total weight of verified valid signatures.
    pub valid_weight: u128,
    /// Exact total weight of the entire key set.
    pub total_weight: u128,
    /// Count of signatures cryptographically verified as valid before decision.
    pub verified_valid: usize,
    /// Count of signatures cryptographically verified as invalid before decision.
    pub verified_invalid: usize,
    /// Count of submissions rejected upfront (out-of-range index, duplicate signer, zero weight, or malformed header).
    pub rejected_prescreen: usize,
    /// Count of valid-header submissions skipped due to dual-direction short-circuiting.
    pub skipped_short_circuit: usize,
}

#[derive(Clone, Copy)]
struct QuorumTally {
    total_weight: u128,
    valid_weight: u128,
    remaining_weight: u128,
    verified_valid: usize,
    verified_invalid: usize,
    rejected_prescreen: usize,
}

impl QuorumTally {
    #[inline]
    const fn new(total_weight: u128) -> Self {
        Self { total_weight, valid_weight: 0, remaining_weight: 0, verified_valid: 0, verified_invalid: 0, rejected_prescreen: 0 }
    }

    #[inline]
    fn record(&mut self, weight: u64, ok: bool) {
        let w = u128::from(weight);
        self.remaining_weight -= w;
        if ok {
            self.valid_weight += w;
            self.verified_valid += 1;
        } else {
            self.verified_invalid += 1;
        }
    }

    #[inline]
    const fn finish(self, accepted: bool, skipped_short_circuit: usize) -> QuorumOutcome {
        QuorumOutcome {
            accepted,
            valid_weight: self.valid_weight,
            total_weight: self.total_weight,
            verified_valid: self.verified_valid,
            verified_invalid: self.verified_invalid,
            rejected_prescreen: self.rejected_prescreen,
            skipped_short_circuit,
        }
    }
}

/// Single-owner upfront submission pre-screen shared by both `std` and `no_alloc` quorum paths.
///
/// Marks `seen[item.signer_index]` uniformly on the first in-range encounter regardless of header
/// syntax so later duplicates for the same signer are always dropped consistently.
#[inline]
fn prescreen_one_parts(keys: &[WeightedKey], seen: &mut [bool], signer_index: usize, signature: &[u8]) -> Option<(u64, [u8; VERIFYING_KEY_LEN], ParsedHeader)> {
    if signer_index >= keys.len() {
        return None;
    }
    if seen[signer_index] {
        return None;
    }
    seen[signer_index] = true;
    let entry = &keys[signer_index];
    if entry.weight == 0 {
        return None;
    }
    let hdr = match parse_and_validate_header(signature) {
        Some(h) => h,
        None => return None,
    };
    Some((entry.weight, *entry.key.as_bytes(), hdr))
}

#[inline]
#[cfg(feature = "std")]
fn prescreen_one(keys: &[WeightedKey], seen: &mut [bool], item: &IndexedSignature<'_>) -> Option<(u64, [u8; VERIFYING_KEY_LEN], ParsedHeader)> {
    prescreen_one_parts(keys, seen, item.signer_index, item.signature)
}

#[cfg(feature = "std")]
#[derive(Clone, Copy)]
struct Candidate<'a> {
    weight: u64,
    vk: [u8; VERIFYING_KEY_LEN],
    hdr: ParsedHeader,
    sig: &'a [u8],
}

/// Verify a weighted signature quorum over `(ctx, msg)` with descending-weight scheduling, `O(1)`
/// upfront pre-screening of duplicate/out-of-range signers and malformed headers, exact `u128`
/// threshold arithmetic, and dual-direction short-circuiting.
///
/// **Caller deduplication contract:** `signatures` should be deduplicated per `signer_index` by
/// the caller. If duplicate `signer_index` entries appear, only the first encounter is considered
/// (regardless of header syntax) and any subsequent duplicate for that signer is dropped.
///
/// Requires `std` for sorting/dedup scratch; see [`verify_quorum_no_alloc`] for `#![no_std]`.
#[cfg(feature = "std")]
pub fn verify_quorum(keys: &[WeightedKey], signatures: &[IndexedSignature<'_>], ctx: &[u8], msg: &[u8], threshold: Threshold) -> QuorumOutcome {
    let total_weight: u128 = keys.iter().map(|k| u128::from(k.weight)).sum();
    let mut tally = QuorumTally::new(total_weight);
    if threshold.required_weight(total_weight).is_none() || ctx.len() > MAX_CTX_LEN {
        tally.rejected_prescreen = signatures.len();
        return tally.finish(false, 0);
    }

    let mut seen = std::vec![false; keys.len()];
    let mut candidates = std::vec::Vec::with_capacity(signatures.len().min(keys.len()));
    for item in signatures {
        let Some((weight, vk, hdr)) = prescreen_one(keys, &mut seen, item) else {
            tally.rejected_prescreen += 1;
            continue;
        };
        tally.remaining_weight += u128::from(weight);
        candidates.push(Candidate { weight, vk, hdr, sig: item.signature });
    }

    if !threshold.can_reach(tally.remaining_weight, total_weight) {
        return tally.finish(false, candidates.len());
    }

    candidates.sort_unstable_by(|a, b| b.weight.cmp(&a.weight));

    for (i, cand) in candidates.iter().enumerate() {
        let ok = verify_parsed_with::<blincs_verify_kernels::DefaultVerifyBackend>(&cand.vk, &cand.hdr, ctx, msg, cand.sig);
        tally.record(cand.weight, ok);
        let remaining_candidates = candidates.len() - (i + 1);
        if threshold.meets(tally.valid_weight, total_weight) {
            return tally.finish(true, remaining_candidates);
        }
        if !threshold.can_reach(tally.valid_weight + tally.remaining_weight, total_weight) {
            return tally.finish(false, remaining_candidates);
        }
    }

    tally.finish(threshold.meets(tally.valid_weight, total_weight), 0)
}

#[inline]
fn clear_seen(seen: &mut [bool]) {
    let mut i = 0usize;
    while i < seen.len() {
        seen[i] = false;
        i += 1;
    }
}

#[inline]
fn sum_key_weights(keys: &[WeightedKey]) -> u128 {
    let mut total_weight = 0u128;
    let mut i = 0usize;
    while i < keys.len() {
        total_weight += u128::from(keys[i].weight);
        i += 1;
    }
    total_weight
}

#[inline]
fn prescreen_pass(keys: &[WeightedKey], signatures: &[IndexedSignature<'_>], seen: &mut [bool]) -> (u128, usize, usize) {
    let mut remaining_weight = 0u128;
    let mut valid_candidates = 0usize;
    let mut rejected_prescreen = 0usize;
    let mut i = 0usize;
    while i < signatures.len() {
        let item = signatures[i];
        match prescreen_one_parts(keys, seen, item.signer_index, item.signature) {
            Some((weight, _, _)) => {
                remaining_weight += u128::from(weight);
                valid_candidates += 1;
            }
            None => {
                rejected_prescreen += 1;
            }
        }
        i += 1;
    }
    (remaining_weight, valid_candidates, rejected_prescreen)
}

#[inline]
fn verify_pass_no_alloc<B: blincs_verify_kernels::VerifyBackend>(
    keys: &[WeightedKey],
    signatures: &[IndexedSignature<'_>],
    ctx: &[u8],
    msg: &[u8],
    threshold: Threshold,
    seen: &mut [bool],
    total_weight: u128,
    valid_candidates: usize,
    mut tally: QuorumTally,
) -> QuorumOutcome {
    let mut processed = 0usize;
    let mut decided = 0u8; // 0 = undecided, 1 = accepted, 2 = rejected
    let mut j = 0usize;
    while j < signatures.len() && decided == 0 {
        let item = signatures[j];
        if let Some((weight, vk, hdr)) = prescreen_one_parts(keys, seen, item.signer_index, item.signature) {
            processed += 1;
            let ok = crate::verified_path::verify_parsed_with::<B>(&vk, &hdr, ctx, msg, item.signature);
            tally.record(weight, ok);
            if threshold.meets(tally.valid_weight, total_weight) {
                decided = 1;
            } else if !threshold.can_reach(tally.valid_weight + tally.remaining_weight, total_weight) {
                decided = 2;
            }
        }
        j += 1;
    }
    if decided == 1 {
        tally.finish(true, valid_candidates - processed)
    } else if decided == 2 {
        tally.finish(false, valid_candidates - processed)
    } else {
        tally.finish(threshold.meets(tally.valid_weight, total_weight), 0)
    }
}

/// Zero-allocation `#![no_std]` weighted signature quorum verification, parameterized over
/// [`blincs_verify_kernels::VerifyBackend`] for direct Charon + Aeneas Lean 4 verification.
pub fn verify_quorum_no_alloc_with<B: blincs_verify_kernels::VerifyBackend>(
    keys: &[WeightedKey],
    signatures: &[IndexedSignature<'_>],
    ctx: &[u8],
    msg: &[u8],
    threshold: Threshold,
    seen: &mut [bool],
) -> QuorumOutcome {
    assert!(seen.len() == keys.len(), "seen scratch must match keys.len()");
    clear_seen(seen);
    let total_weight = sum_key_weights(keys);
    let mut tally = QuorumTally::new(total_weight);
    if threshold.required_weight(total_weight).is_none() || ctx.len() > MAX_CTX_LEN {
        tally.rejected_prescreen = signatures.len();
        return tally.finish(false, 0);
    }

    // Pass 1: count valid-header unique weight upfront (zero hashing), marking `seen` uniformly.
    let (remaining_weight, valid_candidates, rejected_prescreen) = prescreen_pass(keys, signatures, seen);
    tally.remaining_weight = remaining_weight;
    tally.rejected_prescreen = rejected_prescreen;

    if !threshold.can_reach(tally.remaining_weight, total_weight) {
        return tally.finish(false, valid_candidates);
    }

    // Pass 2: verify unique valid-header submissions directly on the stack with dual-direction
    // short-circuiting (avoids allocating 16-slot batch arrays on `#![no_std]` stacks).
    clear_seen(seen);
    verify_pass_no_alloc::<B>(keys, signatures, ctx, msg, threshold, seen, total_weight, valid_candidates, tally)
}

/// A submitted signature referencing a member of `&[WeightedKey]` and a byte slice inside a flat
/// contiguous `sig_blob: &[u8]` buffer (zero pointer arrays, zero nested borrows — ideal for
/// wire protocols, `#![no_std]` embedded verifiers, and direct Charon + Aeneas verification).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlatSignatureRef {
    /// Zero-based index into the `keys: &[WeightedKey]` slice.
    pub signer_index: usize,
    /// Starting byte offset of the raw BLINCS wire signature in `sig_blob`.
    pub sig_offset: usize,
    /// Byte length of the raw BLINCS wire signature in `sig_blob`.
    pub sig_len: usize,
}

impl FlatSignatureRef {
    /// Construct a `FlatSignatureRef` for `sig_blob[sig_offset..sig_offset + sig_len]`.
    #[inline]
    pub const fn new(signer_index: usize, sig_offset: usize, sig_len: usize) -> Self {
        Self { signer_index, sig_offset, sig_len }
    }
}

/// Extract a bounded signature slice from a flat `sig_blob`, returning `None` if the range overflows
/// or lies outside `sig_blob`.
#[inline]
fn flat_sig_slice(sig_blob: &[u8], off: usize, len: usize) -> Option<&[u8]> {
    if off > sig_blob.len() || len > sig_blob.len() - off {
        return None;
    }
    Some(&sig_blob[off..off + len])
}

#[inline]
fn prescreen_pass_flat(keys: &[WeightedKey], refs: &[FlatSignatureRef], sig_blob: &[u8], seen: &mut [bool]) -> (u128, usize, usize) {
    let mut remaining_weight = 0u128;
    let mut valid_candidates = 0usize;
    let mut rejected_prescreen = 0usize;
    let mut i = 0usize;
    while i < refs.len() {
        let item = refs[i];
        match flat_sig_slice(sig_blob, item.sig_offset, item.sig_len) {
            Some(sig) => match prescreen_one_parts(keys, seen, item.signer_index, sig) {
                Some((weight, _, _)) => {
                    remaining_weight += u128::from(weight);
                    valid_candidates += 1;
                }
                None => {
                    rejected_prescreen += 1;
                }
            },
            None => {
                // Out-of-bounds blob slice still marks valid in-range `signer_index` uniformly
                // if unseen, matching `prescreen_one_parts`'s first-encounter dedup semantics.
                if item.signer_index < keys.len() && !seen[item.signer_index] {
                    seen[item.signer_index] = true;
                }
                rejected_prescreen += 1;
            }
        }
        i += 1;
    }
    (remaining_weight, valid_candidates, rejected_prescreen)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn verify_pass_flat<B: blincs_verify_kernels::VerifyBackend>(
    keys: &[WeightedKey],
    refs: &[FlatSignatureRef],
    sig_blob: &[u8],
    ctx: &[u8],
    msg: &[u8],
    threshold: Threshold,
    seen: &mut [bool],
    total_weight: u128,
    valid_candidates: usize,
    mut tally: QuorumTally,
) -> QuorumOutcome {
    let mut processed = 0usize;
    let mut decided = 0u8; // 0 = undecided, 1 = accepted, 2 = rejected
    let mut j = 0usize;
    while j < refs.len() && decided == 0 {
        let item = refs[j];
        match flat_sig_slice(sig_blob, item.sig_offset, item.sig_len) {
            Some(sig) => {
                if let Some((weight, vk, hdr)) = prescreen_one_parts(keys, seen, item.signer_index, sig) {
                    processed += 1;
                    let ok = crate::verified_path::verify_parsed_with::<B>(&vk, &hdr, ctx, msg, sig);
                    tally.record(weight, ok);
                    if threshold.meets(tally.valid_weight, total_weight) {
                        decided = 1;
                    } else if !threshold.can_reach(tally.valid_weight + tally.remaining_weight, total_weight) {
                        decided = 2;
                    }
                }
            }
            None => {
                if item.signer_index < keys.len() && !seen[item.signer_index] {
                    seen[item.signer_index] = true;
                }
            }
        }
        j += 1;
    }
    if decided == 1 {
        tally.finish(true, valid_candidates - processed)
    } else if decided == 2 {
        tally.finish(false, valid_candidates - processed)
    } else {
        tally.finish(threshold.meets(tally.valid_weight, total_weight), 0)
    }
}

/// End-to-end Lean 4 formally verified zero-allocation `#![no_std]` weighted quorum verifier over a
/// flat contiguous signature buffer (`refs` indexing `sig_blob`), parameterized over
/// [`blincs_verify_kernels::VerifyBackend`].
pub fn verify_quorum_flat_with<B: blincs_verify_kernels::VerifyBackend>(
    keys: &[WeightedKey],
    refs: &[FlatSignatureRef],
    sig_blob: &[u8],
    ctx: &[u8],
    msg: &[u8],
    threshold: Threshold,
    seen: &mut [bool],
) -> QuorumOutcome {
    assert!(seen.len() == keys.len(), "seen scratch must match keys.len()");
    clear_seen(seen);
    let total_weight = sum_key_weights(keys);
    let mut tally = QuorumTally::new(total_weight);
    if threshold.required_weight(total_weight).is_none() || ctx.len() > MAX_CTX_LEN {
        tally.rejected_prescreen = refs.len();
        return tally.finish(false, 0);
    }

    let (remaining_weight, valid_candidates, rejected_prescreen) = prescreen_pass_flat(keys, refs, sig_blob, seen);
    tally.remaining_weight = remaining_weight;
    tally.rejected_prescreen = rejected_prescreen;

    if !threshold.can_reach(tally.remaining_weight, total_weight) {
        return tally.finish(false, valid_candidates);
    }

    clear_seen(seen);
    verify_pass_flat::<B>(keys, refs, sig_blob, ctx, msg, threshold, seen, total_weight, valid_candidates, tally)
}

/// Zero-allocation `#![no_std]` weighted quorum verification over a flat contiguous signature buffer.
pub fn verify_quorum_flat(
    keys: &[WeightedKey],
    refs: &[FlatSignatureRef],
    sig_blob: &[u8],
    ctx: &[u8],
    msg: &[u8],
    threshold: Threshold,
    seen: &mut [bool],
) -> QuorumOutcome {
    verify_quorum_flat_with::<blincs_verify_kernels::DefaultVerifyBackend>(keys, refs, sig_blob, ctx, msg, threshold, seen)
}

#[inline]
fn verify_one_flat<B: blincs_verify_kernels::VerifyBackend>(
    vk: &[u8; VERIFYING_KEY_LEN],
    ctx: &[u8],
    msg: &[u8],
    sig_blob: &[u8],
    off: usize,
    len: usize,
) -> bool {
    if off > sig_blob.len() || len > sig_blob.len() - off {
        return false;
    }
    let sig = &sig_blob[off..off + len];
    match parse_and_validate_header(sig) {
        Some(hdr) => crate::verified_path::verify_parsed_with::<B>(vk, &hdr, ctx, msg, sig),
        None => false,
    }
}

/// End-to-end Lean 4 formally verified all-valid batch verifier over a flat contiguous signature
/// buffer, parameterized over [`blincs_verify_kernels::VerifyBackend`].
pub fn verify_batch_flat_with<B: blincs_verify_kernels::VerifyBackend>(
    keys: &[VerifyingKey],
    sig_offsets: &[usize],
    sig_lens: &[usize],
    sig_blob: &[u8],
    ctx: &[u8],
    msg: &[u8],
) -> bool {
    if keys.len() != sig_offsets.len() || keys.len() != sig_lens.len() || ctx.len() > MAX_CTX_LEN {
        return false;
    }
    let mut i = 0usize;
    let mut all_ok = true;
    while i < keys.len() && all_ok {
        let vk = *keys[i].as_bytes();
        let off = sig_offsets[i];
        let len = sig_lens[i];
        if !verify_one_flat::<B>(&vk, ctx, msg, sig_blob, off, len) {
            all_ok = false;
        }
        i += 1;
    }
    all_ok
}

/// All-valid `#![no_std]` batch verification over a flat contiguous signature buffer.
pub fn verify_batch_flat(keys: &[VerifyingKey], sig_offsets: &[usize], sig_lens: &[usize], sig_blob: &[u8], ctx: &[u8], msg: &[u8]) -> bool {
    verify_batch_flat_with::<blincs_verify_kernels::DefaultVerifyBackend>(keys, sig_offsets, sig_lens, sig_blob, ctx, msg)
}

/// Zero-allocation `#![no_std]` weighted signature quorum verification.
///
/// Caller provides a mutable `seen: &mut [bool]` scratch slice of length `keys.len()` (cleared
/// internally before use). Duplicate `signer_index` entries follow the same uniform first-encounter
/// rule as `verify_quorum`. Submissions are verified in caller order (pass descending weight
/// order for optimal short-circuiting) with dual-direction short-circuit accept/reject.
pub fn verify_quorum_no_alloc(
    keys: &[WeightedKey],
    signatures: &[IndexedSignature<'_>],
    ctx: &[u8],
    msg: &[u8],
    threshold: Threshold,
    seen: &mut [bool],
) -> QuorumOutcome {
    verify_quorum_no_alloc_with::<blincs_verify_kernels::DefaultVerifyBackend>(keys, signatures, ctx, msg, threshold, seen)
}

/// Batch-verify a slice of `(VerifyingKey, signature_bytes)` pairs against one `(ctx, msg)`,
/// returning `true` iff every signature in the batch is valid (pre-screening all headers upfront
/// before hashing and short-circuiting on the first invalid signature).
pub fn verify_batch(items: &[(VerifyingKey, &[u8])], ctx: &[u8], msg: &[u8]) -> bool {
    if ctx.len() > MAX_CTX_LEN {
        return false;
    }
    for &(_, sig) in items {
        if parse_and_validate_header(sig).is_none() {
            return false;
        }
    }
    for &(vk, sig) in items {
        let Some(hdr) = parse_and_validate_header(sig) else {
            return false;
        };
        if !verify_parsed_with::<blincs_verify_kernels::DefaultVerifyBackend>(vk.as_bytes(), &hdr, ctx, msg, sig) {
            return false;
        }
    }
    true
}
