//! Zero-allocation `#![no_std]` Volatile signing key (`CompactSigningKey`) for canonical
//! `[10, 10, 14]` (`4 KiB` Flash top-tree cache `h = 7..=14`, `5,972`-byte signature, C1/C2/C3
//! integrity checks).
//!
//! Produces **bit-for-bit identical** verifying keys and signatures to host `SigningKey`.

use crate::content::{StreamSignPass1, StreamSignPass2, prepare_sign_slice_with};
use crate::few_time::fors_sign_compact_with;
use crate::one_time::{wots_pk_single_with, wots_sign_capture_with};
use crate::params::{
    BASE_HEADER_LEN, COMPACT_CACHE_LEN, COMPACT_CACHE_MIN_H, COMPACT_CACHE_SLOTS, COMPACT_CACHE_SUB_LEAVES, DefaultStreamHasher, DefaultVerifyBackend,
    FORS_SECTION_LEN, KEY_LEN, N, SALT_LEN, SEED_LEN, SecretKey, Shape, SignBackend, StreamHasher, VERIFYING_KEY_LEN, VOL_H0, VOL_H1, VOL_H2, VOL_L2_LEAVES,
    VOLATILE_SIG_LEN, WOTS_LAYER_LEN, compute_vk_with, fail_stop, heap_slot, pack_pair16, parse_selector, t_ht_node, write_node16,
};
use crate::{SignError, VerifyingKey, finalize_and_verify_sig_with};
use core::fmt;

/// Error returned when reconstructing a [`CompactSigningKey`] from a seed and cached top-layer
/// Merkle nodes whose root commitment `H_VK` does not match the expected [`VerifyingKey`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidCompactCache;

impl fmt::Display for InvalidCompactCache {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("BLINCS compact cache root does not match expected verifying key")
    }
}

impl core::error::Error for InvalidCompactCache {}

/// Streaming top-layer Merkle push accumulating `h = 7..=14` cache nodes (closure-free, Aeneas-clean).
#[inline]
fn merkle_push_cache<B: SignBackend>(
    p: &[u8; KEY_LEN],
    slots: &mut [[u8; N]; VOL_H2],
    root: &mut [u8; N],
    cache: &mut [[u8; N]; COMPACT_CACHE_SLOTS],
    leaf: usize,
    node_in: [u8; N],
) {
    let mut node = node_in;
    let mut idx = leaf;
    let mut h = 0usize;
    let mut done = false;
    while h < VOL_H2 && !done {
        if h >= COMPACT_CACHE_MIN_H {
            cache[heap_slot(VOL_H2, h, idx)] = node;
        }
        if (idx & 1) == 0 {
            slots[h] = node;
            done = true;
        } else {
            let pair = pack_pair16(&slots[h], &node);
            let parent_local = idx >> 1;
            let parent_h = h + 1;
            node = B::thash16_in32(p, &pair, t_ht_node(2, 0, VOL_H2 as u8, parent_h as u8, parent_local as u64));
            idx = parent_local;
            if parent_h == VOL_H2 {
                cache[heap_slot(VOL_H2, parent_h, idx)] = node;
                *root = node;
            }
            h = parent_h;
        }
    }
}

/// Streaming subtree Merkle push capturing authentication siblings into `out[auth_off..]` (closure-free, Aeneas-clean).
#[inline]
#[allow(clippy::too_many_arguments)]
fn merkle_push_auth<B: SignBackend, const SUB_H: usize>(
    p: &[u8; KEY_LEN],
    layer: u8,
    tree: u64,
    full_hl: u8,
    sub_idx: usize,
    local_target: usize,
    local_idx: usize,
    node_in: [u8; N],
    slots: &mut [[u8; N]; SUB_H],
    root: &mut [u8; N],
    out: &mut [u8],
    auth_off: usize,
) {
    let mut node = node_in;
    let mut idx = local_idx;
    let mut h = 0usize;
    let mut done = false;
    while h < SUB_H && !done {
        if idx == ((local_target >> h) ^ 1) {
            write_node16(out, auth_off + h * N, &node);
        }
        if (idx & 1) == 0 {
            slots[h] = node;
            done = true;
        } else {
            let pair = pack_pair16(&slots[h], &node);
            let parent_local = idx >> 1;
            let parent_h = h + 1;
            let global_u = ((sub_idx << (SUB_H - parent_h)) + parent_local) as u64;
            node = B::thash16_in32(p, &pair, t_ht_node(layer, tree, full_hl, parent_h as u8, global_u));
            idx = parent_local;
            if parent_h == SUB_H {
                *root = node;
            }
            h = parent_h;
        }
    }
}

/// Zero-allocation `#![no_std]` Volatile BLINCS signing key for canonical `[10, 10, 14]`
/// (`32 B` master seed + `4 KiB` Flash cache `h = 7..=14`, `0 B` heap, `0 B` lookup tables).
#[derive(Clone)]
pub struct CompactSigningKey {
    sk: SecretKey,
    vk: [u8; VERIFYING_KEY_LEN],
    cache: [[u8; N]; COMPACT_CACHE_SLOTS],
}

impl fmt::Debug for CompactSigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompactSigningKey").field("verifying_key", &self.verifying_key()).field("shape", &self.shape()).finish_non_exhaustive()
    }
}

impl CompactSigningKey {
    /// Generate a `CompactSigningKey` deterministically from a 32-byte `master_seed` (`[10, 10, 14]`)
    /// over parametric backend `B: SignBackend`, streaming all `16,384` top-layer leaves through
    /// a `14`-slot stack accumulator (`0 B` heap).
    pub(crate) fn from_seed_with<B: SignBackend>(master_seed: &[u8; SEED_LEN]) -> Self {
        let shape = Shape::VOLATILE_10_10_14;
        let sk = SecretKey::derive_with::<B>(*master_seed, shape);
        let p = sk.public_seed();
        let mut cache = [[0u8; N]; COMPACT_CACHE_SLOTS];
        let mut slots = [[0u8; N]; VOL_H2];
        let mut root = [0u8; N];
        let mut leaf = 0usize;
        while leaf < VOL_L2_LEAVES {
            let wpk = wots_pk_single_with::<B>(&sk, 2, leaf as u64);
            merkle_push_cache::<B>(p, &mut slots, &mut root, &mut cache, leaf, wpk);
            leaf += 1;
        }
        let vk = compute_vk_with::<B>(p, &root, shape.to_bytes());
        Self { sk, vk, cache }
    }

    /// Generate a `CompactSigningKey` deterministically from a 32-byte `master_seed` (`[10, 10, 14]`),
    /// streaming all `16,384` top-layer leaves through a `14`-slot stack accumulator (`0 B` heap).
    pub fn from_seed(master_seed: &[u8; SEED_LEN]) -> Self {
        Self::from_seed_with::<DefaultVerifyBackend>(master_seed)
    }

    /// Reconstruct a `CompactSigningKey` over parametric backend `B: SignBackend`, enforcing:
    /// - canonical zero unused slot `cache[0]`,
    /// - all `127` internal upper-tree parent-child Merkle links (`h = 8..=14`), and
    /// - Cache Rule **C1** (`H_VK(P, cache[1], shape4) == verifying_key` in constant time).
    pub(crate) fn from_seed_and_cache_with<B: SignBackend>(
        master_seed: &[u8; SEED_LEN],
        verifying_key: VerifyingKey,
        cache_bytes: &[u8; COMPACT_CACHE_LEN],
    ) -> Result<Self, InvalidCompactCache> {
        let shape = Shape::VOLATILE_10_10_14;
        let sk = SecretKey::derive_with::<B>(*master_seed, shape);
        let mut cache = [[0u8; N]; COMPACT_CACHE_SLOTS];
        let mut slot = 0usize;
        while slot < COMPACT_CACHE_SLOTS {
            let base = slot * N;
            let mut k = 0usize;
            while k < N {
                cache[slot][k] = cache_bytes[base + k];
                k += 1;
            }
            slot += 1;
        }
        let zeros = [0u8; N];
        let mut ok = B::ct_eq_16(&cache[0], &zeros);
        let p = sk.public_seed();
        let mut h = COMPACT_CACHE_MIN_H + 1;
        while h <= VOL_H2 && ok {
            let count = 1usize << (VOL_H2 - h);
            let mut u = 0usize;
            while u < count && ok {
                let parent_slot = heap_slot(VOL_H2, h, u);
                let left_slot = 2 * parent_slot;
                let right_slot = left_slot + 1;
                let pair = pack_pair16(&cache[left_slot], &cache[right_slot]);
                let expected = B::thash16_in32(p, &pair, t_ht_node(2, 0, VOL_H2 as u8, h as u8, u as u64));
                if !B::ct_eq_16(&cache[parent_slot], &expected) {
                    ok = false;
                }
                u += 1;
            }
            h += 1;
        }
        let root = cache[1];
        let derived_vk = compute_vk_with::<B>(p, &root, shape.to_bytes());
        if !ok || !B::ct_eq_24(&derived_vk, verifying_key.as_bytes()) {
            return Err(InvalidCompactCache);
        }
        Ok(Self { sk, vk: derived_vk, cache })
    }

    /// Reconstruct a `CompactSigningKey` instantaneously from `(master_seed, verifying_key, cache_bytes)`,
    /// enforcing Cache Rule **C1** (`H_VK(P, cache[1], shape4) == verifying_key` in constant time).
    pub fn from_seed_and_cache(
        master_seed: &[u8; SEED_LEN],
        verifying_key: VerifyingKey,
        cache_bytes: &[u8; COMPACT_CACHE_LEN],
    ) -> Result<Self, InvalidCompactCache> {
        Self::from_seed_and_cache_with::<DefaultVerifyBackend>(master_seed, verifying_key, cache_bytes)
    }

    /// Borrow the 32-byte `master_seed`.
    #[inline]
    pub fn seed(&self) -> &[u8; SEED_LEN] {
        self.sk.master_seed()
    }

    /// The key's pure-geometry `Shape` (`Shape::VOLATILE_10_10_14`).
    #[inline]
    pub fn shape(&self) -> Shape {
        self.sk.shape()
    }

    /// The 24-byte verifying key.
    #[inline]
    pub const fn verifying_key(&self) -> VerifyingKey {
        VerifyingKey::from_bytes(self.vk)
    }

    /// The 32-byte derived public seed `P`.
    #[inline]
    pub fn public_seed(&self) -> &[u8; KEY_LEN] {
        self.sk.public_seed()
    }

    /// The 16-byte top Merkle root.
    #[inline]
    pub const fn root(&self) -> [u8; N] {
        self.cache[1]
    }

    /// Export the 4 KiB top-layer cache (`h = 7..=14`, non-secret public Merkle nodes) for Flash storage.
    pub fn cache_bytes(&self) -> [u8; COMPACT_CACHE_LEN] {
        let mut out = [0u8; COMPACT_CACHE_LEN];
        let mut slot = 0usize;
        while slot < COMPACT_CACHE_SLOTS {
            write_node16(&mut out, slot * N, &self.cache[slot]);
            slot += 1;
        }
        out
    }

    /// Parametric `#![no_std]` sign into caller-owned `out` (`5,972` B, `0 B` heap) over backend `B`,
    /// enforcing C1, C2, C3, and mandatory pre-release `VerifyCore` (plus double execution under
    /// `glitch-hardening`).
    pub(crate) fn sign_into_with<B: SignBackend>(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8], out: &mut [u8; VOLATILE_SIG_LEN]) {
        let (r, _d_msg, x) = prepare_sign_slice_with::<B>(&self.sk, &self.vk, opt_rand, ctx, message);
        self.assemble_and_verify_with::<B>(&r, &x, out);
    }

    /// Sign `(ctx, message)` into caller-owned `out` (`5,972` B, `0 B` heap), enforcing C1, C2,
    /// C3, and mandatory pre-release `VerifyCore` (plus double execution under `glitch-hardening`).
    ///
    /// Crash-only fail-stop: `out` is populated in place before final pre-release verification.
    /// If any integrity check detects hardware corruption or an internal fault, execution aborts
    /// immediately (under `std`) or enters the target `#[panic_handler]` (under `#![no_std]`);
    /// `out` must be treated as unspecified and never inspected or transmitted after abnormal
    /// termination.
    pub fn sign_into(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8], out: &mut [u8; VOLATILE_SIG_LEN]) {
        self.sign_into_with::<DefaultVerifyBackend>(opt_rand, ctx, message, out);
    }

    /// Start pass 1 of parametric two-pass `#![no_std]` streaming signing over `(B, H)`.
    pub(crate) fn start_stream_sign_with<B: SignBackend, H: StreamHasher>(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8]) -> StreamSignPass1<H> {
        StreamSignPass1::new_with::<B>(&self.sk, opt_rand, ctx)
    }

    /// Transition pass 1 -> pass 2 of parametric two-pass `#![no_std]` streaming signing over `(B, H)`.
    pub(crate) fn stream_sign_pass2_with<B: SignBackend, H: StreamHasher>(
        &self,
        pass1: &StreamSignPass1<H>,
        opt_rand: &[u8; SALT_LEN],
        ctx: &[u8],
    ) -> StreamSignPass2<H> {
        pass1.into_pass2::<B>(&self.sk, &self.vk, opt_rand, ctx)
    }

    /// Finish pass 2 of parametric two-pass `#![no_std]` streaming signing: verifies pass-1/pass-2
    /// byte count and `D_salt` match (returning `false` without signing on any stream mutation),
    /// and otherwise assembles & self-verifies the `5,972`-byte signature into `out`.
    pub(crate) fn finish_stream_sign_into_with<B: SignBackend, H: StreamHasher>(&self, pass2: &StreamSignPass2<H>, out: &mut [u8; VOLATILE_SIG_LEN]) -> bool {
        match pass2.finalize::<B>(&self.sk) {
            Some((r, _d_msg, x)) => {
                self.assemble_and_verify_with::<B>(&r, &x, out);
                true
            }
            None => false,
        }
    }

    /// Two-pass streaming sign into caller-owned `out` (`5,972` B, `0 B` heap).
    ///
    /// Same crash-only fail-stop contract as [`Self::sign_into`]: returns `Err(SignError::StreamChanged)`
    /// cleanly without modifying `out` if the message stream mutates between pass 1 and pass 2,
    /// and aborts/traps immediately on any internal signing integrity fault.
    pub fn sign_with_into<E>(
        &self,
        opt_rand: &[u8; SALT_LEN],
        ctx: &[u8],
        mut feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
        out: &mut [u8; VOLATILE_SIG_LEN],
    ) -> Result<(), SignError<E>> {
        let mut pass1 = self.start_stream_sign_with::<DefaultVerifyBackend, DefaultStreamHasher>(opt_rand, ctx);
        feed(&mut |chunk| pass1.update(chunk)).map_err(SignError::Producer)?;
        let mut pass2 = self.stream_sign_pass2_with::<DefaultVerifyBackend, DefaultStreamHasher>(&pass1, opt_rand, ctx);
        feed(&mut |chunk| pass2.update(chunk)).map_err(SignError::Producer)?;
        if self.finish_stream_sign_into_with::<DefaultVerifyBackend, DefaultStreamHasher>(&pass2, out) { Ok(()) } else { Err(SignError::StreamChanged) }
    }

    fn assemble_and_verify_with<B: SignBackend>(&self, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8; VOLATILE_SIG_LEN]) {
        self.assemble_once_with::<B>(r, x, out);
        #[cfg(feature = "glitch-hardening")]
        let mut second = [0u8; VOLATILE_SIG_LEN];
        #[cfg(feature = "glitch-hardening")]
        self.assemble_once_with::<B>(r, x, &mut second);
        #[cfg(feature = "glitch-hardening")]
        let second_ref: Option<&[u8]> = Some(&second[..]);
        #[cfg(not(feature = "glitch-hardening"))]
        let second_ref: Option<&[u8]> = None;
        finalize_and_verify_sig_with::<B>(&self.vk, x, &out[..], second_ref);
    }

    pub(crate) fn assemble_once_with<B: SignBackend>(&self, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8; VOLATILE_SIG_LEN]) {
        let shape = Shape::VOLATILE_10_10_14;
        let p = self.sk.public_seed();
        // Header (68 B): shape4 || P || R
        let s4 = shape.to_bytes();
        out[0] = s4[0];
        out[1] = s4[1];
        out[2] = s4[2];
        out[3] = s4[3];
        let mut i = 0usize;
        while i < KEY_LEN {
            out[4 + i] = p[i];
            out[36 + i] = r[i];
            i += 1;
        }

        let (fors_idx, j) = parse_selector(x, shape, 0);
        let mut off = BASE_HEADER_LEN;
        let fors_root = fors_sign_compact_with::<B>(&self.sk, j, &fors_idx, out, off);
        off += FORS_SECTION_LEN;

        let leaf0 = (j & ((1u64 << VOL_H0) - 1)) as usize;
        let tree0 = j >> VOL_H0;
        let leaf1 = (tree0 & ((1u64 << VOL_H1) - 1)) as usize;
        let tree1 = tree0 >> VOL_H1;
        let leaf2 = tree1 as usize;

        // Layer 0 (h = 10)
        let l0_root = self.sign_subtree_compact_with::<B, VOL_H0>(0, tree0, VOL_H0 as u8, 0, leaf0, &fors_root, out, off);
        off += WOTS_LAYER_LEN + VOL_H0 * N;

        // Layer 1 (h = 10)
        let l1_root = self.sign_subtree_compact_with::<B, VOL_H1>(1, tree1, VOL_H1 as u8, 0, leaf1, &l0_root, out, off);
        off += WOTS_LAYER_LEN + VOL_H1 * N;

        // Layer 2 (h = 14) using 4 KiB Flash cache (h = 7..=14): rebuild 128-leaf pruned subtree,
        // enforce C1 (root binding) and C2 (pruned subtree root matches cache); C3 (full path to
        // root) is enforced by pre-release `VerifyCore`.
        let sub_idx = leaf2 >> COMPACT_CACHE_MIN_H;
        let local_target = leaf2 & (COMPACT_CACHE_SUB_LEAVES - 1);
        let sub_root = self.sign_subtree_compact_with::<B, COMPACT_CACHE_MIN_H>(2, 0, VOL_H2 as u8, sub_idx, local_target, &l1_root, out, off);
        let cached_sub = self.cache[heap_slot(VOL_H2, COMPACT_CACHE_MIN_H, sub_idx)];
        if !B::ct_eq_16(&sub_root, &cached_sub) {
            fail_stop!("BLINCS CompactSigningKey C2 pruned-subtree mismatch");
        }
        let auth2_off = off + WOTS_LAYER_LEN;
        let mut idx_up = sub_idx;
        let mut h = COMPACT_CACHE_MIN_H;
        while h < VOL_H2 {
            let sib = self.cache[heap_slot(VOL_H2, h, idx_up ^ 1)];
            write_node16(out, auth2_off + h * N, &sib);
            idx_up >>= 1;
            h += 1;
        }
        if !B::ct_eq_24(&compute_vk_with::<B>(p, &self.cache[1], shape.to_bytes()), &self.vk) {
            fail_stop!("BLINCS CompactSigningKey C1 root binding mismatch");
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_subtree_compact_with<B: SignBackend, const SUB_H: usize>(
        &self,
        layer: u8,
        tree: u64,
        full_hl: u8,
        sub_idx: usize,
        local_target: usize,
        digest: &[u8; N],
        out: &mut [u8],
        layer_off: usize,
    ) -> [u8; N] {
        let p = self.sk.public_seed();
        let auth_off = layer_off + WOTS_LAYER_LEN;
        let pos_base = (tree << full_hl) + ((sub_idx as u64) << SUB_H);
        let mut slots = [[0u8; N]; SUB_H];
        let mut root = [0u8; N];
        let n_leaves = 1usize << SUB_H;
        let mut local = 0usize;
        while local < n_leaves {
            let wpk = if local == local_target {
                wots_sign_capture_with::<B>(&self.sk, layer, pos_base + local as u64, digest, out, layer_off)
            } else {
                wots_pk_single_with::<B>(&self.sk, layer, pos_base + local as u64)
            };
            merkle_push_auth::<B, SUB_H>(p, layer, tree, full_hl, sub_idx, local_target, local, wpk, &mut slots, &mut root, out, auth_off);
            local += 1;
        }
        root
    }
}
