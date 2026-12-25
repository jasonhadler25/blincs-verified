//! End-to-end formally verified BLINCS `VerifyingKey::verify()` implementation (`#![forbid(unsafe_code)]`,
//! `#![no_std]`, zero-alloc), parameterized over [`blincs_verify_kernels::VerifyBackend`].
//!
//! - Live Charon + Aeneas extracts this module + `shape.rs` + `coding.rs` + `PureBackend` to Lean 4.36.0
//!   with 0 axioms, proving `verify_with_backend` bi-directionally equivalent (`Ok(()) <-> verifySpec`)
//!   for any `B: VerifyBackend` satisfying the stock 7-round BLAKE3 compression contract.
//! - On `aarch64`, `DefaultVerifyBackend` instantiates `B` with 15 zero-branch NEON/scalar kernels
//!   + 2 SME2 512-bit bulk chunk/parent kernels, every one proved in Z3 5.5.0 directly against stock BLAKE3.

use crate::VerifyError;
use crate::coding::{parse_selector, wots_mt_buckets};
use crate::shape::{
    FORS_A, FORS_K, KEY_LEN, MAX_CTX_LEN, N, SALT_LEN, Shape, T_H_MSG_X, T_K_MSG, VERIFYING_KEY_LEN, WOTS_LAYER_LEN, WOTS_LEN, t_fors, t_fors_fold,
    t_fors_leaf, t_ht_node, t_wots_chain, t_wots_fold,
};
use crate::verify_core::{ParsedHeader, parse_and_validate_header};
use blincs_verify_kernels::{CHUNK_END, CHUNK_START, KEYED_HASH, PARENT, ROOT, VerifyBackend, key_bytes_to_words, words_to_bytes32};

#[inline(always)]
fn read_node16(slice: &[u8], off: usize) -> [u8; N] {
    [
        slice[off],
        slice[off + 1],
        slice[off + 2],
        slice[off + 3],
        slice[off + 4],
        slice[off + 5],
        slice[off + 6],
        slice[off + 7],
        slice[off + 8],
        slice[off + 9],
        slice[off + 10],
        slice[off + 11],
        slice[off + 12],
        slice[off + 13],
        slice[off + 14],
        slice[off + 15],
    ]
}

#[inline(always)]
fn pack_pair16(a: &[u8; N], b: &[u8; N]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < N {
        out[i] = a[i];
        out[N + i] = b[i];
        i += 1;
    }
    out
}

#[inline(always)]
fn pack_pair32(a: &[u8; 32], b: &[u8; 32]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut i = 0usize;
    while i < 32 {
        out[i] = a[i];
        out[32 + i] = b[i];
        i += 1;
    }
    out
}

#[inline(always)]
fn pack_triple16(a: &[u8; N], b: &[u8; N], c: &[u8; N]) -> [u8; 48] {
    let mut out = [0u8; 48];
    let mut i = 0usize;
    while i < N {
        out[i] = a[i];
        out[16 + i] = b[i];
        out[32 + i] = c[i];
        i += 1;
    }
    out
}

#[inline(always)]
fn pack_quad16(a: &[u8; N], b: &[u8; N], c: &[u8; N], d: &[u8; N]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut i = 0usize;
    while i < N {
        out[i] = a[i];
        out[16 + i] = b[i];
        out[32 + i] = c[i];
        out[48 + i] = d[i];
        i += 1;
    }
    out
}

/// Compute `K_MSG = thash(P, R[0..28] || VK[0..24] || shape4 || u32le(e_hi), T_K_MSG, 32)` (60 B).
#[inline]
pub fn derive_k_msg_with<B: VerifyBackend>(p: &[u8; KEY_LEN], vk: &[u8; VERIFYING_KEY_LEN], r: &[u8; SALT_LEN], sh: Shape, e_hi: u32) -> [u8; KEY_LEN] {
    let mut msg60 = [0u8; 60];
    let mut i = 0usize;
    while i < 28 {
        msg60[i] = r[i];
        i += 1;
    }
    let mut j = 0usize;
    while j < VERIFYING_KEY_LEN {
        msg60[28 + j] = vk[j];
        j += 1;
    }
    let s4 = sh.to_bytes();
    msg60[52] = s4[0];
    msg60[53] = s4[1];
    msg60[54] = s4[2];
    msg60[55] = s4[3];
    let eb = e_hi.to_le_bytes();
    msg60[56] = eb[0];
    msg60[57] = eb[1];
    msg60[58] = eb[2];
    msg60[59] = eb[3];
    B::thash32_in60(p, &msg60, T_K_MSG)
}

/// Compute `X = thash(P, D_MSG[32] || R[32], T_H_MSG_X, 32)` (64 B).
#[inline]
pub fn derive_x_with<B: VerifyBackend>(p: &[u8; KEY_LEN], d_msg: &[u8; 32], r: &[u8; SALT_LEN]) -> [u8; 32] {
    let blk64 = pack_pair32(d_msg, r);
    B::thash32_in64(p, &blk64, T_H_MSG_X)
}

/// Compute 24-byte `H_VK = BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`.
#[inline]
pub fn compute_vk_with<B: VerifyBackend>(p: &[u8; KEY_LEN], root: &[u8; N], shape4: [u8; 4]) -> [u8; VERIFYING_KEY_LEN] {
    B::vk_commit_24(p, root, shape4)
}

/// Hash a single chunk of `len` bytes (`1 <= len <= 1024`) from `data[off..off+len]`
/// at chunk counter `ctr`, adding `extra_end_flags` (`0` or `ROOT`) on the final block.
#[inline]
fn hash_chunk_slice_with<B: VerifyBackend>(kw: &[u32; 8], data: &[u8], off: usize, len: usize, ctr: u64, extra_end_flags: u32) -> [u8; 32] {
    let mut cv = *kw;
    let mut pos = 0usize;
    let mut block_idx = 0usize;
    while pos + 64 < len {
        let mut blk = [0u8; 64];
        let base = off + pos;
        let mut j = 0usize;
        while j < 64 {
            blk[j] = data[base + j];
            j += 1;
        }
        let f = KEYED_HASH | (if block_idx == 0 { CHUNK_START } else { 0 });
        cv = B::compress_block(&cv, &blk, 64, ctr, f);
        pos += 64;
        block_idx += 1;
    }
    let rem = len - pos;
    let mut blk = [0u8; 64];
    let base = off + pos;
    let mut j = 0usize;
    while j < rem {
        blk[j] = data[base + j];
        j += 1;
    }
    let f = KEYED_HASH | (if block_idx == 0 { CHUNK_START } else { 0 }) | CHUNK_END | extra_end_flags;
    cv = B::compress_block(&cv, &blk, rem as u32, ctr, f);
    words_to_bytes32(&cv)
}

/// Reduce 128 chaining values in `cvs[0..128]` down to 16 level-3 chaining values in `out16`
/// using strictly 16-multiple SME2 parent batches (`64 -> 32 -> 16`, ZERO scalar work!).
#[inline]
fn reduce_128_to_16_with<B: VerifyBackend>(
    kw: &[u32; 8],
    cvs: &[[u8; 32]; 128],
    mid64: &mut [[u8; 32]; 64],
    mid32: &mut [[u8; 32]; 32],
    out16: &mut [[u8; 32]],
) {
    B::hash_adjacent_parents(kw, cvs, KEYED_HASH, mid64);
    B::hash_adjacent_parents(kw, mid64, KEYED_HASH, mid32);
    B::hash_adjacent_parents(kw, mid32, KEYED_HASH, out16);
}

/// Reduce `count` (`count` a power of two <= 128) chaining values in `cvs[0..count]`
/// to a single subtree root CV using zero-copy batched parent compressions.
#[inline]
fn reduce_pow2_cvs_with<B: VerifyBackend>(kw: &[u32; 8], cvs: &mut [[u8; 32]; 128], next: &mut [[u8; 32]; 64], count: usize) -> [u8; 32] {
    let mut cur = count;
    while cur > 1 {
        let half = cur / 2;
        B::hash_adjacent_parents(kw, &cvs[..cur], KEYED_HASH, &mut next[..half]);
        let mut k = 0usize;
        while k < half {
            cvs[k] = next[k];
            k += 1;
        }
        cur = half;
    }
    cvs[0]
}

/// Push one complete chunk or aligned subtree CV onto the BLAKE3 binary Merkle stack,
/// merging while the lowest bit of `merge_count` is 0.
#[inline]
fn push_cv_merge_with<B: VerifyBackend>(kw: &[u32; 8], stack: &mut [[u8; 32]; 54], stack_len: usize, mut cv: [u8; 32], mut merge_count: u64) -> usize {
    let mut len = stack_len;
    while (merge_count & 1) == 0 {
        len -= 1;
        let pair = pack_pair32(&stack[len], &cv);
        let next = B::compress_block(kw, &pair, 64, 0, KEYED_HASH | PARENT);
        cv = words_to_bytes32(&next);
        merge_count >>= 1;
    }
    stack[len] = cv;
    len + 1
}

/// Finalize a non-empty BLAKE3 CV stack (`stack_len >= 1`) with the final chunk CV `cv`.
#[inline(always)]
fn finalize_cv_stack_with<B: VerifyBackend>(kw: &[u32; 8], stack: &[[u8; 32]; 54], mut stack_len: usize, mut cv: [u8; 32]) -> [u8; 32] {
    while stack_len > 1 {
        stack_len -= 1;
        let pair = pack_pair32(&stack[stack_len], &cv);
        let next = B::compress_block(kw, &pair, 64, 0, KEYED_HASH | PARENT);
        cv = words_to_bytes32(&next);
    }
    let root_pair = pack_pair32(&stack[0], &cv);
    let root_cv = B::compress_block(kw, &root_pair, 64, 0, KEYED_HASH | PARENT | ROOT);
    words_to_bytes32(&root_cv)
}

/// Fast path 1: entire framed message fits in a single 64-byte compression block (`tot <= 64`).
#[inline(always)]
fn hash_framed_1blk_with<B: VerifyBackend>(kw: &[u32; 8], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
    let ctx_len = ctx.len();
    let prefix_len = 2 + ctx_len;
    let msg_len = msg.len();
    let tot = prefix_len + msg_len;
    let mut blk = [0u8; 64];
    blk[0] = 0x00;
    blk[1] = ctx_len as u8;
    let mut i = 0usize;
    while i < ctx_len {
        blk[2 + i] = ctx[i];
        i += 1;
    }
    let mut j = 0usize;
    while j < msg_len {
        blk[prefix_len + j] = msg[j];
        j += 1;
    }
    let cv = B::compress_block(kw, &blk, tot as u32, 0, CHUNK_START | CHUNK_END | ROOT | KEYED_HASH);
    words_to_bytes32(&cv)
}

/// Fast path 2: entire framed message fits in 2 compression blocks (`65..=128 B`).
#[inline(always)]
fn hash_framed_2blk_with<B: VerifyBackend>(kw: &[u32; 8], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
    let ctx_len = ctx.len();
    let prefix_len = 2 + ctx_len;
    let msg_len = msg.len();
    let tot = prefix_len + msg_len;
    let mut buf = [0u8; 128];
    buf[0] = 0x00;
    buf[1] = ctx_len as u8;
    let mut i = 0usize;
    while i < ctx_len {
        buf[2 + i] = ctx[i];
        i += 1;
    }
    let mut j = 0usize;
    while j < msg_len {
        buf[prefix_len + j] = msg[j];
        j += 1;
    }
    let mut blk0 = [0u8; 64];
    let mut k = 0usize;
    while k < 64 {
        blk0[k] = buf[k];
        k += 1;
    }
    let cv0 = B::compress_block(kw, &blk0, 64, 0, CHUNK_START | KEYED_HASH);
    let rem = tot - 64;
    let mut blk1 = [0u8; 64];
    let mut m = 0usize;
    while m < rem {
        blk1[m] = buf[64 + m];
        m += 1;
    }
    let cv1 = B::compress_block(&cv0, &blk1, rem as u32, 0, CHUNK_END | ROOT | KEYED_HASH);
    words_to_bytes32(&cv1)
}

/// Fast path 3: entire framed message fits in a single 1024-byte chunk (`129..=1024 B`).
#[inline(always)]
fn hash_framed_1chunk_with<B: VerifyBackend>(kw: &[u32; 8], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
    let ctx_len = ctx.len();
    let prefix_len = 2 + ctx_len;
    let msg_len = msg.len();
    let tot = prefix_len + msg_len;
    let mut chunk = [0u8; 1024];
    chunk[0] = 0x00;
    chunk[1] = ctx_len as u8;
    let mut i = 0usize;
    while i < ctx_len {
        chunk[2 + i] = ctx[i];
        i += 1;
    }
    let mut j = 0usize;
    while j < msg_len {
        chunk[prefix_len + j] = msg[j];
        j += 1;
    }
    hash_chunk_slice_with::<B>(kw, &chunk, 0, tot, 0, ROOT)
}

/// Multi-chunk BLAKE3 Merkle tree (`tot > 1024`, so >= 2 chunks).
#[inline(always)]
fn hash_framed_multi_with<B: VerifyBackend>(kw: &[u32; 8], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
    let ctx_len = ctx.len();
    let prefix_len = 2 + ctx_len;
    let msg_len = msg.len();
    let mut chunk0 = [0u8; 1024];
    chunk0[0] = 0x00;
    chunk0[1] = ctx_len as u8;
    let mut i = 0usize;
    while i < ctx_len {
        chunk0[2 + i] = ctx[i];
        i += 1;
    }
    let first_msg_bytes = 1024 - prefix_len;
    let mut j = 0usize;
    while j < first_msg_bytes {
        chunk0[prefix_len + j] = msg[j];
        j += 1;
    }

    let mut msg_pos = first_msg_bytes;
    let rem_msg = msg_len - msg_pos; // >= 1
    let tail_len = ((rem_msg - 1) % 1024) + 1;
    let full_chunks = 1 + (rem_msg - tail_len) / 1024; // includes chunk 0!

    let mut stack = [[0u8; 32]; 54];
    let mut stack_len = 0usize;
    let mut chunks_done = 0u64;
    let mut cvs = [[0u8; 32]; 128];
    let mut next_cvs = [[0u8; 32]; 64];
    let mut mid32 = [[0u8; 32]; 32];
    let mut l3_cvs = [[0u8; 32]; 128];
    let mut rem_full = full_chunks;
    let mut first_pending = true;

    // Process aligned 1024-chunk super-slabs (`1 MiB` each!) with ZERO scalar work between SME2 calls:
    // each 128-chunk slab reduces 128 -> 64 -> 32 -> 16 purely in SME2, then 8*16 = 128 level-3 CVs
    // reduce 128 -> 1 once per MiB!
    while rem_full >= 1024 {
        let mut s = 0usize;
        while s < 8 {
            if first_pending {
                B::hash_chunks_with_first(kw, Some(&chunk0), &msg[msg_pos..msg_pos + 127 * 1024], 0, KEYED_HASH, &mut cvs);
                msg_pos += 127 * 1024;
                first_pending = false;
            } else {
                B::hash_chunks_with_first(kw, None, &msg[msg_pos..msg_pos + 128 * 1024], chunks_done + ((s * 128) as u64), KEYED_HASH, &mut cvs);
                msg_pos += 128 * 1024;
            }
            reduce_128_to_16_with::<B>(kw, &cvs, &mut next_cvs, &mut mid32, &mut l3_cvs[s * 16..(s + 1) * 16]);
            s += 1;
        }
        let sub = reduce_pow2_cvs_with::<B>(kw, &mut l3_cvs, &mut next_cvs, 128);
        chunks_done += 1024;
        rem_full -= 1024;
        stack_len = push_cv_merge_with::<B>(kw, &mut stack, stack_len, sub, chunks_done >> 10);
    }

    // Process remaining aligned 128-chunk slabs (`128 KiB` each).
    while rem_full >= 128 {
        if first_pending {
            B::hash_chunks_with_first(kw, Some(&chunk0), &msg[msg_pos..msg_pos + 127 * 1024], 0, KEYED_HASH, &mut cvs);
            msg_pos += 127 * 1024;
            first_pending = false;
        } else {
            B::hash_chunks_with_first(kw, None, &msg[msg_pos..msg_pos + 128 * 1024], chunks_done, KEYED_HASH, &mut cvs);
            msg_pos += 128 * 1024;
        }
        let sub = reduce_pow2_cvs_with::<B>(kw, &mut cvs, &mut next_cvs, 128);
        chunks_done += 128;
        rem_full -= 128;
        stack_len = push_cv_merge_with::<B>(kw, &mut stack, stack_len, sub, chunks_done >> 7);
    }

    // Remaining `< 128` full chunks (e.g. `64 KiB` = exact 64 chunks including `chunk0` -> 4 SME2 groups!).
    if rem_full > 0 {
        let rest_count = if first_pending { rem_full - 1 } else { rem_full };
        let first_opt = if first_pending { Some(&chunk0) } else { None };
        B::hash_chunks_with_first(kw, first_opt, &msg[msg_pos..msg_pos + rest_count * 1024], chunks_done, KEYED_HASH, &mut cvs[..rem_full]);
        msg_pos += rest_count * 1024;

        // Batch-reduce aligned power-of-two blocks (64, 32, 16) via SME2 parents!
        let mut off = 0usize;
        let mut left = rem_full;
        if left >= 64 {
            let sub = reduce_pow2_cvs_with::<B>(kw, &mut cvs, &mut next_cvs, 64);
            chunks_done += 64;
            stack_len = push_cv_merge_with::<B>(kw, &mut stack, stack_len, sub, chunks_done >> 6);
            off = 64;
            left -= 64;
        }
        let mut c = 0usize;
        while c < left {
            chunks_done += 1;
            stack_len = push_cv_merge_with::<B>(kw, &mut stack, stack_len, cvs[off + c], chunks_done);
            c += 1;
        }
    }

    // Final tail chunk (`tail_len in 1..=1024`, never ROOT since `stack_len >= 1`).
    let cv = hash_chunk_slice_with::<B>(kw, msg, msg_pos, tail_len, chunks_done, 0);
    finalize_cv_stack_with::<B>(kw, &stack, stack_len, cv)
}

/// Compute `D_MSG = B3Keyed(k_msg, 0x00 || u8(|ctx|) || ctx || msg)` for any `ctx.len() <= 255`
/// and any message length, using zero-branch short paths (`<= 64 B`, `<= 128 B`, `<= 1024 B`)
/// and aligned 16..128-chunk SME2/NEON batches for long messages.
#[inline]
pub fn hash_d_msg_framed_with<B: VerifyBackend>(k_msg: &[u8; KEY_LEN], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
    let kw = key_bytes_to_words(k_msg);
    let prefix_len = 2 + ctx.len();
    let msg_len = msg.len();
    if prefix_len <= 64 && msg_len <= 64 - prefix_len {
        return hash_framed_1blk_with::<B>(&kw, ctx, msg);
    }
    if prefix_len <= 128 && msg_len <= 128 - prefix_len {
        return hash_framed_2blk_with::<B>(&kw, ctx, msg);
    }
    if msg_len <= 1024 - prefix_len {
        return hash_framed_1chunk_with::<B>(&kw, ctx, msg);
    }
    hash_framed_multi_with::<B>(&kw, ctx, msg)
}

/// 4-call `Fold11` (`4+4+3 -> 3 -> 1`): folds 11 FORS tree roots into `val_0`.
#[inline]
pub fn fold11_with<B: VerifyBackend>(p: &[u8; KEY_LEN], j: u64, roots: &[[u8; N]; FORS_K]) -> [u8; N] {
    let b0 = pack_quad16(&roots[0], &roots[1], &roots[2], &roots[3]);
    let b1 = pack_quad16(&roots[4], &roots[5], &roots[6], &roots[7]);
    let g0 = B::thash16_in64(p, &b0, t_fors_fold(j, 0));
    let g1 = B::thash16_in64(p, &b1, t_fors_fold(j, 1));
    let b2 = pack_triple16(&roots[8], &roots[9], &roots[10]);
    let g2 = B::thash16_in48(p, &b2, t_fors_fold(j, 2));
    let top = pack_triple16(&g0, &g1, &g2);
    B::thash16_in48(p, &top, t_fors_fold(j, 3))
}

/// 11-way level-major FORS `F2(11 x 2^12)` verification + `Fold11`.
#[inline]
pub fn verify_fors_with<B: VerifyBackend>(p: &[u8; KEY_LEN], j: u64, xs: &[u16; FORS_K], sig: &[u8], start_off: usize) -> [u8; N] {
    let mut leaves_in = [[0u8; N]; FORS_K];
    let mut leaf_ctrs = [0u64; FORS_K];
    let mut i = 0usize;
    while i < FORS_K {
        leaves_in[i] = read_node16(sig, start_off + i * N);
        leaf_ctrs[i] = t_fors_leaf(j, i as u8, xs[i]);
        i += 1;
    }
    let mut y = B::thash16_in16_x11(p, &leaves_in, &leaf_ctrs);

    let mut idx = *xs;
    let mut pairs = [[0u8; 32]; FORS_K];
    let mut node_ctrs = [0u64; FORS_K];
    let fors_node_base = t_fors(3, j, 0, 0);
    let mut off = start_off + FORS_K * N;
    let mut h = 1usize;
    while h <= FORS_A {
        let heap_level = 1u16 << (FORS_A - h);
        let mut t = 0usize;
        while t < FORS_K {
            let sib = read_node16(sig, off);
            off += N;
            pairs[t] = if (idx[t] & 1) == 0 { pack_pair16(&y[t], &sib) } else { pack_pair16(&sib, &y[t]) };
            idx[t] >>= 1;
            node_ctrs[t] = fors_node_base | ((t as u64) << 12) | u64::from(heap_level | idx[t]);
            t += 1;
        }
        y = B::thash16_in32_x11(p, &pairs, &node_ctrs);
        h += 1;
    }
    fold11_with::<B>(p, j, &y)
}

/// 21-call zero-copy `QuadFold64` (`64 -> 16 -> 4 -> 1`: `11 + 5`, then `4`, then `1`).
#[inline]
pub fn quadfold64_with<B: VerifyBackend>(p: &[u8; KEY_LEN], layer: u8, pos: u64, ends: &[[u8; N]; WOTS_LEN]) -> [u8; N] {
    let base = t_wots_fold(layer, pos, 0);
    let mut ctr11 = [0u64; 11];
    let mut q = 0usize;
    while q < 11 {
        ctr11[q] = base | (q as u64);
        q += 1;
    }
    let out11 = B::thash16_quad64_x11(p, ends, &ctr11);

    let ctr5 = [base | 11, base | 12, base | 13, base | 14, base | 15];
    let out5 = B::thash16_quad64_x5(p, ends, &ctr5);

    let mut mid16 = [[0u8; N]; 16];
    let mut k = 0usize;
    while k < 11 {
        mid16[k] = out11[k];
        k += 1;
    }
    let mut r = 0usize;
    while r < 5 {
        mid16[11 + r] = out5[r];
        r += 1;
    }

    let ctr4 = [base | 16, base | 17, base | 18, base | 19];
    let mid4 = B::thash16_quad16_x4(p, &mid16, &ctr4);
    let root_blk = pack_quad16(&mid4[0], &mid4[1], &mid4[2], &mid4[3]);
    B::thash16_in64(p, &root_blk, base | 20)
}

#[inline(always)]
fn wots_ctr(ch_base: u64, c: u8, step: u8) -> u64 {
    ch_base | ((c as u64) << 2) | (step as u64)
}

#[inline]
fn wots_wave12<B: VerifyBackend>(
    p: &[u8; KEY_LEN],
    ch_base: u64,
    b4: &[u8; 6],
    b3: &[u8; 9],
    b2: &[u8; 12],
    b1: &[u8; 14],
    mut ends: [[u8; N]; WOTS_LEN],
) -> ([[u8; N]; WOTS_LEN], [[u8; N]; 22]) {
    // Wave 1 (22): b4@0 (0..6), b3@1 (6..15), b2[0..7]@2 (15..22)
    let mut w_in = [[0u8; N]; 22];
    let mut w_ctr = [0u64; 22];
    let mut i = 0usize;
    while i < 6 {
        w_in[i] = ends[b4[i] as usize];
        w_ctr[i] = wots_ctr(ch_base, b4[i], 0);
        i += 1;
    }
    let mut j = 0usize;
    while j < 9 {
        w_in[6 + j] = ends[b3[j] as usize];
        w_ctr[6 + j] = wots_ctr(ch_base, b3[j], 1);
        j += 1;
    }
    let mut k = 0usize;
    while k < 7 {
        w_in[15 + k] = ends[b2[k] as usize];
        w_ctr[15 + k] = wots_ctr(ch_base, b2[k], 2);
        k += 1;
    }
    let mut w_b = B::thash16_in16_x22(p, &w_in, &w_ctr);

    // Wave 2 (22): b4@1 (0..6), b3@2 (6..15), b2[7..12]@2 (15..20), b1[0..2]@3 (20..22)
    let mut i2 = 0usize;
    while i2 < 6 {
        w_ctr[i2] = wots_ctr(ch_base, b4[i2], 1);
        i2 += 1;
    }
    let mut j2 = 0usize;
    while j2 < 9 {
        w_ctr[6 + j2] = wots_ctr(ch_base, b3[j2], 2);
        j2 += 1;
    }
    let mut k2 = 0usize;
    while k2 < 7 {
        ends[b2[k2] as usize] = w_b[15 + k2];
        k2 += 1;
    }
    let mut m2 = 0usize;
    while m2 < 5 {
        w_b[15 + m2] = ends[b2[7 + m2] as usize];
        w_ctr[15 + m2] = wots_ctr(ch_base, b2[7 + m2], 2);
        m2 += 1;
    }
    let mut n2 = 0usize;
    while n2 < 2 {
        w_b[20 + n2] = ends[b1[n2] as usize];
        w_ctr[20 + n2] = wots_ctr(ch_base, b1[n2], 3);
        n2 += 1;
    }
    let w_a = B::thash16_in16_x22(p, &w_b, &w_ctr);
    ends[b1[0] as usize] = w_a[20];
    ends[b1[1] as usize] = w_a[21];
    let mut m2s = 0usize;
    while m2s < 5 {
        ends[b2[7 + m2s] as usize] = w_a[15 + m2s];
        m2s += 1;
    }
    (ends, w_a)
}

#[inline]
fn wots_wave3<B: VerifyBackend>(
    p: &[u8; KEY_LEN],
    ch_base: u64,
    b4: &[u8; 6],
    b3: &[u8; 9],
    b2: &[u8; 12],
    mut ends: [[u8; N]; WOTS_LEN],
    mut w_a: [[u8; N]; 22],
) -> ([[u8; N]; WOTS_LEN], [[u8; N]; 22]) {
    // Wave 3 (22): b4@2 (0..6), b3@3 (6..15), b2[0..7]@3 (15..22)
    let mut w_ctr = [0u64; 22];
    let mut i3 = 0usize;
    while i3 < 6 {
        w_ctr[i3] = wots_ctr(ch_base, b4[i3], 2);
        i3 += 1;
    }
    let mut j3 = 0usize;
    while j3 < 9 {
        w_ctr[6 + j3] = wots_ctr(ch_base, b3[j3], 3);
        j3 += 1;
    }
    let mut k3 = 0usize;
    while k3 < 7 {
        w_a[15 + k3] = ends[b2[k3] as usize];
        w_ctr[15 + k3] = wots_ctr(ch_base, b2[k3], 3);
        k3 += 1;
    }
    let w_c = B::thash16_in16_x22(p, &w_a, &w_ctr);
    let mut j3s = 0usize;
    while j3s < 9 {
        ends[b3[j3s] as usize] = w_c[6 + j3s];
        j3s += 1;
    }
    let mut k3s = 0usize;
    while k3s < 7 {
        ends[b2[k3s] as usize] = w_c[15 + k3s];
        k3s += 1;
    }
    (ends, w_c)
}

#[inline]
fn scatter_wave4(
    mut ends: [[u8; N]; WOTS_LEN],
    b4: &[u8; 6],
    b2: &[u8; 12],
    b1: &[u8; 14],
    w_d: &[[u8; N]; 22],
    last_c: u8,
    last_out: [u8; N],
) -> [[u8; N]; WOTS_LEN] {
    let mut i4s = 0usize;
    while i4s < 6 {
        ends[b4[i4s] as usize] = w_d[i4s];
        i4s += 1;
    }
    let mut m4s = 0usize;
    while m4s < 5 {
        ends[b2[7 + m4s] as usize] = w_d[6 + m4s];
        m4s += 1;
    }
    let mut n4s = 0usize;
    while n4s < 11 {
        ends[b1[2 + n4s] as usize] = w_d[11 + n4s];
        n4s += 1;
    }
    ends[last_c as usize] = last_out;
    ends
}

#[inline]
fn wots_wave4<B: VerifyBackend>(
    p: &[u8; KEY_LEN],
    ch_base: u64,
    b4: &[u8; 6],
    b2: &[u8; 12],
    b1: &[u8; 14],
    ends: [[u8; N]; WOTS_LEN],
    mut w_c: [[u8; N]; 22],
) -> [[u8; N]; WOTS_LEN] {
    // Wave 4 (23 = 22 + 1): b4@3 (0..6), b2[7..12]@3 (6..11), b1[2..13]@3 (11..22), b1[13]@3 (scalar)
    let mut w_ctr = [0u64; 22];
    let mut i4 = 0usize;
    while i4 < 6 {
        w_ctr[i4] = wots_ctr(ch_base, b4[i4], 3);
        i4 += 1;
    }
    let mut m4 = 0usize;
    while m4 < 5 {
        w_c[6 + m4] = ends[b2[7 + m4] as usize];
        w_ctr[6 + m4] = wots_ctr(ch_base, b2[7 + m4], 3);
        m4 += 1;
    }
    let mut n4 = 0usize;
    while n4 < 11 {
        w_c[11 + n4] = ends[b1[2 + n4] as usize];
        w_ctr[11 + n4] = wots_ctr(ch_base, b1[2 + n4], 3);
        n4 += 1;
    }
    let w_d = B::thash16_in16_x22(p, &w_c, &w_ctr);
    let last_c = b1[13];
    let last_in = ends[last_c as usize];
    let last_out = B::thash16_in16(p, &last_in, wots_ctr(ch_base, last_c, 3));
    scatter_wave4(ends, b4, b2, b1, &w_d, last_c, last_out)
}

/// 4-wave LPT lockstep `22 + 22 + 22 + 23 = 89` SIMD `WOTS_VerifyPK` + `QuadFold64`.
#[inline]
pub fn wots_verify_pk_with<B: VerifyBackend>(p: &[u8; KEY_LEN], digest: &[u8; N], sig: &[u8], sig_off: usize, layer: u8, pos: u64) -> [u8; N] {
    let mut ends = [[0u8; N]; WOTS_LEN];
    let mut c = 0usize;
    while c < WOTS_LEN {
        ends[c] = read_node16(sig, sig_off + c * N);
        c += 1;
    }
    let (b4, b3, b2, b1) = wots_mt_buckets(digest);
    let ch_base = t_wots_chain(layer, pos, 0, 0);
    let (ends1, w_a) = wots_wave12::<B>(p, ch_base, &b4, &b3, &b2, &b1, ends);
    let (ends2, w_c) = wots_wave3::<B>(p, ch_base, &b4, &b3, &b2, ends1, w_a);
    let ends3 = wots_wave4::<B>(p, ch_base, &b4, &b2, &b1, ends2, w_c);
    quadfold64_with::<B>(p, layer, pos, &ends3)
}

/// Walk a Design X binary-heap `HT_NODE` authentication path up `hl` levels.
#[inline]
pub fn walk_ht_path_with<B: VerifyBackend>(
    p: &[u8; KEY_LEN],
    leaf: &[u8; N],
    sig: &[u8],
    auth_off: usize,
    layer: u8,
    tree: u64,
    hl: u8,
    leaf_index: u64,
) -> [u8; N] {
    let mut cur = *leaf;
    let mut u = leaf_index;
    let mut h = 1u8;
    while h <= hl {
        let sib = read_node16(sig, auth_off + ((h - 1) as usize) * N);
        let pair = if (u & 1) == 0 { pack_pair16(&cur, &sib) } else { pack_pair16(&sib, &cur) };
        u >>= 1;
        cur = B::thash16_in32(p, &pair, t_ht_node(layer, tree, hl, h, u));
        h += 1;
    }
    cur
}

/// Reconstruct the candidate top-layer Merkle root from `(hdr, x, sig)`.
#[inline]
pub fn reconstruct_root_from_x_with<B: VerifyBackend>(hdr: &ParsedHeader, x: &[u8; 32], sig: &[u8]) -> [u8; N] {
    let (xs, j) = parse_selector(x, hdr.shape, hdr.e_hi);
    let mut off = hdr.shape.header_len();
    let mut cur = verify_fors_with::<B>(&hdr.p, j, &xs, sig, off);
    off += FORS_K * (1 + FORS_A) * N;

    let mut rem = j;
    let layers = hdr.shape.layers();
    let mut l = 0usize;
    while l < layers {
        let hl = hdr.shape.height(l);
        let leaf_mask = (1u64 << hl) - 1;
        let leaf = rem & leaf_mask;
        let tree = rem >> hl;
        let pos = (tree << hl) | leaf;
        rem = tree;

        cur = wots_verify_pk_with::<B>(&hdr.p, &cur, sig, off, l as u8, pos);
        off += WOTS_LAYER_LEN;
        cur = walk_ht_path_with::<B>(&hdr.p, &cur, sig, off, l as u8, tree, hl, leaf);
        off += (hl as usize) * N;
        l += 1;
    }
    cur
}

/// Verify a single parsed signature against `(vk, ctx, msg)` using parametric backend `B`.
#[inline]
pub fn verify_parsed_with<B: VerifyBackend>(vk: &[u8; VERIFYING_KEY_LEN], hdr: &ParsedHeader, ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    let k_msg = derive_k_msg_with::<B>(&hdr.p, vk, &hdr.r, hdr.shape, hdr.e_hi);
    let d_msg = hash_d_msg_framed_with::<B>(&k_msg, ctx, msg);
    let x = derive_x_with::<B>(&hdr.p, &d_msg, &hdr.r);
    let root = reconstruct_root_from_x_with::<B>(hdr, &x, sig);
    let candidate_vk = compute_vk_with::<B>(&hdr.p, &root, hdr.shape.to_bytes());
    B::ct_eq_24(&candidate_vk, vk)
}

/// Top-level end-to-end formally verified `VerifyingKey::verify()` entry point,
/// parameterized over `B: VerifyBackend`.
#[inline]
pub fn verify_with_backend<B: VerifyBackend>(vk: &[u8; VERIFYING_KEY_LEN], ctx: &[u8], message: &[u8], signature: &[u8]) -> Result<(), VerifyError> {
    if ctx.len() > MAX_CTX_LEN {
        return Err(VerifyError::ContextTooLong);
    }
    let hdr = match parse_and_validate_header(signature) {
        Some(h) => h,
        None => return Err(VerifyError::InvalidHeader),
    };
    if verify_parsed_with::<B>(vk, &hdr, ctx, message, signature) { Ok(()) } else { Err(VerifyError::InvalidSignature) }
}
