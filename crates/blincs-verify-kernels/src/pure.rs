//! Pure `#![no_std]` safe-Rust 7-round stock BLAKE3 compression and leaf kernel reference.
//! Extracted directly by Charon + Aeneas with 0 axioms and proved equivalent to the mathematical
//! BLAKE3 specification in Lean 4.36.0.

use crate::{BLAKE3_IV, CHUNK_END, CHUNK_START, PARENT, VerifyBackend, key_bytes_to_words, words_to_bytes16, words_to_bytes32};

const MSG_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const TWEAK_FLAGS: u32 = 27; // CHUNK_START | CHUNK_END | ROOT | KEYED_HASH
const VK_DOMAIN: [u8; 12] = *b"BLINCS-VK-v1";

#[inline(always)]
fn rotr32(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (32 - n))
}

#[inline(always)]
fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
    s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
    s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = rotr32(s[b] ^ s[c], 7);
}

#[inline(always)]
fn round(s: &mut [u32; 16], m: &[u32; 16]) {
    g(s, 0, 4, 8, 12, m[0], m[1]);
    g(s, 1, 5, 9, 13, m[2], m[3]);
    g(s, 2, 6, 10, 14, m[4], m[5]);
    g(s, 3, 7, 11, 15, m[6], m[7]);
    g(s, 0, 5, 10, 15, m[8], m[9]);
    g(s, 1, 6, 11, 12, m[10], m[11]);
    g(s, 2, 7, 8, 13, m[12], m[13]);
    g(s, 3, 4, 9, 14, m[14], m[15]);
}

#[inline(always)]
fn permute(m: &[u32; 16]) -> [u32; 16] {
    let mut out = [0u32; 16];
    let mut i = 0usize;
    while i < 16 {
        out[i] = m[MSG_PERM[i]];
        i += 1;
    }
    out
}

/// Exact 7-round stock BLAKE3 compression (`BLAKE3f`) returning the 8 chaining-value words.
#[inline]
pub fn blake3_compress_cv(cv: &[u32; 8], block: &[u8; 64], block_len: u32, counter: u64, flags: u32) -> [u32; 8] {
    let mut m = [0u32; 16];
    let mut i = 0usize;
    while i < 16 {
        let o = 4 * i;
        m[i] = u32::from_le_bytes([block[o], block[o + 1], block[o + 2], block[o + 3]]);
        i += 1;
    }
    let mut s = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        BLAKE3_IV[0],
        BLAKE3_IV[1],
        BLAKE3_IV[2],
        BLAKE3_IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    round(&mut s, &m);
    m = permute(&m);
    round(&mut s, &m);
    m = permute(&m);
    round(&mut s, &m);
    m = permute(&m);
    round(&mut s, &m);
    m = permute(&m);
    round(&mut s, &m);
    m = permute(&m);
    round(&mut s, &m);
    m = permute(&m);
    round(&mut s, &m);

    [s[0] ^ s[8], s[1] ^ s[9], s[2] ^ s[10], s[3] ^ s[11], s[4] ^ s[12], s[5] ^ s[13], s[6] ^ s[14], s[7] ^ s[15]]
}

#[inline]
fn thash16_padded(key: &[u8; 32], block: &[u8; 64], block_len: u32, counter: u64) -> [u8; 16] {
    let kw = key_bytes_to_words(key);
    let out = blake3_compress_cv(&kw, block, block_len, counter, TWEAK_FLAGS);
    words_to_bytes16(&out)
}

#[inline]
fn thash32_padded(key: &[u8; 32], block: &[u8; 64], block_len: u32, counter: u64) -> [u8; 32] {
    let kw = key_bytes_to_words(key);
    let out = blake3_compress_cv(&kw, block, block_len, counter, TWEAK_FLAGS);
    words_to_bytes32(&out)
}

#[inline]
fn pack_quad16(a: &[u8; 16], b: &[u8; 16], c: &[u8; 16], d: &[u8; 16]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut i = 0usize;
    while i < 16 {
        out[i] = a[i];
        out[16 + i] = b[i];
        out[32 + i] = c[i];
        out[48 + i] = d[i];
        i += 1;
    }
    out
}

#[inline]
fn hash_one_chunk_1024(key_words: &[u32; 8], chunk: &[u8], chunk_counter: u64, flags: u32) -> [u8; 32] {
    let mut cv = *key_words;
    let mut b = 0usize;
    while b < 16 {
        let mut blk = [0u8; 64];
        let base = b * 64;
        let mut j = 0usize;
        while j < 64 {
            blk[j] = chunk[base + j];
            j += 1;
        }
        let bf = flags | (if b == 0 { CHUNK_START } else { 0 }) | (if b == 15 { CHUNK_END } else { 0 });
        cv = blake3_compress_cv(&cv, &blk, 64, chunk_counter, bf);
        b += 1;
    }
    words_to_bytes32(&cv)
}

/// Pure safe-Rust reference implementation of [`VerifyBackend`].
pub struct PureBackend;

impl VerifyBackend for PureBackend {
    #[inline]
    fn compress_block(cv: &[u32; 8], block: &[u8; 64], block_len: u32, counter: u64, flags: u32) -> [u32; 8] {
        blake3_compress_cv(cv, block, block_len, counter, flags)
    }

    #[inline]
    fn thash16_in16(key: &[u8; 32], input: &[u8; 16], counter: u64) -> [u8; 16] {
        let mut blk = [0u8; 64];
        let mut i = 0usize;
        while i < 16 {
            blk[i] = input[i];
            i += 1;
        }
        thash16_padded(key, &blk, 16, counter)
    }

    #[inline]
    fn thash16_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 16] {
        let mut blk = [0u8; 64];
        let mut i = 0usize;
        while i < 32 {
            blk[i] = input[i];
            i += 1;
        }
        thash16_padded(key, &blk, 32, counter)
    }

    #[inline]
    fn thash16_in48(key: &[u8; 32], input: &[u8; 48], counter: u64) -> [u8; 16] {
        let mut blk = [0u8; 64];
        let mut i = 0usize;
        while i < 48 {
            blk[i] = input[i];
            i += 1;
        }
        thash16_padded(key, &blk, 48, counter)
    }

    #[inline]
    fn thash16_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 16] {
        thash16_padded(key, input, 64, counter)
    }

    #[inline]
    fn thash32_in60(key: &[u8; 32], input: &[u8; 60], counter: u64) -> [u8; 32] {
        let mut blk = [0u8; 64];
        let mut i = 0usize;
        while i < 60 {
            blk[i] = input[i];
            i += 1;
        }
        thash32_padded(key, &blk, 60, counter)
    }

    #[inline]
    fn thash32_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 32] {
        thash32_padded(key, input, 64, counter)
    }

    #[inline]
    fn vk_commit_24(p: &[u8; 32], root: &[u8; 16], shape4: [u8; 4]) -> [u8; 24] {
        let mut blk = [0u8; 64];
        let mut i = 0usize;
        while i < 12 {
            blk[i] = VK_DOMAIN[i];
            i += 1;
        }
        let mut j = 0usize;
        while j < 32 {
            blk[12 + j] = p[j];
            j += 1;
        }
        let mut k = 0usize;
        while k < 16 {
            blk[44 + k] = root[k];
            k += 1;
        }
        blk[60] = shape4[0];
        blk[61] = shape4[1];
        blk[62] = shape4[2];
        blk[63] = shape4[3];
        let cv = blake3_compress_cv(&BLAKE3_IV, &blk, 64, 0, 11);
        let full = words_to_bytes32(&cv);
        let mut out = [0u8; 24];
        let mut m = 0usize;
        while m < 24 {
            out[m] = full[m];
            m += 1;
        }
        out
    }

    #[inline]
    fn ct_eq_24(a: &[u8; 24], b: &[u8; 24]) -> bool {
        let mut diff = 0u8;
        let mut i = 0usize;
        while i < 24 {
            diff |= a[i] ^ b[i];
            i += 1;
        }
        diff == 0
    }

    #[inline]
    fn thash16_in16_x11(key: &[u8; 32], inputs: &[[u8; 16]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        let mut out = [[0u8; 16]; 11];
        let mut i = 0usize;
        while i < 11 {
            out[i] = Self::thash16_in16(key, &inputs[i], ctrs[i]);
            i += 1;
        }
        out
    }

    #[inline]
    fn thash16_in32_x11(key: &[u8; 32], inputs: &[[u8; 32]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        let mut out = [[0u8; 16]; 11];
        let mut i = 0usize;
        while i < 11 {
            out[i] = Self::thash16_in32(key, &inputs[i], ctrs[i]);
            i += 1;
        }
        out
    }

    #[inline]
    fn thash16_in16_x22(key: &[u8; 32], inputs: &[[u8; 16]; 22], ctrs: &[u64; 22]) -> [[u8; 16]; 22] {
        let mut out = [[0u8; 16]; 22];
        let mut i = 0usize;
        while i < 22 {
            out[i] = Self::thash16_in16(key, &inputs[i], ctrs[i]);
            i += 1;
        }
        out
    }

    #[inline]
    fn thash16_quad64_x11(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        let mut out = [[0u8; 16]; 11];
        let mut q = 0usize;
        while q < 11 {
            let b = pack_quad16(&ends[4 * q], &ends[4 * q + 1], &ends[4 * q + 2], &ends[4 * q + 3]);
            out[q] = Self::thash16_in64(key, &b, ctrs[q]);
            q += 1;
        }
        out
    }

    #[inline]
    fn thash16_quad64_x5(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 5]) -> [[u8; 16]; 5] {
        let mut out = [[0u8; 16]; 5];
        let mut r = 0usize;
        while r < 5 {
            let q = 11 + r;
            let b = pack_quad16(&ends[4 * q], &ends[4 * q + 1], &ends[4 * q + 2], &ends[4 * q + 3]);
            out[r] = Self::thash16_in64(key, &b, ctrs[r]);
            r += 1;
        }
        out
    }

    #[inline]
    fn thash16_quad16_x4(key: &[u8; 32], mid16: &[[u8; 16]; 16], ctrs: &[u64; 4]) -> [[u8; 16]; 4] {
        let mut out = [[0u8; 16]; 4];
        let mut r = 0usize;
        while r < 4 {
            let b = pack_quad16(&mid16[4 * r], &mid16[4 * r + 1], &mid16[4 * r + 2], &mid16[4 * r + 3]);
            out[r] = Self::thash16_in64(key, &b, ctrs[r]);
            r += 1;
        }
        out
    }

    #[inline]
    fn hash_chunks_with_first(
        key_words: &[u32; 8],
        first_chunk: Option<&[u8; 1024]>,
        rest_chunks: &[u8],
        start_chunk: u64,
        flags: u32,
        out_cvs: &mut [[u8; 32]],
    ) {
        let n = out_cvs.len();
        let mut i = 0usize;
        let mut rest_idx = 0usize;
        if let Some(c0) = first_chunk {
            if n > 0 {
                out_cvs[0] = hash_one_chunk_1024(key_words, c0, start_chunk, flags);
                i = 1;
            }
        }
        while i < n {
            out_cvs[i] = hash_one_chunk_1024(key_words, &rest_chunks[rest_idx * 1024..(rest_idx + 1) * 1024], start_chunk + (i as u64), flags);
            i += 1;
            rest_idx += 1;
        }
    }

    #[inline]
    fn hash_adjacent_parents(key_words: &[u32; 8], children: &[[u8; 32]], flags: u32, out_cvs: &mut [[u8; 32]]) {
        let n = out_cvs.len();
        let pf = flags | PARENT;
        let mut i = 0usize;
        while i < n {
            let left = &children[2 * i];
            let right = &children[2 * i + 1];
            let mut pair = [0u8; 64];
            let mut j = 0usize;
            while j < 32 {
                pair[j] = left[j];
                pair[32 + j] = right[j];
                j += 1;
            }
            let cv = blake3_compress_cv(key_words, &pair, 64, 0, pf);
            out_cvs[i] = words_to_bytes32(&cv);
            i += 1;
        }
    }
}
