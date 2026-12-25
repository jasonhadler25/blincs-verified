//! Zero-dependency leaf BLAKE3 kernels for `blincs-verify`.
//!
//! - [`PureBackend`] is 100% safe `#![no_std]` Rust extracted directly by Charon + Aeneas with 0 axioms.
//! - On `aarch64` (without `pure-rust`), [`DefaultVerifyBackend`] selects `aarch64_ffi::FastAarch64Backend`,
//!   calling 16 straight-line zero-branch NEON/scalar kernels + 2 SME2 512-bit bulk chunk/parent
//!   kernels, every single one proved in Z3 5.5.0 directly against stock 7-round BLAKE3.

#![no_std]

pub mod pure;

#[cfg(all(target_arch = "aarch64", not(feature = "pure-rust")))]
pub mod aarch64_ffi;

pub use pure::PureBackend;

#[cfg(all(target_arch = "aarch64", not(feature = "pure-rust")))]
pub type DefaultVerifyBackend = aarch64_ffi::FastAarch64Backend;

#[cfg(not(all(target_arch = "aarch64", not(feature = "pure-rust"))))]
pub type DefaultVerifyBackend = pure::PureBackend;

/// Standard BLAKE3 initialization vector words.
pub const BLAKE3_IV: [u32; 8] = [0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A, 0x510E_527F, 0x9B05_688C, 0x1F83_D9AB, 0x5BE0_CD19];

/// BLAKE3 `CHUNK_START` domain flag.
pub const CHUNK_START: u32 = 1;
/// BLAKE3 `CHUNK_END` domain flag.
pub const CHUNK_END: u32 = 2;
/// BLAKE3 `PARENT` domain flag.
pub const PARENT: u32 = 4;
/// BLAKE3 `ROOT` domain flag.
pub const ROOT: u32 = 8;
/// BLAKE3 `KEYED_HASH` domain flag.
pub const KEYED_HASH: u32 = 16;

/// Decode a 32-byte key into 8 little-endian `u32` words.
#[inline(always)]
pub fn key_bytes_to_words(key: &[u8; 32]) -> [u32; 8] {
    let mut out = [0u32; 8];
    let mut i = 0usize;
    while i < 8 {
        let o = 4 * i;
        out[i] = u32::from_le_bytes([key[o], key[o + 1], key[o + 2], key[o + 3]]);
        i += 1;
    }
    out
}

/// Encode the first 4 chaining-value words into 16 little-endian bytes.
#[inline(always)]
pub fn words_to_bytes16(w: &[u32; 8]) -> [u8; 16] {
    let mut out = [0u8; 16];
    let mut i = 0usize;
    while i < 4 {
        let b = w[i].to_le_bytes();
        let o = 4 * i;
        out[o] = b[0];
        out[o + 1] = b[1];
        out[o + 2] = b[2];
        out[o + 3] = b[3];
        i += 1;
    }
    out
}

/// Encode all 8 chaining-value words into 32 little-endian bytes.
#[inline(always)]
pub fn words_to_bytes32(w: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < 8 {
        let b = w[i].to_le_bytes();
        let o = 4 * i;
        out[o] = b[0];
        out[o + 1] = b[1];
        out[o + 2] = b[2];
        out[o + 3] = b[3];
        i += 1;
    }
    out
}

/// Minimal parametric cryptographic backend contract for `blincs-verify`.
///
/// Every method corresponds to an exact 7-round stock BLAKE3 compression (or fixed-arity batch of
/// independent compressions). Lean 4.36.0 proves `VerifyingKey::verify` correct for ANY `B`
/// satisfying this contract; Z3 5.5.0 proves `FastAarch64Backend`'s linked ARM64 NEON + SME2
/// instructions satisfy it.
pub trait VerifyBackend {
    fn compress_block(cv: &[u32; 8], block: &[u8; 64], block_len: u32, counter: u64, flags: u32) -> [u32; 8];
    fn thash16_in16(key: &[u8; 32], input: &[u8; 16], counter: u64) -> [u8; 16];
    fn thash16_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 16];
    fn thash16_in48(key: &[u8; 32], input: &[u8; 48], counter: u64) -> [u8; 16];
    fn thash16_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 16];
    fn thash32_in60(key: &[u8; 32], input: &[u8; 60], counter: u64) -> [u8; 32];
    fn thash32_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 32];
    fn vk_commit_24(p: &[u8; 32], root: &[u8; 16], shape4: [u8; 4]) -> [u8; 24];
    fn ct_eq_24(a: &[u8; 24], b: &[u8; 24]) -> bool;

    fn thash16_in16_x11(key: &[u8; 32], inputs: &[[u8; 16]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11];
    fn thash16_in32_x11(key: &[u8; 32], inputs: &[[u8; 32]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11];
    fn thash16_in16_x22(key: &[u8; 32], inputs: &[[u8; 16]; 22], ctrs: &[u64; 22]) -> [[u8; 16]; 22];
    fn thash16_quad64_x11(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 11]) -> [[u8; 16]; 11];
    fn thash16_quad64_x5(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 5]) -> [[u8; 16]; 5];
    fn thash16_quad16_x4(key: &[u8; 32], mid16: &[[u8; 16]; 16], ctrs: &[u64; 4]) -> [[u8; 16]; 4];

    fn hash_chunks_with_first(
        key_words: &[u32; 8],
        first_chunk: Option<&[u8; 1024]>,
        rest_chunks: &[u8],
        start_chunk: u64,
        flags: u32,
        out_cvs: &mut [[u8; 32]],
    );
    fn hash_adjacent_parents(key_words: &[u32; 8], children: &[[u8; 32]], flags: u32, out_cvs: &mut [[u8; 32]]);
}
