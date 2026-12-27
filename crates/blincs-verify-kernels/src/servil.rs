//! Safe `#![no_std]` [`VerifyBackend`] backed directly on `blake3-servil-core` (`0.21.0`).
//!
//! Zero custom C/ASM kernels, zero `unsafe`, zero `build.rs`, zero `sysctl` probes:
//! - `<= 32 B` single-block tweaks hit `blake3_servil_aarch64_compress_at{16,32}` (#759/#784).
//! - `n = 4, 5` 64-byte quad-folds hit compact 1.45 KiB rolled NEON `x4` (#780/#786).
//! - `n = 11, 22` FORS/WOTS batches hit direct-load NEON `p11` (or SME2 overlap #769).
//! - Multi-chunk framed `D_MSG` hits `convenience::Hasher`'s framed prefix+body bridge (#782/#785).

use crate::{SignBackend, StreamHasher, VerifyBackend};
use blake3_servil_core::Mode;
use blake3_servil_core::convenience::Hasher;
use blake3_servil_core::throughput::{Compressor, TreeHasher};

const VK_DOMAIN: [u8; 12] = *b"BLINCS-VK-v1";

/// `blake3-servil-core`-backed [`VerifyBackend`] (zero custom kernels, `#![forbid(unsafe_code)]`).
pub struct Blake3ServilBackend;

#[inline(always)]
fn init() {
    blake3_servil_core::initialize();
}

impl VerifyBackend for Blake3ServilBackend {
    #[inline(always)]
    fn thash16_in16(key: &[u8; 32], input: &[u8; 16], counter: u64) -> [u8; 16] {
        init();
        let full = *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes();
        let mut out = [0u8; 16];
        out.copy_from_slice(&full[..16]);
        out
    }

    #[inline(always)]
    fn thash16_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 16] {
        init();
        let full = *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes();
        let mut out = [0u8; 16];
        out.copy_from_slice(&full[..16]);
        out
    }

    #[inline(always)]
    fn thash16_in48(key: &[u8; 32], input: &[u8; 48], counter: u64) -> [u8; 16] {
        init();
        let full = *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes();
        let mut out = [0u8; 16];
        out.copy_from_slice(&full[..16]);
        out
    }

    #[inline(always)]
    fn thash16_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 16] {
        init();
        let full = *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes();
        let mut out = [0u8; 16];
        out.copy_from_slice(&full[..16]);
        out
    }

    #[inline(always)]
    fn thash32_in60(key: &[u8; 32], input: &[u8; 60], counter: u64) -> [u8; 32] {
        init();
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes()
    }

    #[inline(always)]
    fn thash32_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 32] {
        init();
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes()
    }

    #[inline(always)]
    fn vk_commit_24(p: &[u8; 32], root: &[u8; 16], shape4: [u8; 4]) -> [u8; 24] {
        init();
        let mut blk = [0u8; 64];
        blk[0..12].copy_from_slice(&VK_DOMAIN);
        blk[12..44].copy_from_slice(p);
        blk[44..60].copy_from_slice(root);
        blk[60..64].copy_from_slice(&shape4);
        let full = *Compressor::new(Mode::Plain).on_this_core().compress_at(&blk, 0).as_bytes();
        let mut out = [0u8; 24];
        out.copy_from_slice(&full[..24]);
        out
    }

    #[inline(always)]
    fn ct_eq_24(a: &[u8; 24], b: &[u8; 24]) -> bool {
        let mut diff = 0u8;
        let mut i = 0usize;
        while i < 24 {
            diff |= a[i] ^ b[i];
            i += 1;
        }
        core::hint::black_box(diff) == 0
    }

    #[inline(always)]
    fn thash16_in16_x11(key: &[u8; 32], inputs: &[[u8; 16]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        init();
        let mut out = [[0u8; 16]; 11];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(inputs, ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_in32_x11(key: &[u8; 32], inputs: &[[u8; 32]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        init();
        let mut out = [[0u8; 16]; 11];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(inputs, ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_in16_x22(key: &[u8; 32], inputs: &[[u8; 16]; 22], ctrs: &[u64; 22]) -> [[u8; 16]; 22] {
        init();
        let mut out = [[0u8; 16]; 22];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(inputs, ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_in16_x23(key: &[u8; 32], inputs: &[[u8; 16]; 23], ctrs: &[u64; 23]) -> [[u8; 16]; 23] {
        init();
        let mut out = [[0u8; 16]; 23];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(inputs, ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_quad64_x16(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 16]) -> [[u8; 16]; 16] {
        init();
        let (quads, _) = ends.as_flattened().as_chunks::<64>();
        let mut out = [[0u8; 16]; 16];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(&quads[..16], ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_quad16_x4(key: &[u8; 32], mid16: &[[u8; 16]; 16], ctrs: &[u64; 4]) -> [[u8; 16]; 4] {
        init();
        let (quads, _) = mid16.as_flattened().as_chunks::<64>();
        let mut out = [[0u8; 16]; 4];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(&quads[..4], ctrs, &mut out);
        out
    }

    #[inline]
    fn hash_d_msg_framed(k_msg: &[u8; 32], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
        assert!(ctx.len() <= 255, "BLINCS context exceeds 255 bytes");
        init();
        let prefix_len = 2 + ctx.len();
        let tot = prefix_len + msg.len();
        if tot <= 64 {
            let mut blk = [0u8; 64];
            blk[0] = 0x00;
            blk[1] = ctx.len() as u8;
            blk[2..prefix_len].copy_from_slice(ctx);
            blk[prefix_len..tot].copy_from_slice(msg);
            return *Compressor::new(Mode::Keyed(k_msg)).on_this_core().compress_at(&blk[..tot], 0).as_bytes();
        }
        if tot <= 1024 {
            let mut buf = [0u8; 1024];
            buf[0] = 0x00;
            buf[1] = ctx.len() as u8;
            buf[2..prefix_len].copy_from_slice(ctx);
            buf[prefix_len..tot].copy_from_slice(msg);
            return *TreeHasher::new(Mode::Keyed(k_msg)).on_this_core().hash(&buf[..tot]).as_bytes();
        }
        let mut h = Hasher::new(Mode::Keyed(k_msg), Some(tot as u64));
        h.update(&[0x00, ctx.len() as u8]);
        h.update(ctx);
        h.update(msg);
        *h.finalize().as_bytes()
    }
}

/// Zero-overhead `blake3-servil-core` streaming keyed BLAKE3 hasher.
#[repr(transparent)]
pub struct ServilStreamHasher(Hasher);

impl StreamHasher for ServilStreamHasher {
    #[inline(always)]
    fn new_keyed(key: &[u8; 32]) -> Self {
        blake3_servil_core::initialize();
        Self(Hasher::new(Mode::Keyed(key), None))
    }

    #[inline(always)]
    fn update(&mut self, input: &[u8]) {
        self.0.update(input);
    }

    #[inline(always)]
    fn finalize(&self) -> [u8; 32] {
        *self.0.finalize().as_bytes()
    }
}

impl SignBackend for Blake3ServilBackend {
    #[inline(always)]
    fn thash32_in4(key: &[u8; 32], input: &[u8; 4], counter: u64) -> [u8; 32] {
        init();
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes()
    }

    #[inline(always)]
    fn thash32_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 32] {
        init();
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes()
    }

    #[inline(always)]
    fn thash32_in36(key: &[u8; 32], input: &[u8; 36], counter: u64) -> [u8; 32] {
        init();
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes()
    }

    #[inline]
    fn hash_d_salt_framed(k_in: &[u8; 32], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
        assert!(ctx.len() <= 255, "BLINCS context exceeds 255 bytes");
        init();
        let prefix_len = 10 + ctx.len();
        let tot = prefix_len + msg.len();
        if tot <= 64 {
            let mut blk = [0u8; 64];
            blk[8] = 0x00;
            blk[9] = ctx.len() as u8;
            blk[10..prefix_len].copy_from_slice(ctx);
            blk[prefix_len..tot].copy_from_slice(msg);
            return *Compressor::new(Mode::Keyed(k_in)).on_this_core().compress_at(&blk[..tot], 0).as_bytes();
        }
        if tot <= 1024 {
            let mut buf = [0u8; 1024];
            buf[8] = 0x00;
            buf[9] = ctx.len() as u8;
            buf[10..prefix_len].copy_from_slice(ctx);
            buf[prefix_len..tot].copy_from_slice(msg);
            return *TreeHasher::new(Mode::Keyed(k_in)).on_this_core().hash(&buf[..tot]).as_bytes();
        }
        let mut h = Hasher::new(Mode::Keyed(k_in), Some(tot as u64));
        h.update(&[0u8, 0, 0, 0, 0, 0, 0, 0, 0x00, ctx.len() as u8]);
        h.update(ctx);
        h.update(msg);
        *h.finalize().as_bytes()
    }

    #[inline(always)]
    fn ct_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
        let mut diff = 0u8;
        let mut i = 0usize;
        while i < 16 {
            diff |= a[i] ^ b[i];
            i += 1;
        }
        core::hint::black_box(diff) == 0
    }

    #[inline(always)]
    fn fors_prf_4(sk_tree: &[u8; 32], base_ctr: u64) -> [[u8; 16]; 4] {
        init();
        let mut out = [[0u8; 16]; 4];
        let (pairs, _) = out.as_flattened_mut().as_chunks_mut::<32>();
        Compressor::new(Mode::Keyed(sk_tree)).on_this_core().compress_counter_range(&[], base_ctr, &mut pairs[..2]);
        out
    }

    #[inline(always)]
    fn fors_leaves_4(p: &[u8; 32], raw4: &[[u8; 16]; 4], base_ctr: u64) -> [[u8; 16]; 4] {
        init();
        let mut out = [[0u8; 16]; 4];
        Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(raw4, base_ctr, 1, 1, &mut out);
        out
    }

    #[inline(always)]
    fn wots_prf_64(sk_tree: &[u8; 32], base_ctr: u64) -> [[u8; 16]; 64] {
        init();
        let mut out = [[0u8; 16]; 64];
        let (pairs, _) = out.as_flattened_mut().as_chunks_mut::<32>();
        Compressor::new(Mode::Keyed(sk_tree)).on_this_core().compress_counter_range(&[], base_ctr, &mut pairs[..32]);
        out
    }

    #[inline(always)]
    fn wots_chains_64_step1(p: &[u8; 32], cur: &[[u8; 16]; 64], base_ctr: u64) -> [[u8; 16]; 64] {
        init();
        let mut out = [[0u8; 16]; 64];
        Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(cur, base_ctr, 4, 1, &mut out);
        out
    }

    #[inline(always)]
    fn wots_chains_64_step4(p: &[u8; 32], raw: &[[u8; 16]; 64], base_ctr: u64) -> [[u8; 16]; 64] {
        init();
        let mut out = [[0u8; 16]; 64];
        Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(raw, base_ctr, 4, 4, &mut out);
        out
    }
}
