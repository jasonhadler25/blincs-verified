//! Minimal `extern "C"` FFI bridge for the Z3-verified AArch64 NEON + SME2 leaf kernels.
//! Every single linked function called here is verified by Z3 5.5.0 directly against the
//! mathematical 7-round BLAKE3 specification.

#![allow(unsafe_code)]

use crate::{CHUNK_END, CHUNK_START, PARENT, VerifyBackend, key_bytes_to_words, words_to_bytes32};
use core::sync::atomic::{AtomicU8, Ordering};

unsafe extern "C" {
    fn blincs_vk_thash16_in16(key: *const u8, input: *const u8, t: u64, out: *mut u8);
    fn blincs_vk_thash16_in32(key: *const u8, input: *const u8, t: u64, out: *mut u8);
    fn blincs_vk_thash16_in48(key: *const u8, input: *const u8, t: u64, out: *mut u8);
    fn blincs_vk_thash16_in64(key: *const u8, input: *const u8, t: u64, out: *mut u8);
    fn blincs_vk_thash32_in60(key: *const u8, input: *const u8, t: u64, out: *mut u8);
    fn blincs_vk_thash32_in64(key: *const u8, input: *const u8, t: u64, out: *mut u8);
    fn blincs_vk_compress_block(cv: *const u32, blk: *const u8, blen: u32, ctr: u64, flags: u32, out_cv: *mut u32);
    fn blincs_vk_commit_24(p: *const u8, root: *const u8, shape4: *const u8, out: *mut u8);
    fn blincs_vk_ct_eq24(a: *const u8, b: *const u8) -> u32;
    fn blincs_vk_thash16_in64_x4(key: *const u8, input: *const u8, t: *const u64, out: *mut u8);
    fn blincs_vk_thash16_in64_x5(key: *const u8, input: *const u8, t: *const u64, out: *mut u8);
    fn blincs_vk_compress_x8_cv(cv_in: *const u32, blk: *const u8, ctr: *const u64, blen: u32, flags: u32, cv_out: *mut u32);

    fn blincs_vk_p11_tweak16(key_u32: *const u32, inputs: *const u8, ctrs: *const u64, out: *mut u8);
    fn blincs_vk_p22_tweak16(key_u32: *const u32, inputs: *const u8, ctrs: *const u64, out: *mut u8);
    fn blincs_vk_p11_tweak32(key_u32: *const u32, inputs: *const u8, ctrs: *const u64, out: *mut u8);
    fn blincs_vk_p11_tweak64(key_u32: *const u32, inputs: *const u8, ctrs: *const u64, out: *mut u8);

    fn blincs_vk_sme2_svl_lanes() -> u64;
    fn blincs_vk_sme2_hash16_chunks_512(inputs: *const *const u8, key_u32: *const u32, counter: u64, flags: u32, out: *mut u8, groups: u64) -> u64;
    fn blincs_vk_sme2_hash16_parents_512(pairs: *const u8, key_u32: *const u32, counter: u64, flags: u32, out: *mut u8, groups: u64) -> u64;
}

// 0 = unknown, 1 = no SME2-512, 2 = SME2-512 supported.
static SME2_STATE: AtomicU8 = AtomicU8::new(0);

#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn sysctlbyname(name: *const u8, oldp: *mut core::ffi::c_void, oldlenp: *mut usize, newp: *const core::ffi::c_void, newlen: usize) -> i32;
}

#[inline]
fn detect_sme2_512() -> bool {
    #[cfg(target_os = "macos")]
    {
        let mut val: u32 = 0;
        let mut len: usize = core::mem::size_of::<u32>();
        let rc = unsafe {
            sysctlbyname(b"hw.optional.arm.FEAT_SME2\0".as_ptr(), (&mut val as *mut u32).cast::<core::ffi::c_void>(), &mut len, core::ptr::null(), 0)
        };
        if rc == 0 && val != 0 {
            return unsafe { blincs_vk_sme2_svl_lanes() } == 16;
        }
        false
    }
    #[cfg(not(target_os = "macos"))]
    {
        false
    }
}

#[inline(always)]
fn has_sme2_512() -> bool {
    let s = SME2_STATE.load(Ordering::Relaxed);
    if s != 0 {
        return s == 2;
    }
    let ok = detect_sme2_512();
    SME2_STATE.store(if ok { 2 } else { 1 }, Ordering::Relaxed);
    ok
}

/// Z3-verified AArch64 NEON + SME2 implementation of [`VerifyBackend`].
pub struct FastAarch64Backend;

impl VerifyBackend for FastAarch64Backend {
    #[inline(always)]
    fn compress_block(cv: &[u32; 8], block: &[u8; 64], block_len: u32, counter: u64, flags: u32) -> [u32; 8] {
        let mut out = [0u32; 8];
        unsafe { blincs_vk_compress_block(cv.as_ptr(), block.as_ptr(), block_len, counter, flags, out.as_mut_ptr()) };
        out
    }

    #[inline(always)]
    fn thash16_in16(key: &[u8; 32], input: &[u8; 16], counter: u64) -> [u8; 16] {
        let mut out = [0u8; 16];
        unsafe { blincs_vk_thash16_in16(key.as_ptr(), input.as_ptr(), counter, out.as_mut_ptr()) };
        out
    }

    #[inline(always)]
    fn thash16_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 16] {
        let mut out = [0u8; 16];
        unsafe { blincs_vk_thash16_in32(key.as_ptr(), input.as_ptr(), counter, out.as_mut_ptr()) };
        out
    }

    #[inline(always)]
    fn thash16_in48(key: &[u8; 32], input: &[u8; 48], counter: u64) -> [u8; 16] {
        let mut out = [0u8; 16];
        unsafe { blincs_vk_thash16_in48(key.as_ptr(), input.as_ptr(), counter, out.as_mut_ptr()) };
        out
    }

    #[inline(always)]
    fn thash16_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 16] {
        let mut out = [0u8; 16];
        unsafe { blincs_vk_thash16_in64(key.as_ptr(), input.as_ptr(), counter, out.as_mut_ptr()) };
        out
    }

    #[inline(always)]
    fn thash32_in60(key: &[u8; 32], input: &[u8; 60], counter: u64) -> [u8; 32] {
        let mut out = [0u8; 32];
        unsafe { blincs_vk_thash32_in60(key.as_ptr(), input.as_ptr(), counter, out.as_mut_ptr()) };
        out
    }

    #[inline(always)]
    fn thash32_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 32] {
        let mut out = [0u8; 32];
        unsafe { blincs_vk_thash32_in64(key.as_ptr(), input.as_ptr(), counter, out.as_mut_ptr()) };
        out
    }

    #[inline(always)]
    fn vk_commit_24(p: &[u8; 32], root: &[u8; 16], shape4: [u8; 4]) -> [u8; 24] {
        let mut out = [0u8; 24];
        unsafe { blincs_vk_commit_24(p.as_ptr(), root.as_ptr(), shape4.as_ptr(), out.as_mut_ptr()) };
        out
    }

    #[inline(always)]
    fn ct_eq_24(a: &[u8; 24], b: &[u8; 24]) -> bool {
        unsafe { blincs_vk_ct_eq24(a.as_ptr(), b.as_ptr()) != 0 }
    }

    #[inline(always)]
    fn thash16_in16_x11(key: &[u8; 32], inputs: &[[u8; 16]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        let kw = key_bytes_to_words(key);
        let mut out = [[0u8; 16]; 11];
        unsafe {
            blincs_vk_p11_tweak16(kw.as_ptr(), inputs.as_ptr().cast::<u8>(), ctrs.as_ptr(), out.as_mut_ptr().cast::<u8>());
        }
        out
    }

    #[inline(always)]
    fn thash16_in32_x11(key: &[u8; 32], inputs: &[[u8; 32]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        let kw = key_bytes_to_words(key);
        let mut out = [[0u8; 16]; 11];
        unsafe {
            blincs_vk_p11_tweak32(kw.as_ptr(), inputs.as_ptr().cast::<u8>(), ctrs.as_ptr(), out.as_mut_ptr().cast::<u8>());
        }
        out
    }

    #[inline(always)]
    fn thash16_in16_x22(key: &[u8; 32], inputs: &[[u8; 16]; 22], ctrs: &[u64; 22]) -> [[u8; 16]; 22] {
        let kw = key_bytes_to_words(key);
        let mut out = [[0u8; 16]; 22];
        unsafe {
            blincs_vk_p22_tweak16(kw.as_ptr(), inputs.as_ptr().cast::<u8>(), ctrs.as_ptr(), out.as_mut_ptr().cast::<u8>());
        }
        out
    }

    #[inline(always)]
    fn thash16_quad64_x11(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        let kw = key_bytes_to_words(key);
        let mut out = [[0u8; 16]; 11];
        unsafe {
            blincs_vk_p11_tweak64(kw.as_ptr(), ends.as_ptr().cast::<u8>(), ctrs.as_ptr(), out.as_mut_ptr().cast::<u8>());
        }
        out
    }

    #[inline(always)]
    fn thash16_quad64_x5(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 5]) -> [[u8; 16]; 5] {
        let mut out = [[0u8; 16]; 5];
        unsafe {
            // Quads 11..16 start at node index 44 (= 44 * 16 = 704 bytes into `ends`).
            blincs_vk_thash16_in64_x5(key.as_ptr(), ends[44..].as_ptr().cast::<u8>(), ctrs.as_ptr(), out.as_mut_ptr().cast::<u8>());
        }
        out
    }

    #[inline(always)]
    fn thash16_quad16_x4(key: &[u8; 32], mid16: &[[u8; 16]; 16], ctrs: &[u64; 4]) -> [[u8; 16]; 4] {
        let mut out = [[0u8; 16]; 4];
        unsafe {
            blincs_vk_thash16_in64_x4(key.as_ptr(), mid16.as_ptr().cast::<u8>(), ctrs.as_ptr(), out.as_mut_ptr().cast::<u8>());
        }
        out
    }

    fn hash_chunks_with_first(
        key_words: &[u32; 8],
        first_chunk: Option<&[u8; 1024]>,
        rest_chunks: &[u8],
        start_chunk: u64,
        flags: u32,
        out_cvs: &mut [[u8; 32]],
    ) {
        #[repr(C, align(64))]
        struct Aligned128([[u8; 32]; 128]);

        let n = out_cvs.len();
        let has_first = first_chunk.is_some();
        let rest_needed = if has_first { n.saturating_sub(1) } else { n };
        assert!(rest_chunks.len() >= rest_needed * 1024);

        let chunk_ptr = |idx: usize| -> *const u8 {
            if let Some(c0) = first_chunk {
                if idx == 0 { c0.as_ptr() } else { rest_chunks[(idx - 1) * 1024..].as_ptr() }
            } else {
                rest_chunks[idx * 1024..].as_ptr()
            }
        };

        let mut done = 0usize;
        if n >= 16 && has_sme2_512() {
            let packed_flags = flags | (CHUNK_START << 8) | (CHUNK_END << 16);
            let mut ptrs = [core::ptr::null::<u8>(); 128];
            let mut aligned = core::mem::MaybeUninit::<Aligned128>::uninit();
            while n - done >= 16 {
                let groups = ((n - done) / 16).min(8);
                let count = groups * 16;
                let mut i = 0usize;
                while i < count {
                    ptrs[i] = chunk_ptr(done + i);
                    i += 1;
                }
                let aligned_direct = (out_cvs[done..].as_ptr() as usize) & 31 == 0;
                let out_ptr = if aligned_direct { out_cvs[done..].as_mut_ptr().cast::<u8>() } else { aligned.as_mut_ptr().cast::<u8>() };
                let lanes = unsafe {
                    blincs_vk_sme2_hash16_chunks_512(ptrs.as_ptr(), key_words.as_ptr(), start_chunk + (done as u64), packed_flags, out_ptr, groups as u64)
                };
                if lanes != 16 {
                    break;
                }
                if !aligned_direct {
                    unsafe {
                        core::ptr::copy_nonoverlapping(out_ptr.cast::<[u8; 32]>(), out_cvs[done..].as_mut_ptr(), count);
                    }
                }
                done += count;
            }
        }

        // 8-way zero-branch NEON tail / non-SME2 fallback.
        while n - done >= 8 {
            let mut cvs = [[0u32; 8]; 8];
            let mut ctrs = [0u64; 8];
            let mut lane = 0usize;
            while lane < 8 {
                cvs[lane] = *key_words;
                ctrs[lane] = start_chunk + ((done + lane) as u64);
                lane += 1;
            }
            let mut blks = [[0u8; 64]; 8];
            let mut b = 0usize;
            while b < 16 {
                let mut l = 0usize;
                while l < 8 {
                    let src = unsafe { core::slice::from_raw_parts(chunk_ptr(done + l).add(b * 64), 64) };
                    blks[l].copy_from_slice(src);
                    l += 1;
                }
                let bf = flags | (if b == 0 { CHUNK_START } else { 0 }) | (if b == 15 { CHUNK_END } else { 0 });
                let mut next = [[0u32; 8]; 8];
                unsafe {
                    blincs_vk_compress_x8_cv(cvs.as_ptr().cast::<u32>(), blks.as_ptr().cast::<u8>(), ctrs.as_ptr(), 64, bf, next.as_mut_ptr().cast::<u32>());
                }
                cvs = next;
                b += 1;
            }
            let mut l = 0usize;
            while l < 8 {
                out_cvs[done + l] = words_to_bytes32(&cvs[l]);
                l += 1;
            }
            done += 8;
        }

        // Scalar zero-branch tail (< 8 chunks).
        while done < n {
            let mut cv = *key_words;
            let ctr = start_chunk + (done as u64);
            let base_p = chunk_ptr(done);
            let mut b = 0usize;
            while b < 16 {
                let mut blk = [0u8; 64];
                let src = unsafe { core::slice::from_raw_parts(base_p.add(b * 64), 64) };
                blk.copy_from_slice(src);
                let bf = flags | (if b == 0 { CHUNK_START } else { 0 }) | (if b == 15 { CHUNK_END } else { 0 });
                cv = Self::compress_block(&cv, &blk, 64, ctr, bf);
                b += 1;
            }
            out_cvs[done] = words_to_bytes32(&cv);
            done += 1;
        }
    }

    fn hash_adjacent_parents(key_words: &[u32; 8], children: &[[u8; 32]], flags: u32, out_cvs: &mut [[u8; 32]]) {
        #[repr(C, align(64))]
        struct Aligned64([[u8; 32]; 64]);

        let n = out_cvs.len();
        assert!(children.len() >= 2 * n);
        let pf = flags | PARENT;
        let mut done = 0usize;

        if n >= 16 && has_sme2_512() {
            let mut aligned = core::mem::MaybeUninit::<Aligned64>::uninit();
            while n - done >= 16 {
                let groups = ((n - done) / 16).min(4);
                let count = groups * 16;
                let aligned_direct = (out_cvs[done..].as_ptr() as usize) & 31 == 0;
                let out_ptr = if aligned_direct { out_cvs[done..].as_mut_ptr().cast::<u8>() } else { aligned.as_mut_ptr().cast::<u8>() };
                let lanes =
                    unsafe { blincs_vk_sme2_hash16_parents_512(children[2 * done..].as_ptr().cast::<u8>(), key_words.as_ptr(), 0, pf, out_ptr, groups as u64) };
                if lanes != 16 {
                    break;
                }
                if !aligned_direct {
                    unsafe {
                        core::ptr::copy_nonoverlapping(out_ptr.cast::<[u8; 32]>(), out_cvs[done..].as_mut_ptr(), count);
                    }
                }
                done += count;
            }
        }

        // Scalar zero-branch parent tail (< 16 parents; avoids waking NEON between SME2 slabs).
        while done < n {
            let mut pair = [0u8; 64];
            pair[..32].copy_from_slice(&children[2 * done]);
            pair[32..].copy_from_slice(&children[2 * done + 1]);
            let cv = Self::compress_block(key_words, &pair, 64, 0, pf);
            out_cvs[done] = words_to_bytes32(&cv);
            done += 1;
        }
    }
}
