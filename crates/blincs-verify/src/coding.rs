//! Division-free constant-time WOTS-MT CNS unranking (`w=5, L=64, S=89`), byte-aligned Option 3
//! selector parsing, and canonical 39-character lowercase RFC 4648 Base32 codec for 24-byte `VerifyingKey`.

use crate::shape::{FORS_K, N, Shape, VERIFYING_KEY_BASE32_LEN, VERIFYING_KEY_LEN, WOTS_LEN};

/// Parse 32-byte digest `X` into 11 byte-aligned 12-bit FORS indices `x[0..11]` and the
/// hypertree slot `J in 0..2^H` (`e_hi` must already be validated `< shape.e_hi_limit()`).
#[inline]
pub fn parse_selector(x: &[u8; 32], sh: Shape, e_hi: u32) -> ([u16; FORS_K], u64) {
    debug_assert!(e_hi < sh.e_hi_limit());
    let mut fors = [0u16; FORS_K];
    let mut i = 0usize;
    while i < FORS_K {
        let raw = u16::from_le_bytes([x[2 * i], x[2 * i + 1]]);
        fors[i] = raw & 0x0FFF;
        i += 1;
    }
    let lo_bits = sh.lo_bits();
    let raw_j = u64::from_le_bytes([x[24], x[25], x[26], x[27], x[28], x[29], x[30], x[31]]);
    let j_lo = raw_j & ((1u64 << lo_bits) - 1);
    let j = (u64::from(e_hi) << lo_bits) | j_lo;
    (fors, j)
}

#[inline(always)]
const fn comb_u64(n: u32, k: u32) -> u64 {
    if k > n {
        return 0;
    }
    let m = if k > n - k { n - k } else { k };
    let mut res = 1u64;
    let mut i = 1u32;
    while i <= m {
        res = (res * ((n - m + i) as u64)) / (i as u64);
        i += 1;
    }
    res
}

const INIT_C0: u64 = comb_u64(63, 23);
const INIT_C1: u64 = comb_u64(40, 14);
const INIT_C2: u32 = comb_u64(26, 12) as u32;
const INIT_C3: u32 = comb_u64(14, 9) as u32;

const fn ctz_u32_nonzero(mut x: u32) -> u32 {
    let mut n = 0u32;
    if (x & 0xFFFF) == 0 {
        n += 16;
        x >>= 16;
    }
    if (x & 0x00FF) == 0 {
        n += 8;
        x >>= 8;
    }
    if (x & 0x000F) == 0 {
        n += 4;
        x >>= 4;
    }
    if (x & 0x0003) == 0 {
        n += 2;
        x >>= 2;
    }
    if (x & 0x0001) == 0 {
        n += 1;
    }
    n
}

const fn build_tz_table() -> [u32; 64] {
    let mut t = [0u32; 64];
    let mut x = 1usize;
    while x < 64 {
        t[x] = ctz_u32_nonzero(x as u32);
        x += 1;
    }
    t
}

const fn build_inv64_table() -> [u64; 64] {
    let mut t = [0u64; 64];
    let mut x = 1usize;
    while x < 64 {
        let tz = ctz_u32_nonzero(x as u32);
        let d = ((x as u32) >> tz) as u64;
        let mut inv = 3u64.wrapping_mul(d) ^ 2;
        inv = inv.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(inv)));
        inv = inv.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(inv)));
        inv = inv.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(inv)));
        inv = inv.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(inv)));
        t[x] = inv;
        x += 1;
    }
    t
}

const fn build_inv32_table() -> [u32; 27] {
    let mut t = [0u32; 27];
    let mut x = 1usize;
    while x < 27 {
        let tz = ctz_u32_nonzero(x as u32);
        let d = (x as u32) >> tz;
        let mut inv = 3u32.wrapping_mul(d) ^ 2;
        inv = inv.wrapping_mul(2u32.wrapping_sub(d.wrapping_mul(inv)));
        inv = inv.wrapping_mul(2u32.wrapping_sub(d.wrapping_mul(inv)));
        inv = inv.wrapping_mul(2u32.wrapping_sub(d.wrapping_mul(inv)));
        t[x] = inv;
        x += 1;
    }
    t
}

const TZ_TABLE: [u32; 64] = build_tz_table();
const INV64_TABLE: [u64; 64] = build_inv64_table();
const INV32_TABLE: [u32; 27] = build_inv32_table();

#[inline(always)]
fn cns_step_u64(x: u32, tz: u32, inv: u64, c: u64, m: u32, r: u64, pm: u64) -> (u64, u32, u64, u64) {
    let pick = (m > 0) && (r >= c);
    let fac = if pick { m } else { x.wrapping_sub(m) };
    let next_pm = pm | ((if pick { 1u64 } else { 0u64 }) << x);
    let next_r = if pick { r - c } else { r };
    let next_m = if pick { m - 1 } else { m };
    let next_c = if next_m > 0 { (c.wrapping_mul(fac as u64) >> tz).wrapping_mul(inv) } else { 0 };
    (next_c, next_m, next_r, next_pm)
}

#[inline(always)]
fn cns_step_u32(x: u32, tz: u32, inv: u32, c: u32, m: u32, r: u32, pm: u64) -> (u32, u32, u32, u64) {
    let pick = (m > 0) && (r >= c);
    let fac = if pick { m } else { x.wrapping_sub(m) };
    let next_pm = pm | ((if pick { 1u64 } else { 0u64 }) << x);
    let next_r = if pick { r - c } else { r };
    let next_m = if pick { m - 1 } else { m };
    let next_c = if next_m > 0 { (c.wrapping_mul(fac) >> tz).wrapping_mul(inv) } else { 0 };
    (next_c, next_m, next_r, next_pm)
}

/// Division-free constant-time CNS unranking into the four nested subset masks `(pm0, pm1, pm2, pm3)`
/// of multiplicities `(23, 14, 12, 9)` (leaving `6` chains for digit `4`).
#[inline(always)]
pub(crate) fn wots_mt_unrank_masks(digest: &[u8; N]) -> (u64, u64, u64, u64) {
    let lo = u64::from_le_bytes([digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7]]);
    let hi = u64::from_le_bytes([digest[8], digest[9], digest[10], digest[11], digest[12], digest[13], digest[14], digest[15]]);

    let mut r0 = lo & ((1u64 << 57) - 1);
    let mut r1 = ((lo >> 57) | (hi << 7)) & ((1u64 << 35) - 1);
    let mut r2 = ((hi >> 28) & ((1u64 << 24) - 1)) as u32;
    let mut r3 = ((hi >> 52) & ((1u64 << 12) - 1)) as u32;

    let (mut c0, mut m0, mut pm0) = (INIT_C0, 23u32, 0u64);
    let (mut c1, mut m1, mut pm1) = (INIT_C1, 14u32, 0u64);
    let (mut c2, mut m2, mut pm2) = (INIT_C2, 12u32, 0u64);
    let (mut c3, mut m3, mut pm3) = (INIT_C3, 9u32, 0u64);

    let mut x = 63usize;
    while x >= 41 {
        let tz = TZ_TABLE[x];
        let inv = INV64_TABLE[x];
        let s0 = cns_step_u64(x as u32, tz, inv, c0, m0, r0, pm0);
        c0 = s0.0;
        m0 = s0.1;
        r0 = s0.2;
        pm0 = s0.3;
        x -= 1;
    }
    while x >= 27 {
        let tz = TZ_TABLE[x];
        let inv = INV64_TABLE[x];
        let s0 = cns_step_u64(x as u32, tz, inv, c0, m0, r0, pm0);
        c0 = s0.0;
        m0 = s0.1;
        r0 = s0.2;
        pm0 = s0.3;
        let s1 = cns_step_u64(x as u32, tz, inv, c1, m1, r1, pm1);
        c1 = s1.0;
        m1 = s1.1;
        r1 = s1.2;
        pm1 = s1.3;
        x -= 1;
    }
    let mut c0s = c0 as u32;
    let mut r0s = r0 as u32;
    let mut c1s = c1 as u32;
    let mut r1s = r1 as u32;
    while x >= 15 {
        let tz = TZ_TABLE[x];
        let inv = INV32_TABLE[x];
        let s0 = cns_step_u32(x as u32, tz, inv, c0s, m0, r0s, pm0);
        c0s = s0.0;
        m0 = s0.1;
        r0s = s0.2;
        pm0 = s0.3;
        let s1 = cns_step_u32(x as u32, tz, inv, c1s, m1, r1s, pm1);
        c1s = s1.0;
        m1 = s1.1;
        r1s = s1.2;
        pm1 = s1.3;
        let s2 = cns_step_u32(x as u32, tz, inv, c2, m2, r2, pm2);
        c2 = s2.0;
        m2 = s2.1;
        r2 = s2.2;
        pm2 = s2.3;
        x -= 1;
    }
    while x >= 1 {
        let tz = TZ_TABLE[x];
        let inv = INV32_TABLE[x];
        let s0 = cns_step_u32(x as u32, tz, inv, c0s, m0, r0s, pm0);
        c0s = s0.0;
        m0 = s0.1;
        r0s = s0.2;
        pm0 = s0.3;
        let s1 = cns_step_u32(x as u32, tz, inv, c1s, m1, r1s, pm1);
        c1s = s1.0;
        m1 = s1.1;
        r1s = s1.2;
        pm1 = s1.3;
        let s2 = cns_step_u32(x as u32, tz, inv, c2, m2, r2, pm2);
        c2 = s2.0;
        m2 = s2.1;
        r2 = s2.2;
        pm2 = s2.3;
        let s3 = cns_step_u32(x as u32, tz, inv, c3, m3, r3, pm3);
        c3 = s3.0;
        m3 = s3.1;
        r3 = s3.2;
        pm3 = s3.3;
        x -= 1;
    }
    if m0 > 0 {
        pm0 |= 1;
    }
    if m1 > 0 {
        pm1 |= 1;
    }
    if m2 > 0 {
        pm2 |= 1;
    }
    if m3 > 0 {
        pm3 |= 1;
    }
    (pm0, pm1, pm2, pm3)
}

/// Decode a 16-byte digest into the exact constant-sum WOTS-MT digit vector `v[0..64]`
/// with multiplicities `(23, 14, 12, 9, 6)` and exact sum `89`.
#[inline]
pub fn wots_mt_unrank(digest: &[u8; N]) -> [u8; WOTS_LEN] {
    let (pm0, pm1, pm2, pm3) = wots_mt_unrank_masks(digest);
    let mut digits = [4u8; WOTS_LEN];
    let mut avail = [0u8; WOTS_LEN];
    let mut n1 = 0usize;
    let mut i = 0usize;
    while i < 64 {
        let is0 = ((pm0 >> i) & 1) != 0;
        if is0 {
            digits[i] = 0;
        } else {
            avail[n1] = i as u8;
            n1 += 1;
        }
        i += 1;
    }
    let mut n2 = 0usize;
    let mut j = 0usize;
    while j < 41 {
        let ch = avail[j];
        if ((pm1 >> j) & 1) != 0 {
            digits[ch as usize] = 1;
        } else {
            avail[n2] = ch;
            n2 += 1;
        }
        j += 1;
    }
    let mut n3 = 0usize;
    let mut k = 0usize;
    while k < 27 {
        let ch = avail[k];
        if ((pm2 >> k) & 1) != 0 {
            digits[ch as usize] = 2;
        } else {
            avail[n3] = ch;
            n3 += 1;
        }
        k += 1;
    }
    let mut m = 0usize;
    while m < 15 {
        let ch = avail[m];
        if ((pm3 >> m) & 1) != 0 {
            digits[ch as usize] = 3;
        }
        m += 1;
    }
    digits
}

/// Decode a 16-byte digest directly into the four non-zero WOTS-MT bucket chain-index lists
/// for lockstep SIMD verification (`v == 4`: 6 chains, `v == 3`: 9, `v == 2`: 12, `v == 1`: 14).
#[inline]
pub fn wots_mt_buckets(digest: &[u8; N]) -> ([u8; 6], [u8; 9], [u8; 12], [u8; 14]) {
    let (pm0, pm1, pm2, pm3) = wots_mt_unrank_masks(digest);
    let mut a1 = [0u8; 42];
    let mut a2 = [0u8; 28];
    let mut a3 = [0u8; 16];
    let mut b1 = [0u8; 15];
    let mut b2 = [0u8; 13];
    let mut b3 = [0u8; 10];
    let mut b4 = [0u8; 7];

    let mut n1 = 0usize;
    let mut i = 0usize;
    while i < 64 {
        let keep = if ((pm0 >> i) & 1) == 0 { 1usize } else { 0usize };
        a1[n1] = i as u8;
        n1 += keep;
        i += 1;
    }
    let mut p1 = 0usize;
    let mut n2 = 0usize;
    let mut j = 0usize;
    while j < 41 {
        let ch = a1[j];
        let bit = if ((pm1 >> j) & 1) != 0 { 1usize } else { 0usize };
        b1[p1] = ch;
        p1 += bit;
        a2[n2] = ch;
        n2 += 1 - bit;
        j += 1;
    }
    let mut p2 = 0usize;
    let mut n3 = 0usize;
    let mut k = 0usize;
    while k < 27 {
        let ch = a2[k];
        let bit = if ((pm2 >> k) & 1) != 0 { 1usize } else { 0usize };
        b2[p2] = ch;
        p2 += bit;
        a3[n3] = ch;
        n3 += 1 - bit;
        k += 1;
    }
    let mut p3 = 0usize;
    let mut p4 = 0usize;
    let mut m = 0usize;
    while m < 15 {
        let ch = a3[m];
        let bit = if ((pm3 >> m) & 1) != 0 { 1usize } else { 0usize };
        b3[p3] = ch;
        p3 += bit;
        b4[p4] = ch;
        p4 += 1 - bit;
        m += 1;
    }
    let out4 = [b4[0], b4[1], b4[2], b4[3], b4[4], b4[5]];
    let out3 = [b3[0], b3[1], b3[2], b3[3], b3[4], b3[5], b3[6], b3[7], b3[8]];
    let out2 = [b2[0], b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7], b2[8], b2[9], b2[10], b2[11]];
    let out1 = [b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7], b1[8], b1[9], b1[10], b1[11], b1[12], b1[13]];
    (out4, out3, out2, out1)
}

#[inline(always)]
const fn b32_encode_digit(d: u32) -> u8 {
    if d < 26 { b'a' + (d as u8) } else { b'2' + ((d - 26) as u8) }
}

/// Encode a 24-byte `VerifyingKey` into its canonical 39-character lowercase unpadded RFC 4648 Base32 string.
pub fn encode_base32_24(bytes: &[u8; VERIFYING_KEY_LEN]) -> [u8; VERIFYING_KEY_BASE32_LEN] {
    let mut out = [0u8; VERIFYING_KEY_BASE32_LEN];
    let mut bit_buf: u32 = 0;
    let mut bit_len: u32 = 0;
    let mut oi = 0usize;
    let mut i = 0usize;
    while i < VERIFYING_KEY_LEN {
        bit_buf = (bit_buf << 8) | u32::from(bytes[i]);
        bit_len += 8;
        if bit_len >= 5 {
            bit_len -= 5;
            out[oi] = b32_encode_digit((bit_buf >> bit_len) & 0x1f);
            oi += 1;
        }
        if bit_len >= 5 {
            bit_len -= 5;
            out[oi] = b32_encode_digit((bit_buf >> bit_len) & 0x1f);
            oi += 1;
        }
        i += 1;
    }
    out[oi] = b32_encode_digit((bit_buf << 3) & 0x1f);
    out
}

#[inline(always)]
const fn b32_decode_digit(ch: u8) -> Option<u32> {
    if ch >= b'a' && ch <= b'z' {
        Some((ch - b'a') as u32)
    } else if ch >= b'2' && ch <= b'7' {
        Some(((ch - b'2') as u32) + 26)
    } else {
        None
    }
}

/// Decode a strict 39-byte lowercase unpadded RFC 4648 Base32 byte slice into a 24-byte `VerifyingKey`,
/// rejecting uppercase characters, invalid symbols, wrong lengths, or non-zero trailing padding bits.
pub fn decode_base32_24_bytes(raw: &[u8]) -> Option<[u8; VERIFYING_KEY_LEN]> {
    if raw.len() != VERIFYING_KEY_BASE32_LEN {
        return None;
    }
    let mut out = [0u8; VERIFYING_KEY_LEN];
    let mut bit_buf: u32 = 0;
    let mut bit_len: u32 = 0;
    let mut oi = 0usize;
    let mut i = 0usize;
    let mut valid = true;
    while i < VERIFYING_KEY_BASE32_LEN && valid {
        match b32_decode_digit(raw[i]) {
            Some(val) => {
                bit_buf = (bit_buf << 5) | val;
                bit_len += 5;
                if bit_len >= 8 {
                    bit_len -= 8;
                    out[oi] = (bit_buf >> bit_len) as u8;
                    oi += 1;
                }
            }
            None => {
                valid = false;
            }
        }
        i += 1;
    }
    if !valid || (bit_buf & 0x7) != 0 {
        return None;
    }
    Some(out)
}

/// Decode a strict 39-character lowercase unpadded RFC 4648 Base32 string into a 24-byte `VerifyingKey`,
/// rejecting uppercase characters, invalid symbols, wrong lengths, or non-zero trailing padding bits.
#[inline]
pub fn decode_base32_24(s: &str) -> Option<[u8; VERIFYING_KEY_LEN]> {
    decode_base32_24_bytes(s.as_bytes())
}
