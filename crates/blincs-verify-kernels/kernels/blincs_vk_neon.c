// Zero-branch ARM64 NEON + scalar BLAKE3 verifier leaf kernels for `blincs-verify-kernels`.
// Every function in this translation unit is straight-line (0 branches, 0 loops) when
// compiled with -O3, and is verified directly from the linked executable by Z3 5.5.0.

#include <stdint.h>
#include <arm_neon.h>

static const uint32_t IV0 = 0x6A09E667u;
static const uint32_t IV1 = 0xBB67AE85u;
static const uint32_t IV2 = 0x3C6EF372u;
static const uint32_t IV3 = 0xA54FF53Au;
static const uint32_t IV4 = 0x510E527Fu;
static const uint32_t IV5 = 0x9B05688Cu;
static const uint32_t IV6 = 0x1F83D9ABu;
static const uint32_t IV7 = 0x5BE0CD19u;

static inline __attribute__((always_inline)) uint32_t load_le32(const uint8_t *p) {
    return ((uint32_t)p[0])
         | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16)
         | ((uint32_t)p[3] << 24);
}

static inline __attribute__((always_inline)) void store_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v);
    p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16);
    p[3] = (uint8_t)(v >> 24);
}

static inline __attribute__((always_inline)) uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

#define G_S(s, a, b, c, d, mx, my) do { \
    s[a] = s[a] + s[b] + (mx);          \
    s[d] = rotr32(s[d] ^ s[a], 16u);    \
    s[c] = s[c] + s[d];                 \
    s[b] = rotr32(s[b] ^ s[c], 12u);    \
    s[a] = s[a] + s[b] + (my);          \
    s[d] = rotr32(s[d] ^ s[a], 8u);     \
    s[c] = s[c] + s[d];                 \
    s[b] = rotr32(s[b] ^ s[c], 7u);     \
} while (0)

#define ROUND_S(s, m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15) do { \
    G_S(s, 0, 4,  8, 12, m0,  m1);  \
    G_S(s, 1, 5,  9, 13, m2,  m3);  \
    G_S(s, 2, 6, 10, 14, m4,  m5);  \
    G_S(s, 3, 7, 11, 15, m6,  m7);  \
    G_S(s, 0, 5, 10, 15, m8,  m9);  \
    G_S(s, 1, 6, 11, 12, m10, m11); \
    G_S(s, 2, 7,  8, 13, m12, m13); \
    G_S(s, 3, 4,  9, 14, m14, m15); \
} while (0)

static inline __attribute__((always_inline)) void compress_s(
    const uint32_t cv[8], const uint32_t m[16],
    uint32_t blen, uint64_t ctr, uint32_t flags, uint32_t out[8]
) {
    uint32_t s[16] = {
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV0, IV1, IV2, IV3,
        (uint32_t)ctr, (uint32_t)(ctr >> 32), blen, flags
    };
    ROUND_S(s, m[0],m[1],m[2],m[3],m[4],m[5],m[6],m[7],m[8],m[9],m[10],m[11],m[12],m[13],m[14],m[15]);
    ROUND_S(s, m[2],m[6],m[3],m[10],m[7],m[0],m[4],m[13],m[1],m[11],m[12],m[5],m[9],m[14],m[15],m[8]);
    ROUND_S(s, m[3],m[4],m[10],m[12],m[13],m[2],m[7],m[14],m[6],m[5],m[9],m[0],m[11],m[15],m[8],m[1]);
    ROUND_S(s, m[10],m[7],m[12],m[9],m[14],m[3],m[13],m[15],m[4],m[0],m[11],m[2],m[5],m[8],m[1],m[6]);
    ROUND_S(s, m[12],m[13],m[9],m[11],m[15],m[10],m[14],m[8],m[7],m[2],m[5],m[3],m[0],m[1],m[6],m[4]);
    ROUND_S(s, m[9],m[14],m[11],m[5],m[8],m[12],m[15],m[1],m[13],m[3],m[0],m[10],m[2],m[6],m[4],m[7]);
    ROUND_S(s, m[11],m[15],m[5],m[0],m[1],m[9],m[8],m[6],m[14],m[10],m[2],m[12],m[3],m[4],m[7],m[13]);
    out[0] = s[0] ^ s[8];  out[1] = s[1] ^ s[9];
    out[2] = s[2] ^ s[10]; out[3] = s[3] ^ s[11];
    out[4] = s[4] ^ s[12]; out[5] = s[5] ^ s[13];
    out[6] = s[6] ^ s[14]; out[7] = s[7] ^ s[15];
}

void blincs_vk_thash16_in16(const uint8_t key[32], const uint8_t in[16], uint64_t t, uint8_t out[16]) {
    uint32_t cv[8] = {
        load_le32(key), load_le32(key+4), load_le32(key+8), load_le32(key+12),
        load_le32(key+16), load_le32(key+20), load_le32(key+24), load_le32(key+28)
    };
    uint32_t m[16] = {
        load_le32(in), load_le32(in+4), load_le32(in+8), load_le32(in+12),
        0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u
    };
    uint32_t r[8];
    compress_s(cv, m, 16u, t, 27u, r);
    store_le32(out, r[0]); store_le32(out+4, r[1]);
    store_le32(out+8, r[2]); store_le32(out+12, r[3]);
}

void blincs_vk_thash16_in32(const uint8_t key[32], const uint8_t in[32], uint64_t t, uint8_t out[16]) {
    uint32_t cv[8] = {
        load_le32(key), load_le32(key+4), load_le32(key+8), load_le32(key+12),
        load_le32(key+16), load_le32(key+20), load_le32(key+24), load_le32(key+28)
    };
    uint32_t m[16] = {
        load_le32(in), load_le32(in+4), load_le32(in+8), load_le32(in+12),
        load_le32(in+16), load_le32(in+20), load_le32(in+24), load_le32(in+28),
        0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u
    };
    uint32_t r[8];
    compress_s(cv, m, 32u, t, 27u, r);
    store_le32(out, r[0]); store_le32(out+4, r[1]);
    store_le32(out+8, r[2]); store_le32(out+12, r[3]);
}

void blincs_vk_thash16_in48(const uint8_t key[32], const uint8_t in[48], uint64_t t, uint8_t out[16]) {
    uint32_t cv[8] = {
        load_le32(key), load_le32(key+4), load_le32(key+8), load_le32(key+12),
        load_le32(key+16), load_le32(key+20), load_le32(key+24), load_le32(key+28)
    };
    uint32_t m[16] = {
        load_le32(in), load_le32(in+4), load_le32(in+8), load_le32(in+12),
        load_le32(in+16), load_le32(in+20), load_le32(in+24), load_le32(in+28),
        load_le32(in+32), load_le32(in+36), load_le32(in+40), load_le32(in+44),
        0u, 0u, 0u, 0u
    };
    uint32_t r[8];
    compress_s(cv, m, 48u, t, 27u, r);
    store_le32(out, r[0]); store_le32(out+4, r[1]);
    store_le32(out+8, r[2]); store_le32(out+12, r[3]);
}

static inline __attribute__((always_inline)) void thash16_in64_core(
    const uint8_t key[32], const uint8_t in[64], uint64_t t, uint8_t out[16]
) {
    uint32_t cv[8] = {
        load_le32(key), load_le32(key+4), load_le32(key+8), load_le32(key+12),
        load_le32(key+16), load_le32(key+20), load_le32(key+24), load_le32(key+28)
    };
    uint32_t m[16] = {
        load_le32(in), load_le32(in+4), load_le32(in+8), load_le32(in+12),
        load_le32(in+16), load_le32(in+20), load_le32(in+24), load_le32(in+28),
        load_le32(in+32), load_le32(in+36), load_le32(in+40), load_le32(in+44),
        load_le32(in+48), load_le32(in+52), load_le32(in+56), load_le32(in+60)
    };
    uint32_t r[8];
    compress_s(cv, m, 64u, t, 27u, r);
    store_le32(out, r[0]); store_le32(out+4, r[1]);
    store_le32(out+8, r[2]); store_le32(out+12, r[3]);
}

void blincs_vk_thash16_in64(const uint8_t key[32], const uint8_t in[64], uint64_t t, uint8_t out[16]) {
    thash16_in64_core(key, in, t, out);
}

void blincs_vk_thash32_in60(const uint8_t key[32], const uint8_t in[60], uint64_t t, uint8_t out[32]) {
    uint32_t cv[8] = {
        load_le32(key), load_le32(key+4), load_le32(key+8), load_le32(key+12),
        load_le32(key+16), load_le32(key+20), load_le32(key+24), load_le32(key+28)
    };
    uint32_t m[16] = {
        load_le32(in), load_le32(in+4), load_le32(in+8), load_le32(in+12),
        load_le32(in+16), load_le32(in+20), load_le32(in+24), load_le32(in+28),
        load_le32(in+32), load_le32(in+36), load_le32(in+40), load_le32(in+44),
        load_le32(in+48), load_le32(in+52), load_le32(in+56), 0u
    };
    uint32_t r[8];
    compress_s(cv, m, 60u, t, 27u, r);
    store_le32(out, r[0]); store_le32(out+4, r[1]);
    store_le32(out+8, r[2]); store_le32(out+12, r[3]);
    store_le32(out+16, r[4]); store_le32(out+20, r[5]);
    store_le32(out+24, r[6]); store_le32(out+28, r[7]);
}

void blincs_vk_thash32_in64(const uint8_t key[32], const uint8_t in[64], uint64_t t, uint8_t out[32]) {
    uint32_t cv[8] = {
        load_le32(key), load_le32(key+4), load_le32(key+8), load_le32(key+12),
        load_le32(key+16), load_le32(key+20), load_le32(key+24), load_le32(key+28)
    };
    uint32_t m[16] = {
        load_le32(in), load_le32(in+4), load_le32(in+8), load_le32(in+12),
        load_le32(in+16), load_le32(in+20), load_le32(in+24), load_le32(in+28),
        load_le32(in+32), load_le32(in+36), load_le32(in+40), load_le32(in+44),
        load_le32(in+48), load_le32(in+52), load_le32(in+56), load_le32(in+60)
    };
    uint32_t r[8];
    compress_s(cv, m, 64u, t, 27u, r);
    store_le32(out, r[0]); store_le32(out+4, r[1]);
    store_le32(out+8, r[2]); store_le32(out+12, r[3]);
    store_le32(out+16, r[4]); store_le32(out+20, r[5]);
    store_le32(out+24, r[6]); store_le32(out+28, r[7]);
}

void blincs_vk_compress_block(
    const uint32_t cv[8], const uint8_t blk[64],
    uint32_t blen, uint64_t ctr, uint32_t flags, uint32_t out_cv[8]
) {
    uint32_t m[16] = {
        load_le32(blk), load_le32(blk+4), load_le32(blk+8), load_le32(blk+12),
        load_le32(blk+16), load_le32(blk+20), load_le32(blk+24), load_le32(blk+28),
        load_le32(blk+32), load_le32(blk+36), load_le32(blk+40), load_le32(blk+44),
        load_le32(blk+48), load_le32(blk+52), load_le32(blk+56), load_le32(blk+60)
    };
    compress_s(cv, m, blen, ctr, flags, out_cv);
}

uint32_t blincs_vk_ct_eq24(const uint8_t a[24], const uint8_t b[24]) {
    uint64_t d0 = (((uint64_t)load_le32(a) | ((uint64_t)load_le32(a+4) << 32))
                 ^ ((uint64_t)load_le32(b) | ((uint64_t)load_le32(b+4) << 32)));
    uint64_t d1 = (((uint64_t)load_le32(a+8) | ((uint64_t)load_le32(a+12) << 32))
                 ^ ((uint64_t)load_le32(b+8) | ((uint64_t)load_le32(b+12) << 32)));
    uint64_t d2 = (((uint64_t)load_le32(a+16) | ((uint64_t)load_le32(a+20) << 32))
                 ^ ((uint64_t)load_le32(b+16) | ((uint64_t)load_le32(b+20) << 32)));
    return (uint32_t)((d0 | d1 | d2) == 0ull);
}

void blincs_vk_commit_24(const uint8_t p[32], const uint8_t root[16], const uint8_t shape4[4], uint8_t out[24]) {
    uint32_t cv[8] = { IV0, IV1, IV2, IV3, IV4, IV5, IV6, IV7 };
    // "BLINCS-VK-v1" in little-endian u32 words:
    uint32_t m[16] = {
        0x4E494C42u, 0x562D5343u, 0x31762D4Bu,
        load_le32(p), load_le32(p+4), load_le32(p+8), load_le32(p+12),
        load_le32(p+16), load_le32(p+20), load_le32(p+24), load_le32(p+28),
        load_le32(root), load_le32(root+4), load_le32(root+8), load_le32(root+12),
        load_le32(shape4)
    };
    uint32_t r[8];
    compress_s(cv, m, 64u, 0ull, 11u, r);
    store_le32(out, r[0]); store_le32(out+4, r[1]);
    store_le32(out+8, r[2]); store_le32(out+12, r[3]);
    store_le32(out+16, r[4]); store_le32(out+20, r[5]);
}

// ============================================================================
// Straight-Line 4-way & 8-way ARM64 NEON Kernels
// ============================================================================

static inline __attribute__((always_inline)) uint32x4_t ror16_v(uint32x4_t x) {
    return vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(x)));
}
static inline __attribute__((always_inline)) uint32x4_t ror12_v(uint32x4_t x) {
    return vsliq_n_u32(vshrq_n_u32(x, 12), x, 20);
}
static inline __attribute__((always_inline)) uint32x4_t ror8_v(uint32x4_t x) {
    return vsliq_n_u32(vshrq_n_u32(x, 8), x, 24);
}
static inline __attribute__((always_inline)) uint32x4_t ror7_v(uint32x4_t x) {
    return vsliq_n_u32(vshrq_n_u32(x, 7), x, 25);
}

#define G_V(v, a, b, c, d, mx, my) do { \
    v[a] = vaddq_u32(vaddq_u32(v[a], v[b]), (mx)); \
    v[d] = ror16_v(veorq_u32(v[d], v[a]));         \
    v[c] = vaddq_u32(v[c], v[d]);                  \
    v[b] = ror12_v(veorq_u32(v[b], v[c]));         \
    v[a] = vaddq_u32(vaddq_u32(v[a], v[b]), (my)); \
    v[d] = ror8_v(veorq_u32(v[d], v[a]));          \
    v[c] = vaddq_u32(v[c], v[d]);                  \
    v[b] = ror7_v(veorq_u32(v[b], v[c]));          \
} while (0)

#define ROUND_V(v, m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15) do { \
    G_V(v, 0, 4,  8, 12, m0,  m1);  \
    G_V(v, 1, 5,  9, 13, m2,  m3);  \
    G_V(v, 2, 6, 10, 14, m4,  m5);  \
    G_V(v, 3, 7, 11, 15, m6,  m7);  \
    G_V(v, 0, 5, 10, 15, m8,  m9);  \
    G_V(v, 1, 6, 11, 12, m10, m11); \
    G_V(v, 2, 7,  8, 13, m12, m13); \
    G_V(v, 3, 4,  9, 14, m14, m15); \
} while (0)

static inline __attribute__((always_inline)) void transpose4x4(
    uint32x4_t *r0, uint32x4_t *r1, uint32x4_t *r2, uint32x4_t *r3
) {
    uint32x4_t t0 = vtrn1q_u32(*r0, *r1);
    uint32x4_t t1 = vtrn2q_u32(*r0, *r1);
    uint32x4_t t2 = vtrn1q_u32(*r2, *r3);
    uint32x4_t t3 = vtrn2q_u32(*r2, *r3);
    *r0 = vreinterpretq_u32_u64(vtrn1q_u64(vreinterpretq_u64_u32(t0), vreinterpretq_u64_u32(t2)));
    *r1 = vreinterpretq_u32_u64(vtrn1q_u64(vreinterpretq_u64_u32(t1), vreinterpretq_u64_u32(t3)));
    *r2 = vreinterpretq_u32_u64(vtrn2q_u64(vreinterpretq_u64_u32(t0), vreinterpretq_u64_u32(t2)));
    *r3 = vreinterpretq_u32_u64(vtrn2q_u64(vreinterpretq_u64_u32(t1), vreinterpretq_u64_u32(t3)));
}

static inline __attribute__((always_inline)) void load_msg_4x64(const uint8_t *in, uint32x4_t m[16]) {
    for (int g = 0; g < 4; g++) {
        uint32x4_t a = vld1q_u32((const uint32_t *)(in + 0 * 64 + g * 16));
        uint32x4_t b = vld1q_u32((const uint32_t *)(in + 1 * 64 + g * 16));
        uint32x4_t c = vld1q_u32((const uint32_t *)(in + 2 * 64 + g * 16));
        uint32x4_t d = vld1q_u32((const uint32_t *)(in + 3 * 64 + g * 16));
        transpose4x4(&a, &b, &c, &d);
        m[g * 4 + 0] = a; m[g * 4 + 1] = b; m[g * 4 + 2] = c; m[g * 4 + 3] = d;
    }
}

static inline __attribute__((always_inline)) void compress_v4(uint32x4_t v[16], const uint32x4_t m[16]) {
    ROUND_V(v, m[0],m[1],m[2],m[3],m[4],m[5],m[6],m[7],m[8],m[9],m[10],m[11],m[12],m[13],m[14],m[15]);
    ROUND_V(v, m[2],m[6],m[3],m[10],m[7],m[0],m[4],m[13],m[1],m[11],m[12],m[5],m[9],m[14],m[15],m[8]);
    ROUND_V(v, m[3],m[4],m[10],m[12],m[13],m[2],m[7],m[14],m[6],m[5],m[9],m[0],m[11],m[15],m[8],m[1]);
    ROUND_V(v, m[10],m[7],m[12],m[9],m[14],m[3],m[13],m[15],m[4],m[0],m[11],m[2],m[5],m[8],m[1],m[6]);
    ROUND_V(v, m[12],m[13],m[9],m[11],m[15],m[10],m[14],m[8],m[7],m[2],m[5],m[3],m[0],m[1],m[6],m[4]);
    ROUND_V(v, m[9],m[14],m[11],m[5],m[8],m[12],m[15],m[1],m[13],m[3],m[0],m[10],m[2],m[6],m[4],m[7]);
    ROUND_V(v, m[11],m[15],m[5],m[0],m[1],m[9],m[8],m[6],m[14],m[10],m[2],m[12],m[3],m[4],m[7],m[13]);
}

static inline __attribute__((always_inline)) void thash16_in64_x4_core(
    const uint8_t key[32], const uint8_t in[256], const uint64_t t[4], uint8_t out[64]
) {
    uint32x4_t v[16];
    for (int i = 0; i < 8; i++) v[i] = vdupq_n_u32(load_le32(key + i * 4));
    v[8]  = vdupq_n_u32(IV0); v[9]  = vdupq_n_u32(IV1);
    v[10] = vdupq_n_u32(IV2); v[11] = vdupq_n_u32(IV3);
    uint32_t tlo[4] = { (uint32_t)t[0], (uint32_t)t[1], (uint32_t)t[2], (uint32_t)t[3] };
    uint32_t thi[4] = { (uint32_t)(t[0]>>32), (uint32_t)(t[1]>>32), (uint32_t)(t[2]>>32), (uint32_t)(t[3]>>32) };
    v[12] = vld1q_u32(tlo); v[13] = vld1q_u32(thi);
    v[14] = vdupq_n_u32(64u); v[15] = vdupq_n_u32(27u);
    uint32x4_t m[16];
    load_msg_4x64(in, m);
    compress_v4(v, m);
    uint32x4_t o0 = veorq_u32(v[0], v[8]);
    uint32x4_t o1 = veorq_u32(v[1], v[9]);
    uint32x4_t o2 = veorq_u32(v[2], v[10]);
    uint32x4_t o3 = veorq_u32(v[3], v[11]);
    transpose4x4(&o0, &o1, &o2, &o3);
    vst1q_u32((uint32_t *)(out + 0), o0);
    vst1q_u32((uint32_t *)(out + 16), o1);
    vst1q_u32((uint32_t *)(out + 32), o2);
    vst1q_u32((uint32_t *)(out + 48), o3);
}

void blincs_vk_thash16_in64_x4(const uint8_t key[32], const uint8_t in[256], const uint64_t t[4], uint8_t out[64]) {
    thash16_in64_x4_core(key, in, t, out);
}

void blincs_vk_thash16_in64_x5(const uint8_t key[32], const uint8_t in[320], const uint64_t t[5], uint8_t out[80]) {
    thash16_in64_x4_core(key, in, t, out);
    thash16_in64_core(key, in + 256, t[4], out + 64);
}

static inline __attribute__((always_inline)) void compress_x4_cv_half(
    const uint32_t *cv_in, const uint8_t *blk, const uint64_t *ctr,
    uint32_t blen, uint32_t flags, uint32_t *cv_out
) {
    uint32x4_t a0 = vld1q_u32(cv_in + 0),  a1 = vld1q_u32(cv_in + 8),
               a2 = vld1q_u32(cv_in + 16), a3 = vld1q_u32(cv_in + 24);
    transpose4x4(&a0, &a1, &a2, &a3);
    uint32x4_t b0 = vld1q_u32(cv_in + 4),  b1 = vld1q_u32(cv_in + 12),
               b2 = vld1q_u32(cv_in + 20), b3 = vld1q_u32(cv_in + 28);
    transpose4x4(&b0, &b1, &b2, &b3);
    uint32_t tlo[4] = { (uint32_t)ctr[0], (uint32_t)ctr[1], (uint32_t)ctr[2], (uint32_t)ctr[3] };
    uint32_t thi[4] = { (uint32_t)(ctr[0]>>32), (uint32_t)(ctr[1]>>32), (uint32_t)(ctr[2]>>32), (uint32_t)(ctr[3]>>32) };
    uint32x4_t v[16] = {
        a0, a1, a2, a3, b0, b1, b2, b3,
        vdupq_n_u32(IV0), vdupq_n_u32(IV1), vdupq_n_u32(IV2), vdupq_n_u32(IV3),
        vld1q_u32(tlo), vld1q_u32(thi),
        vdupq_n_u32(blen), vdupq_n_u32(flags)
    };
    uint32x4_t m[16];
    load_msg_4x64(blk, m);
    compress_v4(v, m);
    uint32x4_t o0 = veorq_u32(v[0], v[8]),  o1 = veorq_u32(v[1], v[9]),
               o2 = veorq_u32(v[2], v[10]), o3 = veorq_u32(v[3], v[11]);
    uint32x4_t o4 = veorq_u32(v[4], v[12]), o5 = veorq_u32(v[5], v[13]),
               o6 = veorq_u32(v[6], v[14]), o7 = veorq_u32(v[7], v[15]);
    transpose4x4(&o0, &o1, &o2, &o3);
    transpose4x4(&o4, &o5, &o6, &o7);
    vst1q_u32(cv_out + 0, o0);  vst1q_u32(cv_out + 4, o4);
    vst1q_u32(cv_out + 8, o1);  vst1q_u32(cv_out + 12, o5);
    vst1q_u32(cv_out + 16, o2); vst1q_u32(cv_out + 20, o6);
    vst1q_u32(cv_out + 24, o3); vst1q_u32(cv_out + 28, o7);
}

void blincs_vk_compress_x8_cv(
    const uint32_t cv_in[64], const uint8_t blk[512], const uint64_t ctr[8],
    uint32_t blen, uint32_t flags, uint32_t cv_out[64]
) {
    compress_x4_cv_half(cv_in, blk, ctr, blen, flags, cv_out);
    compress_x4_cv_half(cv_in + 32, blk + 256, ctr + 4, blen, flags, cv_out + 32);
}
