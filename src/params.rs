//! Option 3 + SME2-Contiguous Design X protocol parameters & shape-bound `SecretKey`
//! (strictly Volatile side: `has_e_hi = false`; unified verifier in `blincs-verify` handles all shapes).

#[cfg(feature = "std")]
use blake3_servil_core::Mode;
#[cfg(feature = "std")]
use blake3_servil_core::throughput::Compressor;
#[cfg(feature = "std")]
pub(crate) use blincs_verify_kernels::VerifyBackend;
pub(crate) use blincs_verify_kernels::{DefaultStreamHasher, DefaultVerifyBackend, SignBackend, StreamHasher};

pub(crate) use blincs_verify::__internal::{
    T_H_SALT_IN, T_H_SALT_OUT, T_PK_SEED, T_SK_PRF, T_SK_TREE, compute_vk_with, derive_k_msg_with, derive_x_with, fold11_with, hash_d_msg_framed_with,
    parse_and_validate_header, parse_selector, quadfold64_with, t_fors_leaf, t_fors_node, t_fors_prf, t_ht_node, t_wots_chain, t_wots_prf, wots_mt_unrank,
};
#[cfg(feature = "std")]
pub(crate) use blincs_verify::__internal::{t_wots_fold, walk_ht_path_with};
pub(crate) use blincs_verify::{
    BASE_HEADER_LEN, FORS_A, FORS_K, FORS_SECTION_LEN, FORS_T, KEY_LEN, MAX_CTX_LEN, N, SALT_LEN, Shape, VERIFYING_KEY_LEN, VOLATILE_SIG_LEN, WOTS_LAYER_LEN,
    WOTS_LEN, WOTS_STEPS,
};

/// Byte length of a BLINCS Option 3 master secret seed (`32` bytes).
pub const SEED_LEN: usize = 32;

/// Maximum per-layer hypertree height accepted by the host volatile-RAM signing key
/// (`h_l <= 20`, capping the volatile `TopCache` at `2 * 2^20 * 16 = 32 MiB` and avoiding shift
/// overflow on 32-bit targets). Note: [`blincs_verify`] continues to verify all wire-valid
/// Option 3 + Design X shapes (`1 <= h_l <= 40`, `8 <= H <= 46`).
pub const MAX_HOST_LAYER_HEIGHT: u8 = 20;

/// Error returned when constructing a Volatile host signing key with an unsupported shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvalidHostShape {
    /// Non-Volatile shape (`has_e_hi == true`) rejected by the strictly Volatile signer.
    RequiresVolatile,
    /// A hypertree layer height exceeds [`MAX_HOST_LAYER_HEIGHT`] (`20`).
    LayerHeightExceedsHostLimit {
        /// Zero-based hypertree layer index.
        layer: usize,
        /// Requested layer height.
        height: u8,
    },
}

impl core::fmt::Display for InvalidHostShape {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::RequiresVolatile => f.write_str("Volatile SigningKey requires has_e_hi == false"),
            Self::LayerHeightExceedsHostLimit { layer, height } => {
                write!(f, "host SigningKey layer {layer} height {height} exceeds MAX_HOST_LAYER_HEIGHT ({MAX_HOST_LAYER_HEIGHT})")
            }
        }
    }
}

impl core::error::Error for InvalidHostShape {}

/// Validate that `shape` is acceptable for the strictly Volatile host signer.
#[cfg_attr(not(feature = "std"), allow(dead_code))]
#[inline]
pub(crate) const fn validate_host_shape(shape: Shape) -> Result<(), InvalidHostShape> {
    if shape.has_e_hi() {
        return Err(InvalidHostShape::RequiresVolatile);
    }
    let mut l = 0usize;
    while l < shape.layers() {
        let hl = shape.height(l);
        if hl > MAX_HOST_LAYER_HEIGHT {
            return Err(InvalidHostShape::LayerHeightExceedsHostLimit { layer: l, height: hl });
        }
        l += 1;
    }
    Ok(())
}

/// Crash-only fail-stop on detected signing integrity faults (hardware corruption or code bug).
/// Aborts unconditionally under `std` with zero I/O (never catchable by `catch_unwind`) and
/// panics into the target `#[panic_handler]` on `#![no_std]` builds.
macro_rules! fail_stop {
    ($msg:literal) => {{
        #[cfg(feature = "std")]
        ::std::process::abort();
        #[cfg(not(feature = "std"))]
        panic!($msg);
    }};
}
pub(crate) use fail_stop;

/// Constant-time byte-slice equality check (returns `false` immediately on length mismatch).
#[inline]
pub(crate) fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    let mut i = 0usize;
    while i < a.len() {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    let diff = core::hint::black_box(diff);
    diff == 0
}

/// Copy 16 bytes into `out[off..off + 16]` without nested mutable slice borrows (Aeneas-clean).
#[inline(always)]
pub(crate) fn write_node16(out: &mut [u8], off: usize, node: &[u8; N]) {
    let mut i = 0usize;
    while i < N {
        out[off + i] = node[i];
        i += 1;
    }
}

/// Pack two 16-byte nodes into a 32-byte parent-hash input block.
#[inline(always)]
pub(crate) fn pack_pair16(a: &[u8; N], b: &[u8; N]) -> [u8; 32] {
    [
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15], b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15],
    ]
}

/// Canonical Volatile `[10, 10, 14]` layer heights derived from [`Shape::VOLATILE_10_10_14`].
pub(crate) const VOL_H0: usize = Shape::VOLATILE_10_10_14.height(0) as usize;
pub(crate) const VOL_H1: usize = Shape::VOLATILE_10_10_14.height(1) as usize;
pub(crate) const VOL_H2: usize = Shape::VOLATILE_10_10_14.height(2) as usize;
pub(crate) const VOL_L2_LEAVES: usize = 1 << VOL_H2;

/// Embedded `CompactSigningKey` L2 upper binary-heap cache (`h = 7..=14`, 1-based slots `1..256`, `4 KiB`).
pub(crate) const COMPACT_CACHE_MIN_H: usize = 7;
pub(crate) const COMPACT_CACHE_SUB_LEAVES: usize = 1 << COMPACT_CACHE_MIN_H;
/// Number of 16-byte slots in [`crate::CompactSigningKey`]'s indexed top-layer (`h = 7..=14`) Merkle cache.
pub const COMPACT_CACHE_SLOTS: usize = 1 << (VOL_H2 - COMPACT_CACHE_MIN_H + 1);
/// Byte length of [`crate::CompactSigningKey`]'s indexed top-layer Merkle cache (`4,096` B).
pub const COMPACT_CACHE_LEN: usize = COMPACT_CACHE_SLOTS * N;

/// Map a layer node `(h, u)` (`h in 0..=hl`, `u < 2^(hl - h)`) to its canonical 1-based binary-heap
/// slot `2^(hl - h) + u` (`1` = root at `h = hl, u = 0`).
#[inline(always)]
pub(crate) const fn heap_slot(hl: usize, h: usize, u: usize) -> usize {
    (1usize << (hl - h)) + u
}

/// Shape-bound working keys derived deterministically from `(master_seed, shape4)` via `0xE:4/1/0`.
#[derive(Clone)]
pub(crate) struct SecretKey {
    master_seed: [u8; SEED_LEN],
    shape: Shape,
    p: [u8; KEY_LEN],
    sk_tree: [u8; KEY_LEN],
    sk_prf: [u8; KEY_LEN],
}

impl SecretKey {
    /// Derive `(P, sk_tree, sk_prf)` from `(master_seed, shape)` using Design X `0xE:4/1/0`
    /// over parametric backend `B: SignBackend`. Rejects non-Volatile shapes (`has_e_hi = true`).
    pub(crate) fn derive_with<B: SignBackend>(master_seed: [u8; SEED_LEN], shape: Shape) -> Self {
        assert!(!shape.has_e_hi(), "Volatile signer requires has_e_hi == false");
        let s4 = shape.to_bytes();
        let p = B::thash32_in4(&master_seed, &s4, T_PK_SEED);
        let mut p_s4 = [0u8; 36];
        let mut i = 0usize;
        while i < 32 {
            p_s4[i] = p[i];
            i += 1;
        }
        p_s4[32] = s4[0];
        p_s4[33] = s4[1];
        p_s4[34] = s4[2];
        p_s4[35] = s4[3];
        let sk_tree = B::thash32_in36(&master_seed, &p_s4, T_SK_TREE);
        let sk_prf = B::thash32_in36(&master_seed, &p_s4, T_SK_PRF);
        Self { master_seed, shape, p, sk_tree, sk_prf }
    }

    /// Derive `(P, sk_tree, sk_prf)` from `(master_seed, shape)` using the default backend.
    #[cfg(feature = "std")]
    pub(crate) fn derive(master_seed: [u8; SEED_LEN], shape: Shape) -> Self {
        blake3_servil_core::initialize();
        Self::derive_with::<DefaultVerifyBackend>(master_seed, shape)
    }

    #[inline(always)]
    pub(crate) fn master_seed(&self) -> &[u8; SEED_LEN] {
        &self.master_seed
    }

    #[inline(always)]
    pub(crate) fn shape(&self) -> Shape {
        self.shape
    }

    #[inline(always)]
    pub(crate) fn public_seed(&self) -> &[u8; KEY_LEN] {
        &self.p
    }

    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn pub_bulk(&self) -> Compressor {
        Compressor::new(Mode::Keyed(&self.p))
    }

    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn pub_on_core(&self) -> Compressor {
        Compressor::new(Mode::Keyed(&self.p)).on_this_core()
    }

    #[cfg(feature = "std")]
    #[inline]
    fn sk_tree_hasher(&self, bulk: bool) -> Compressor {
        let th = Compressor::new(Mode::Keyed(&self.sk_tree));
        if bulk { th } else { th.on_this_core() }
    }

    /// Derive `K_in = thash(sk_prf, opt_rand, 0x3:0, 32)` over parametric backend `B: SignBackend`.
    #[inline]
    pub(crate) fn derive_k_in_with<B: SignBackend>(&self, opt_rand: &[u8; SALT_LEN]) -> [u8; KEY_LEN] {
        B::thash32_in32(&self.sk_prf, opt_rand, T_H_SALT_IN)
    }

    /// Finalize `R = thash(sk_prf, D_salt || opt_rand, 0x2:0, 32)` over parametric backend `B: SignBackend`.
    #[inline]
    pub(crate) fn finalize_salt_with<B: SignBackend>(&self, d_salt: &[u8; 32], opt_rand: &[u8; SALT_LEN]) -> [u8; SALT_LEN] {
        let mut blk64 = [0u8; 64];
        let mut i = 0usize;
        while i < 32 {
            blk64[i] = d_salt[i];
            blk64[32 + i] = opt_rand[i];
            i += 1;
        }
        B::thash32_in64(&self.sk_prf, &blk64, T_H_SALT_OUT)
    }

    /// Derive `R` via 3-call `Hedged-1-NMAC` (`HPRF`) over `(ctx, message)` using `opt_rand`
    /// over parametric backend `B: SignBackend`.
    pub(crate) fn derive_salt_slice_with<B: SignBackend>(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> [u8; SALT_LEN] {
        assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
        let k_in = self.derive_k_in_with::<B>(opt_rand);
        let d_salt = B::hash_d_salt_framed(&k_in, ctx, message);
        self.finalize_salt_with::<B>(&d_salt, opt_rand)
    }

    /// Generate 4 consecutive 16-byte FORS leaf secrets via 2 Dual-PRF calls over backend `B`.
    #[inline]
    pub(crate) fn fors_prf_4_with<B: SignBackend>(&self, j: u64, tree: u8, start_pair: u16) -> [[u8; N]; 4] {
        B::fors_prf_4(&self.sk_tree, t_fors_prf(j, tree, start_pair))
    }

    /// Generate all 64 16-byte WOTS chain starts via 32 Dual-PRF calls over backend `B`.
    #[inline]
    pub(crate) fn wots_prf_64_with<B: SignBackend>(&self, layer: u8, pos: u64) -> [[u8; N]; WOTS_LEN] {
        B::wots_prf_64(&self.sk_tree, t_wots_prf(layer, pos, 0))
    }

    /// Generate `out.len()` consecutive 16-byte FORS leaf secrets (`out.len()` even)
    /// starting at `(j, tree, 2 * start_pair)` via Round-0-hoisted 32 B folded Dual PRF.
    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn fors_prf_range(&self, bulk: bool, j: u64, tree: u8, start_pair: u16, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        self.sk_tree_hasher(bulk).compress_counter_range(&[], t_fors_prf(j, tree, start_pair), pairs);
    }

    /// Generate `out.len()` consecutive 16-byte WOTS chain starts (`out.len()` even)
    /// starting at `(layer, pos_start, start_pair)` via SME2-contiguous Round-0-hoisted Dual PRF.
    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn wots_prf_range(&self, bulk: bool, layer: u8, pos_start: u64, start_pair: u8, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        self.sk_tree_hasher(bulk).compress_counter_range(&[], t_wots_prf(layer, pos_start, start_pair), pairs);
    }
}
