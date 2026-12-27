//! Option 3 message framing (`ctxFrame`), 3-call `Hedged-1-NMAC` (`HPRF`), and 3-call `H_MSG`
//! for both contiguous slices and two-pass streaming producers.

#[cfg(feature = "std")]
use crate::SignError;
#[cfg(feature = "std")]
use crate::params::{DefaultStreamHasher, DefaultVerifyBackend};
use crate::params::{
    KEY_LEN, MAX_CTX_LEN, SALT_LEN, SecretKey, SignBackend, StreamHasher, VERIFYING_KEY_LEN, ct_eq_bytes, derive_k_msg_with, derive_x_with,
    hash_d_msg_framed_with,
};

/// Compute `(R, D_msg, X)` in one slice pass (`has_e_hi = false`, `e_hi = 0`) over backend `B`.
pub(crate) fn prepare_sign_slice_with<B: SignBackend>(
    sk: &SecretKey,
    vk: &[u8; VERIFYING_KEY_LEN],
    opt_rand: &[u8; SALT_LEN],
    ctx: &[u8],
    message: &[u8],
) -> ([u8; SALT_LEN], [u8; 32], [u8; 32]) {
    assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
    let r = sk.derive_salt_slice_with::<B>(opt_rand, ctx, message);
    let k_msg = derive_k_msg_with::<B>(sk.public_seed(), vk, &r, sk.shape(), 0);
    let d_msg = hash_d_msg_framed_with::<B>(&k_msg, ctx, message);
    let x = derive_x_with::<B>(sk.public_seed(), &d_msg, &r);
    (r, d_msg, x)
}

/// Closure-free `#![no_std]` two-pass streaming signer state (pass 1: `D_salt` over `(ctx, msg)`).
pub(crate) struct StreamSignPass1<H> {
    k_in: [u8; KEY_LEN],
    h_salt: H,
    len: u64,
}

/// Closure-free `#![no_std]` two-pass streaming signer state (pass 2: simultaneous re-hash of
/// `D_salt` for TOCTOU mutation detection and `D_msg` for randomized message digest `X`).
pub(crate) struct StreamSignPass2<H> {
    r: [u8; SALT_LEN],
    d_salt1: [u8; 32],
    len1: u64,
    h_salt2: H,
    h_msg: H,
    len2: u64,
}

impl<H: StreamHasher> StreamSignPass1<H> {
    /// Start pass 1 of two-pass streaming signing, absorbing `[0u8; 8] || 0x00 || len(ctx) || ctx`.
    pub(crate) fn new_with<B: SignBackend>(sk: &SecretKey, opt_rand: &[u8; SALT_LEN], ctx: &[u8]) -> Self {
        assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
        let k_in = sk.derive_k_in_with::<B>(opt_rand);
        let mut h_salt = H::new_keyed(&k_in);
        let salt_prefix = [0u8, 0, 0, 0, 0, 0, 0, 0, 0x00, ctx.len() as u8];
        h_salt.update(&salt_prefix);
        h_salt.update(ctx);
        Self { k_in, h_salt, len: (10 + ctx.len()) as u64 }
    }

    /// Feed a pass-1 message chunk into `D_salt` and accumulate its exact byte count.
    pub(crate) fn update(&mut self, chunk: &[u8]) {
        match self.len.checked_add(chunk.len() as u64) {
            Some(next) => self.len = next,
            None => panic!("message length overflow"),
        }
        self.h_salt.update(chunk);
    }

    /// Finish pass 1, derive `(R, K_msg)`, and initialize pass 2 (`D_salt2` + `D_msg`).
    pub(crate) fn into_pass2<B: SignBackend>(&self, sk: &SecretKey, vk: &[u8; VERIFYING_KEY_LEN], opt_rand: &[u8; SALT_LEN], ctx: &[u8]) -> StreamSignPass2<H> {
        assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
        let d_salt1 = self.h_salt.finalize();
        let r = sk.finalize_salt_with::<B>(&d_salt1, opt_rand);
        let k_msg = derive_k_msg_with::<B>(sk.public_seed(), vk, &r, sk.shape(), 0);
        let mut h_salt2 = H::new_keyed(&self.k_in);
        let salt_prefix = [0u8, 0, 0, 0, 0, 0, 0, 0, 0x00, ctx.len() as u8];
        h_salt2.update(&salt_prefix);
        h_salt2.update(ctx);
        let mut h_msg = H::new_keyed(&k_msg);
        let msg_prefix = [0x00u8, ctx.len() as u8];
        h_msg.update(&msg_prefix);
        h_msg.update(ctx);
        StreamSignPass2 { r, d_salt1, len1: self.len, h_salt2, h_msg, len2: (10 + ctx.len()) as u64 }
    }
}

impl<H: StreamHasher> StreamSignPass2<H> {
    /// Feed a pass-2 message chunk into BOTH `D_salt2` (TOCTOU guard) and `D_msg`.
    pub(crate) fn update(&mut self, chunk: &[u8]) {
        match self.len2.checked_add(chunk.len() as u64) {
            Some(next) => self.len2 = next,
            None => panic!("message length overflow"),
        }
        self.h_salt2.update(chunk);
        self.h_msg.update(chunk);
    }

    /// Verify identical pass-1/pass-2 byte count and constant-time `D_salt` match (returning
    /// `None` on any stream mutation), and otherwise derive `(R, D_msg, X)`.
    pub(crate) fn finalize<B: SignBackend>(&self, sk: &SecretKey) -> Option<([u8; SALT_LEN], [u8; 32], [u8; 32])> {
        let d_salt2 = self.h_salt2.finalize();
        if self.len1 != self.len2 || !ct_eq_bytes(&self.d_salt1, &d_salt2) {
            return None;
        }
        let d_msg = self.h_msg.finalize();
        let x = derive_x_with::<B>(sk.public_seed(), &d_msg, &self.r);
        Some((self.r, d_msg, x))
    }
}

/// Compute `(R, D_msg, X)` over a streaming 2-pass producer, verifying identical byte count and
/// identical `D_salt` across pass 1 and pass 2 (fail-closed `SignError::StreamChanged`).
#[cfg(feature = "std")]
pub(crate) fn prepare_sign_stream<E>(
    sk: &SecretKey,
    vk: &[u8; VERIFYING_KEY_LEN],
    opt_rand: &[u8; SALT_LEN],
    ctx: &[u8],
    mut feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
) -> Result<([u8; SALT_LEN], [u8; 32], [u8; 32]), SignError<E>> {
    let mut pass1 = StreamSignPass1::<DefaultStreamHasher>::new_with::<DefaultVerifyBackend>(sk, opt_rand, ctx);
    feed(&mut |chunk| pass1.update(chunk)).map_err(SignError::Producer)?;
    let mut pass2 = pass1.into_pass2::<DefaultVerifyBackend>(sk, vk, opt_rand, ctx);
    feed(&mut |chunk| pass2.update(chunk)).map_err(SignError::Producer)?;
    pass2.finalize::<DefaultVerifyBackend>(sk).ok_or(SignError::StreamChanged)
}
