//! Exhaustive boundary-length differential parity tests between `FastAarch64Backend`,
//! `PureBackend`, and `blake3-servil-core` across every framing, chunk, slab, and tree boundary.

use blincs_verify::__internal::{ensure_init, hash_framed_slice};
use blincs_verify::verified_path::hash_d_msg_framed_with;
use blincs_verify_kernels::{DefaultVerifyBackend, PureBackend};

#[test]
fn framed_d_msg_matches_pure_and_servil_across_all_boundaries() {
    ensure_init();
    let key = [0x5Au8; 32];
    let ctx_lens = [0usize, 1, 12, 61, 62, 63, 64, 65, 127, 255];
    let msg_lens = [
        0usize, 1, 2, 32, 61, 62, 63, 64, 65, 128, 767, 768, 1021, 1022, 1023, 1024, 1025, 2047, 2048, 2049, 8192, 16383, 16384, 16385, 65536, 130048, 131070,
        131072, 131073, 132096, 262144, 263168, 1048576,
    ];

    let max_msg = *msg_lens.iter().max().unwrap();
    let msg_buf: Vec<u8> = (0..max_msg).map(|i| (i.wrapping_mul(131).wrapping_add(17) & 0xFF) as u8).collect();
    let ctx_buf: Vec<u8> = (0..255usize).map(|i| (i.wrapping_mul(37).wrapping_add(3) & 0xFF) as u8).collect();

    for &cl in &ctx_lens {
        let ctx = &ctx_buf[..cl];
        for &ml in &msg_lens {
            // Only test huge lengths with representative ctx lengths to keep test fast (~0.2s).
            if ml > 20_000 && !(cl == 0 || cl == 12 || cl == 255) {
                continue;
            }
            let msg = &msg_buf[..ml];
            let expected = hash_framed_slice::<0>(&key, ctx, msg);
            let fast = hash_d_msg_framed_with::<DefaultVerifyBackend>(&key, ctx, msg);
            assert_eq!(fast, expected, "DefaultVerifyBackend mismatch at ctx={cl}, msg={ml}");
            if ml <= 140_000 {
                let pure = hash_d_msg_framed_with::<PureBackend>(&key, ctx, msg);
                assert_eq!(pure, expected, "PureBackend mismatch at ctx={cl}, msg={ml}");
            }
        }
    }
}
