//! Zero-dependency build script assembling the Z3-verified AArch64 NEON + SME2 leaf kernels
//! when targeting `aarch64` without `pure-rust`. Emits nothing on other targets (e.g. Cortex-M).

use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=kernels/blincs_vk_neon.c");
    println!("cargo:rerun-if-changed=kernels/blincs_vk_p11_neon.S");
    println!("cargo:rerun-if-changed=kernels/blincs_vk_sme2.S");

    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let pure_rust = env::var_os("CARGO_FEATURE_PURE_RUST").is_some();
    if arch != "aarch64" || pure_rust {
        return;
    }

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let cc = env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let ar = env::var("AR").unwrap_or_else(|_| "ar".to_string());

    let neon_o = out_dir.join("blincs_vk_neon.o");
    let p11_o = out_dir.join("blincs_vk_p11_neon.o");
    let sme2_o = out_dir.join("blincs_vk_sme2.o");
    let lib_a = out_dir.join("libblincs_vk_kernels.a");

    let run = |cmd: &mut Command, what: &str| {
        let status = cmd.status().unwrap_or_else(|e| panic!("failed to spawn {what}: {e}"));
        assert!(status.success(), "{what} failed with {status}");
    };

    run(Command::new(&cc).args(["-O3", "-std=c11", "-c", "-o"]).arg(&neon_o).arg(manifest_dir.join("kernels/blincs_vk_neon.c")), "cc blincs_vk_neon.c");
    run(Command::new(&cc).args(["-c", "-o"]).arg(&p11_o).arg(manifest_dir.join("kernels/blincs_vk_p11_neon.S")), "cc blincs_vk_p11_neon.S");
    run(Command::new(&cc).args(["-march=armv9-a+sme2", "-c", "-o"]).arg(&sme2_o).arg(manifest_dir.join("kernels/blincs_vk_sme2.S")), "cc blincs_vk_sme2.S");

    let _ = std::fs::remove_file(&lib_a);
    run(Command::new(&ar).args(["rcs"]).arg(&lib_a).arg(&neon_o).arg(&p11_o).arg(&sme2_o), "ar libblincs_vk_kernels.a");

    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=blincs_vk_kernels");
}
