# Formal Verification of Flagship `blincs_verify::VerifyingKey::verify()`

This directory contains the complete, reproducible end-to-end formal verification suite for the flagship BLINCS verifier (`crates/blincs-verify`), proving functional equivalence against an independent mathematical BLINCS specification (`verify/lean/BlincsSpec.lean`) while running **faster than the unverified baseline across all 9 verification workloads**.

## Architecture

- **`crates/blincs-verify`** remains strictly `#![forbid(unsafe_code)]`, `#![no_std]`, and zero-allocation. Its entire verification pipeline (`verified_path.rs`, `shape.rs`, `coding.rs`, `verify_core.rs`) is parameterized over `blincs_verify_kernels::VerifyBackend`.
- **`crates/blincs-verify-kernels`** isolates the leaf BLAKE3 compression primitives behind `VerifyBackend`:
  - `PureBackend` (`--features pure-rust`, and default on non-`aarch64` targets such as Arm Cortex-M33/M55): 100% safe `#![no_std]` Rust extracted live by Charon + Aeneas with **0 axioms** and unconditionally proved in Lean 4 (`PureBackendProof.lean`).
  - `FastAarch64Backend` (default on `aarch64`): 16 straight-line zero-branch ARM64 NEON/scalar kernels + 2 SME2 512-bit bulk chunk/parent kernels, every single one proved in Z3 5.5.0 directly from the final linked executable on disk against stock 7-round BLAKE3.

## Proof Artifacts

### 1. Lean 4.36.0 + External `leanchecker` (`verify/lean/`)

All 8 modules compile with `-DwarningAsError=true`, pass external `leanchecker`, and pass `check_axioms.lean` with **only Lean's three standard axioms** `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 custom axioms):

| Module | Proves |
|---|---|
| `BlincsFlagshipVerify.lean` | Live Charon + Aeneas extraction of `crates/blincs-verify` (`324` defs, `0` axioms, `0` `blake3_servil_core` refs) |
| `BlincsSpec.lean` | Independent mathematical specification of BLAKE3, shape headers, counter tweaks, WOTS-MT, FORS, hypertree, and `verifySpec` |
| `BackendContract.lean` | `VerifyBackendSound B` interface contract |
| `PureBackendProof.lean` | Unconditional proof of `VerifyBackendSound PureBackend` |
| `ShapeAndTweaksProof.lean` | `Shape::from_bytes`, `parse_and_validate_header`, and all 10 `H <= 46` counter-tweak domains |
| `CodingProof.lean` | `parse_selector`, Hensel modular inverses, Pascal unranking, and disjoint `< 64` `wots_mt_buckets` |
| `TreeHashProof.lean` | Full 4-path BLAKE3 framed message hash (`1blk`, `2blk`, `1chunk`, `multi` with `1024`-chunk SME2 super-slabs, `128`-chunk slabs, `64`-chunk batch, binary CV stack) |
| `EndToEndFlagshipProof.lean` | `fold11_with`, `verify_fors_with`, `quadfold64_with`, 4-wave 22-lane SIMD `wots_verify_pk_with`, `walk_ht_path_with`, `reconstruct_root_from_x_with`, parametric **`rust_verify_with_backend_iff_spec`**, and unconditional **`rust_verifying_key_verify_iff_spec`** |
| `check_axioms.lean` | Strict `#print axioms` audit across all 15 major theorems |
| `run_flagship_controls.sh` | 6/6 live planted Rust source fault controls (`MAX_CTX_LEN`, `T_K_MSG`, header version check, WOTS-MT `INIT_C0`, BLAKE3 `ROOT` flag, wave-4 step counter) — each extracts via live Charon+Aeneas and is semantically rejected by Lean |

### 2. Z3 5.5.0 Linked-Binary Proofs (`verify/z3/`)

Run directly on the linked release executable (`bench/target/release/blincs-bench`):

- **Counter-tweak domain separation (`H <= 46`):** 36/36 pairwise disjoint + 9/9 non-zero (UNSAT).
- **16/16 zero-branch linked ARM64 NEON/scalar kernels:** `34,605` linked ARM64 instructions, `54,901` Z3 UNSAT queries, 0 branches.
- **2/2 SME2 512-bit bulk kernels** (`_blincs_vk_sme2_{chunks,parents}_512`): `3,628` linked SME2 instructions verified byte-identical to the clang-assembled SME2 object proved for every group count via symbolic induction (`parents_every` + `every`).
- **6/6 linked-binary tamper controls:** 1-bit / condition mutations patched directly into the executable on disk are all rejected by Z3.

## Reproducing All Verification Gates

```bash
# Prerequisites: charon, aeneas (AENEAS_ROOT), lean 4.36.0 + leanchecker, Python 3 + z3-solver
AENEAS_ROOT=/path/to/aeneas/backends/lean \
Z3_PYTHON=/path/to/python3-with-z3 \
./verify/verify_flagship.sh
```

`verify/verify_flagship.sh` runs all 5 stages sequentially:
1. Z3 linked-binary verification of all 18 ARM64 NEON + SME2 kernels + 6/6 tamper controls (+ optional `prove_sme2.py` induction when `BLAKE3_VERIFY_DIR` is set)
2. Live Charon + Aeneas extraction drift check (byte-for-byte match against `verify/lean/BlincsFlagshipVerify.lean`)
3. Clean Lean 4.36.0 compilation of all 8 modules (`-DwarningAsError=true`)
4. External `leanchecker` on all 8 `.olean`s + strict `check_axioms.lean` audit
5. 6/6 live planted Rust source fault controls

## Performance (Apple M6, Quiet Alternating A/B/A/B vs. Baseline `90e3b4dd43`)

| Workload (`blincs-bench`) | Baseline `90e3b4dd43` | Verified (`feat/verified-verifying-key`) | Delta |
|---|---:|---:|---:|
| `verify slice 32 B` | `9.8 us` | **`9.5 us`** | `-3.1%` |
| `verify slice 64 B` | `10.1 us` | **`9.6 us`** | `-5.0%` |
| `verify stream 64 B` | `10.4 us` | **`9.4–9.5 us`** | `-9.1%` |
| `verify slice 1 KiB` | `10.8 us` | **`10.4 us`** | `-3.7%` |
| `verify slice 64 KiB` | `24.7 us` (`2,654 MB/s`) | **`21.6 us` (`3,035 MB/s`)** | `-12.6%` |
| `verify slice 1 MiB` | `164.6 us` (`6,370 MB/s`) | **`162.8–163.0 us` (`6,437 MB/s`)** | `-1.0%` (`-46.6%` ins) |
| `verify stream 1 MiB` | `273.4–273.5 us` | **`271.2–272.2 us`** | `-0.6%` |
| `quorum 32 signers (SC)` | `136.7–136.8 us` | **`122.9–123.1 us`** (`7.09 IPC`) | `-10.0%` |
| `batch verify 32 sigs` | `314.0–314.2 us` | **`282.4–282.5 us`** (`7.08 IPC`) | `-10.1%` |
