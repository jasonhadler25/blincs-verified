#!/usr/bin/env bash
# Single-command end-to-end formal verification suite for flagship `blincs_verify::VerifyingKey::verify()`.
#
# Verifies ALL layers from Rust source + linked ARM64 binary down to mathematical `BlincsSpec.verifySpec`:
#   [1/5] Z3 5.5.0 linked-executable proof of 16/16 zero-branch ARM64 NEON/scalar kernels +
#         Design X H<=46 domain disjointness + 6/6 binary tamper controls + 2/2 SME2 linked byte-identity
#         (plus optional `prove_sme2.py` symbolic induction if `BLAKE3_VERIFY_DIR` is set)
#   [2/5] Live Charon + Aeneas extraction of `crates/blincs-verify` (asserting 0 axioms & 0 drift vs committed Lean)
#   [3/5] Lean 4.36.0 clean build of all 8 proof modules with `-DwarningAsError=true`
#   [4/5] External `leanchecker` kernel verification on all 8 `.olean`s + `check_axioms.lean` strict axiom audit
#   [5/5] 6/6 live planted Rust source fault controls (`run_flagship_controls.sh`)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="${REPO_DIR:-$(cd "$SCRIPT_DIR/.." && pwd)}"
LEAN_DIR="$SCRIPT_DIR/lean"
Z3_DIR="$SCRIPT_DIR/z3"

LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"
LEANCHECKER_BIN="${LEANCHECKER_BIN:-$(command -v leanchecker || echo "$HOME/.elan/bin/leanchecker")}"
Z3_PYTHON="${Z3_PYTHON:-python3}"
BENCH_BIN="${BENCH_BIN:-$REPO_DIR/bench/target/release/blincs-bench}"
SME2_ASM="${SME2_ASM:-$REPO_DIR/crates/blincs-verify-kernels/kernels/blincs_vk_sme2.S}"

if [[ -z "${AENEAS_ROOT:-}" ]]; then
  echo "ERROR: AENEAS_ROOT must point to the Aeneas Lean backend directory." >&2
  exit 2
fi
AENEAS_LP="${AENEAS_ROOT}/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/batteries/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/Qq/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/aesop/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/proofwidgets/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/importGraph/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/LeanSearchClient/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/plausible/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/mathlib/.lake/build/lib/lean"

echo "========================================================================="
echo " [1/5] Z3 Linked-Binary Verification of ARM64 NEON + SME2 Kernels"
echo "========================================================================="
if [[ ! -x "$BENCH_BIN" ]]; then
  echo "Building release blincs-bench..."
  (cd "$REPO_DIR/bench" && cargo build --release --offline)
fi
"$Z3_PYTHON" "$Z3_DIR/z3_verify_flagship_kernels.py" "$BENCH_BIN" "$SME2_ASM"

if [[ -n "${BLAKE3_VERIFY_DIR:-}" && -f "${BLAKE3_VERIFY_DIR}/prove_sme2.py" ]]; then
  echo "--- Running SME2 512-bit symbolic induction (parents_every + every) ---"
  SHIM="$(mktemp -d "${TMPDIR:-$HOME/tmp}/blincs_llvm_shim_XXXXXX")"
  ln -sf "$(command -v objdump)" "$SHIM/llvm-objdump"
  PATH="$SHIM:$PATH" "$Z3_PYTHON" "${BLAKE3_VERIFY_DIR}/prove_sme2.py" parents_every every
  rm -rf "$SHIM"
fi

echo "========================================================================="
echo " [2/5] Live Charon + Aeneas Extraction Drift Check"
echo "========================================================================="
TMP_EXT="$(mktemp -d "${TMPDIR:-$HOME/tmp}/blincs_drift_XXXXXX")"
trap 'rm -rf "$TMP_EXT"' EXIT
REPO_DIR="$REPO_DIR" OUT_DIR="$TMP_EXT" "$LEAN_DIR/extract_verify.sh"
if ! diff -u "$LEAN_DIR/BlincsFlagshipVerify.lean" "$TMP_EXT/BlincsFlagshipVerify.lean" >"$TMP_EXT/diff.txt"; then
  echo "ERROR: Committed verify/lean/BlincsFlagshipVerify.lean drifted from live Charon+Aeneas extraction!" >&2
  head -n 40 "$TMP_EXT/diff.txt" >&2
  exit 1
fi
echo "PASS: Live Charon+Aeneas extraction matches committed BlincsFlagshipVerify.lean byte-for-byte!"

echo "========================================================================="
echo " [3/5] Lean 4.36.0 Clean Build (-DwarningAsError=true, 8/8 Modules)"
echo "========================================================================="
(
  cd "$LEAN_DIR"
  for mod in BlincsFlagshipVerify BlincsSpec BackendContract PureBackendProof ShapeAndTweaksProof CodingProof TreeHashProof EndToEndFlagshipProof; do
    echo "  Compiling ${mod}.lean ..."
    LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEAN_BIN" -DwarningAsError=true -o "${mod}.olean" "${mod}.lean"
  done
)

echo "========================================================================="
echo " [4/5] External leanchecker + Strict Standard-Axiom Audit"
echo "========================================================================="
(
  cd "$LEAN_DIR"
  for mod in BlincsFlagshipVerify BlincsSpec BackendContract PureBackendProof ShapeAndTweaksProof CodingProof TreeHashProof EndToEndFlagshipProof; do
    LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEANCHECKER_BIN" "$mod"
    echo "  [OK] leanchecker $mod"
  done
  AX_OUT="$(LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEAN_BIN" -DwarningAsError=true check_axioms.lean 2>&1)"
  echo "$AX_OUT"
  if echo "$AX_OUT" | grep -qE "sorryAx|ofReduceBool|trustCompiler|nativeDecide"; then
    echo "ERROR: Forbidden axiom detected!" >&2
    exit 1
  fi
  echo "$AX_OUT" | grep "depends on axioms:" | while read -r line; do
    if ! echo "$line" | grep -qE "^'.*' depends on axioms: \[(propext(, )?|Classical\.choice(, )?|Quot\.sound(, )?)+\]$"; then
      echo "ERROR: Unexpected axiom line: $line" >&2
      exit 1
    fi
  done
)
echo "PASS: All 15 flagship theorems depend ONLY on [propext, Classical.choice, Quot.sound]!"

echo "========================================================================="
echo " [5/5] 6/6 Live Planted Rust Source Fault Controls"
echo "========================================================================="
REPO_DIR="$REPO_DIR" AENEAS_ROOT="$AENEAS_ROOT" LEAN_BIN="$LEAN_BIN" \
  "$LEAN_DIR/run_flagship_controls.sh"

echo "========================================================================="
echo " ALL FLAGSHIP VERIFICATION GATES PASSED 100% (Z3 + CHARON/AENEAS + LEAN4 + LEANCHECKER + CONTROLS)!"
echo "========================================================================="
