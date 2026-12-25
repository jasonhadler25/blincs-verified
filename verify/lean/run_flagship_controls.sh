#!/usr/bin/env bash
# Live planted Rust source fault controls for the flagship `blincs_verify` Lean 4 proof.
#
# For each of 6 realistic cryptographic bugs injected into a disposable copy of
# `crates/blincs-verify/src/{shape,coding,verified_path}.rs`, this script runs:
#   1. Live Charon -> Aeneas extraction (`extract_verify.sh`) on the mutated Rust crate
#   2. Lean 4.36.0 compilation of the extracted module + target proof module
#   3. Asserts the Lean proof REJECTS the mutated Rust code (exit != 0).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="${REPO_DIR:-$(cd "$SCRIPT_DIR/../.." && pwd)}"
LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"

if [[ -z "${AENEAS_ROOT:-}" ]]; then
  echo "ERROR: AENEAS_ROOT must point to the Aeneas Lean backend directory." >&2
  exit 2
fi
if ! command -v charon >/dev/null 2>&1 || ! command -v aeneas >/dev/null 2>&1; then
  echo "ERROR: charon and aeneas must be on PATH." >&2
  exit 2
fi

AENEAS_LP="${AENEAS_ROOT}/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/batteries/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/Qq/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/aesop/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/proofwidgets/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/importGraph/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/LeanSearchClient/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/plausible/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/mathlib/.lake/build/lib/lean"

SCRATCH_BASE="${TMPDIR:-$HOME/tmp}"
mkdir -p "$SCRATCH_BASE"
WORK="$(mktemp -d "${SCRATCH_BASE}/blincs_flagship_controls_XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

# Controls: id ~ rel_rust_file ~ old_snippet ~ new_snippet ~ lean_chain_csv ~ description
CONTROLS=(
  "ctrl1_ctx_len_bypass~crates/blincs-verify/src/shape.rs~pub const MAX_CTX_LEN: usize = 255;~pub const MAX_CTX_LEN: usize = 256;~BlincsFlagshipVerify,BackendContract,PureBackendProof,ShapeAndTweaksProof,CodingProof,TreeHashProof,EndToEndFlagshipProof~MAX_CTX_LEN 255->256 framing bypass"
  "ctrl2_tweak_domain_sep~crates/blincs-verify/src/shape.rs~pub const T_K_MSG: u64 = t_kdf(0xC, 0);~pub const T_K_MSG: u64 = t_kdf(0xD, 0);~BlincsFlagshipVerify,BackendContract,ShapeAndTweaksProof~T_K_MSG domain tag 0xC->0xD"
  "ctrl3_shape_version~crates/blincs-verify/src/shape.rs~if ver != 1 {~if ver > 1 {~BlincsFlagshipVerify,BackendContract,ShapeAndTweaksProof~Shape::from_bytes accepts version 0"
  "ctrl4_wots_pascal~crates/blincs-verify/src/coding.rs~const INIT_C0: u64 = comb_u64(63, 23);~const INIT_C0: u64 = comb_u64(63, 22);~BlincsFlagshipVerify,BackendContract,ShapeAndTweaksProof,CodingProof~WOTS-MT Pascal INIT_C0 C(63,23)->C(63,22)"
  "ctrl5_blake3_root_flag~crates/blincs-verify/src/verified_path.rs~let root_cv = B::compress_block(kw, &root_pair, 64, 0, KEYED_HASH | PARENT | ROOT);~let root_cv = B::compress_block(kw, &root_pair, 64, 0, KEYED_HASH | PARENT);~BlincsFlagshipVerify,BackendContract,PureBackendProof,TreeHashProof~finalize_cv_stack_with drops BLAKE3 ROOT flag"
  "ctrl6_wots_wave4_step~crates/blincs-verify/src/verified_path.rs~w_ctr[i4] = wots_ctr(ch_base, b4[i4], 3);~w_ctr[i4] = wots_ctr(ch_base, b4[i4], 2);~BlincsFlagshipVerify,BackendContract,PureBackendProof,ShapeAndTweaksProof,CodingProof,TreeHashProof,EndToEndFlagshipProof~wots_wave4 step counter 3->2"
)

run_one_control() {
  local spec="$1"
  IFS='~' read -r cid relfile old_s new_s chain desc <<< "$spec"
  local cdir="$WORK/$cid"
  local rdir="$cdir/repo"
  local ldir="$cdir/lean"
  mkdir -p "$rdir/crates" "$ldir"

  # Minimal self-contained workspace copy (avoids copying target/ or git objects)
  cp "$REPO_DIR/Cargo.toml" "$rdir/Cargo.toml"
  cp "$REPO_DIR/Cargo.lock" "$rdir/Cargo.lock"
  cp -R "$REPO_DIR/src" "$rdir/src"
  cp -R "$REPO_DIR/crates/blincs-verify" "$rdir/crates/blincs-verify"
  cp -R "$REPO_DIR/crates/blincs-verify-kernels" "$rdir/crates/blincs-verify-kernels"

  # Apply exact single-occurrence mutation
  python3 - "$rdir/$relfile" "$old_s" "$new_s" <<'PY'
import sys
path, old, new = sys.argv[1], sys.argv[2], sys.argv[3]
txt = open(path, encoding="utf-8").read()
cnt = txt.count(old)
if cnt != 1:
    print(f"ERROR: expected 1 match for {old!r} in {path}, found {cnt}", file=sys.stderr)
    sys.exit(2)
open(path, "w", encoding="utf-8").write(txt.replace(old, new, 1))
PY

  # Copy proof .lean sources and prebuilt BlincsSpec.olean (independent of extracted Rust!)
  cp "$SCRIPT_DIR"/BlincsSpec.olean "$ldir/"
  cp "$SCRIPT_DIR"/BlincsSpec.lean "$SCRIPT_DIR"/BackendContract.lean \
     "$SCRIPT_DIR"/PureBackendProof.lean "$SCRIPT_DIR"/ShapeAndTweaksProof.lean \
     "$SCRIPT_DIR"/CodingProof.lean "$SCRIPT_DIR"/TreeHashProof.lean \
     "$SCRIPT_DIR"/EndToEndFlagshipProof.lean "$ldir/"

  # 1. Live Charon + Aeneas extraction on mutated Rust crate (must succeed so the
  #    semantic Lean proof is what rejects the bug, not a syntax/extraction failure)
  if ! REPO_DIR="$rdir" OUT_DIR="$ldir" "$SCRIPT_DIR/extract_verify.sh" >"$cdir/extract.log" 2>&1; then
    echo "FAIL [$cid] unexpected Charon/Aeneas extraction error ($desc)" >&2
    tail -n 20 "$cdir/extract.log" >&2
    return 1
  fi

  # 2. Recompile Lean modules in chain; BlincsFlagshipVerify MUST compile and a proof module MUST reject!
  IFS=',' read -r -a mods <<< "$chain"
  local failed_mod=""
  for m in "${mods[@]}"; do
    if ! (cd "$ldir" && LEAN_PATH="$AENEAS_LP:$ldir" "$LEAN_BIN" -DwarningAsError=true -o "${m}.olean" "${m}.lean" >"$cdir/lean_${m}.log" 2>&1); then
      failed_mod="$m"
      break
    fi
  done

  if [[ "$failed_mod" == "BlincsFlagshipVerify" ]]; then
    echo "FAIL [$cid] BlincsFlagshipVerify itself failed to elaborate ($desc)" >&2
    tail -n 20 "$cdir/lean_BlincsFlagshipVerify.log" >&2
    return 1
  fi
  if [[ -z "$failed_mod" ]]; then
    echo "FAIL [$cid] Lean ACCEPTED mutated Rust code! ($desc)" >&2
    return 1
  fi
  echo "PASS [$cid] live Charon+Aeneas extracted; Lean REJECTED mutated Rust in ${failed_mod}.lean ($desc)"
  return 0
}

echo "=== Running 6/6 Live Planted Rust Fault Controls (Charon -> Aeneas -> Lean 4) ==="
PIDS=()
NAMES=()
for spec in "${CONTROLS[@]}"; do
  cid="${spec%%~*}"
  NAMES+=("$cid")
  run_one_control "$spec" >"$WORK/${cid}.result" 2>&1 &
  PIDS+=($!)
done

FAIL=0
for i in "${!PIDS[@]}"; do
  if ! wait "${PIDS[$i]}"; then
    FAIL=1
  fi
  cat "$WORK/${NAMES[$i]}.result"
done

if [[ "$FAIL" -ne 0 ]]; then
  echo "ERROR: One or more planted Rust fault controls FAILED!" >&2
  exit 1
fi
echo "=== ALL 6/6 LIVE PLANTED RUST FAULT CONTROLS PASSED (6/6 REJECTED)!! ==="
