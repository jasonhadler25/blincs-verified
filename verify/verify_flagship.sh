#!/usr/bin/env bash
# Single-command end-to-end formal verification suite for flagship `blincs_verify` (verifier)
# and `#![no_std]` `blincs::compact::CompactSigningKey` (signer), with zero `PureBackend`
# fallback (default `#![no_std]` build delegating 100% of BLAKE3 primitives to upstream
# Z3 + Lean-verified `blake3-servil-core`).
#
#   [1/4] Live Charon + Aeneas extraction of BOTH `crates/blincs-verify` AND `blincs` signer
#         on the default `#![no_std]` build (asserting 0 axioms, 0 `blake3_servil_core` refs,
#         and byte-for-byte match vs committed Lean)
#   [2/4] Lean 4.36.0 clean build of all 24 modules with `-DwarningAsError=true`
#   [3/4] External `leanchecker` kernel verification on all 24 `.olean`s +
#         `check_axioms.lean` strict standard-axiom audit (65/65 theorems, including
#         constructive non-vacuity witnesses for `VerifyBackendSound`, `StreamHasherSound`,
#         `SignBackendSound`, and `SignerStreamHasherSound`)
#   [4/4] 20/20 live planted Rust source fault controls (`run_flagship_controls.sh`:
#         10 verifier + 10 signer/host)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="${REPO_DIR:-$(cd "$SCRIPT_DIR/.." && pwd)}"
LEAN_DIR="$SCRIPT_DIR/lean"

LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"
LEANCHECKER_BIN="${LEANCHECKER_BIN:-$(command -v leanchecker || echo "$HOME/.elan/bin/leanchecker")}"

if [[ -z "${AENEAS_ROOT:-}" ]]; then
  echo "ERROR: AENEAS_ROOT must point to the Aeneas Lean backend directory." >&2
  exit 2
fi
AENEAS_LP="${AENEAS_ROOT}/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/batteries/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/Qq/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/aesop/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/proofwidgets/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/importGraph/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/LeanSearchClient/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/plausible/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/mathlib/.lake/build/lib/lean"

echo "========================================================================="
echo " [1/4] Live Charon + Aeneas Extraction Drift Check (Verifier + Signer)"
echo "========================================================================="
TMP_EXT="$(mktemp -d "${TMPDIR:-$HOME/tmp}/blincs_drift_XXXXXX")"
trap 'rm -rf "$TMP_EXT"' EXIT
REPO_DIR="$REPO_DIR" OUT_DIR="$TMP_EXT" "$LEAN_DIR/extract_verify.sh"
for f in Types.lean Funs.lean; do
  if ! diff -u "$LEAN_DIR/BlincsVerify/$f" "$TMP_EXT/BlincsVerify/$f" >"$TMP_EXT/diff_verify_$f.txt"; then
    echo "ERROR: Committed verify/lean/BlincsVerify/$f drifted from live Charon+Aeneas extraction!" >&2
    head -n 40 "$TMP_EXT/diff_verify_$f.txt" >&2
    exit 1
  fi
done
echo "PASS: Live Charon+Aeneas extraction matches committed BlincsVerify/{Types,Funs}.lean byte-for-byte!"

REPO_DIR="$REPO_DIR" OUT_DIR="$TMP_EXT" "$LEAN_DIR/extract_signer.sh"
for f in Types.lean Funs.lean; do
  if ! diff -u "$LEAN_DIR/BlincsSigner/$f" "$TMP_EXT/BlincsSigner/$f" >"$TMP_EXT/diff_signer_$f.txt"; then
    echo "ERROR: Committed verify/lean/BlincsSigner/$f drifted from live Charon+Aeneas extraction!" >&2
    head -n 40 "$TMP_EXT/diff_signer_$f.txt" >&2
    exit 1
  fi
done
echo "PASS: Live Charon+Aeneas extraction matches committed BlincsSigner/{Types,Funs}.lean byte-for-byte!"

ALL_MODS=(
  BlincsVerify/TypesExternal BlincsVerify/Types BlincsVerify/FunsExternal BlincsVerify/Funs BlincsFlagshipVerify
  BlincsSpec BackendContract ShapeAndTweaksProof CodingProof EndToEndFlagshipProof
  Base32Proof QuorumAndBatchProof StreamingVerifierProof
  BlincsSigner/TypesExternal BlincsSigner/Types BlincsSigner/FunsExternal BlincsSigner/Funs BlincsSignerVerify
  SignerSpec SignerBridge SignerBackendProof SignerCoreProof SignerProof StreamingSignerProof
)

echo "========================================================================="
echo " [2/4] Lean 4.36.0 Clean Build (-DwarningAsError=true, 24/24 Modules)"
echo "========================================================================="
(
  cd "$LEAN_DIR"
  rm -f ./*.olean ./BlincsVerify/*.olean ./BlincsSigner/*.olean
  for mod in "${ALL_MODS[@]}"; do
    echo "  Compiling ${mod}.lean ..."
    LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEAN_BIN" -DwarningAsError=true -R . -o "${mod}.olean" "${mod}.lean"
  done
)

echo "========================================================================="
echo " [3/4] External leanchecker (24/24) + Strict Standard-Axiom Audit (65/65)"
echo "========================================================================="
(
  cd "$LEAN_DIR"
  for mod in "${ALL_MODS[@]}"; do
    mname="${mod//\//.}"
    LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEANCHECKER_BIN" "$mname"
    echo "  [OK] leanchecker $mname"
  done
  AX_OUT="$(LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEAN_BIN" -DwarningAsError=true -R . check_axioms.lean 2>&1)"
  echo "$AX_OUT"
  python3 - "$AX_OUT" "$LEAN_DIR/check_axioms.lean" <<'PY'
import re, sys
txt = sys.argv[1]
expected = re.findall(r"(?m)^#print\s+axioms\s+(\S+)\s*$", open(sys.argv[2], encoding="utf-8").read())
if re.search(r"sorryAx|ofReduceBool|trustCompiler|nativeDecide", txt):
    print("ERROR: Forbidden axiom detected!", file=sys.stderr)
    sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", txt, re.S)
seen_names = [name for name, _ in entries]
if len(expected) != 65 or len(set(expected)) != 65:
    print(f"ERROR: Expected 65 unique #print axioms targets in check_axioms.lean, found {len(expected)}", file=sys.stderr)
    sys.exit(1)
if len(seen_names) != len(set(seen_names)) or set(seen_names) != set(expected):
    missing = sorted(set(expected) - set(seen_names))
    extra = sorted(set(seen_names) - set(expected))
    print(f"ERROR: Axiom audit target mismatch (seen={len(seen_names)}, missing={missing}, extra={extra})", file=sys.stderr)
    sys.exit(1)
for name, ax_str in entries:
    axs = [a.strip() for a in ax_str.split(",") if a.strip()]
    bad = [a for a in axs if a not in allowed]
    if bad:
        print(f"ERROR: Unexpected axioms on {name}: {bad}", file=sys.stderr)
        sys.exit(1)
PY
)
echo "PASS: All 65 flagship verifier + signer theorems depend ONLY on [propext, Classical.choice, Quot.sound]!"

echo "========================================================================="
echo " [4/4] 20/20 Live Planted Rust Source Fault Controls (10 Verifier + 10 Signer/Host)"
echo "========================================================================="
REPO_DIR="$REPO_DIR" AENEAS_ROOT="$AENEAS_ROOT" LEAN_BIN="$LEAN_BIN" \
  "$LEAN_DIR/run_flagship_controls.sh"

echo "========================================================================="
echo " ALL FLAGSHIP VERIFICATION GATES PASSED 100% (VERIFIER + SIGNER: CHARON/AENEAS + LEAN4 + LEANCHECKER + CONTROLS)!"
echo "========================================================================="
