#!/usr/bin/env bash
# Live Charon + Aeneas extraction of the actual flagship `VerifyingKey::verify()`
# directly from `crates/blincs-verify` (`--no-default-features --features pure-rust`).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="${REPO_DIR:-$(cd "$SCRIPT_DIR/../.." && pwd)}"
OUT_DIR="${OUT_DIR:-$SCRIPT_DIR}"

CHARON="${CHARON:-$(command -v charon || true)}"
AENEAS="${AENEAS:-$(command -v aeneas || true)}"
if [[ -z "$CHARON" || -z "$AENEAS" ]]; then
  echo "ERROR: CHARON and AENEAS must be on PATH or set via env." >&2
  exit 2
fi

WORK="$(mktemp -d "${TMPDIR:-/tmp}/blincs_flagship_extract_XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

echo "=== [1/2] Charon extraction of blincs_verify::VerifyingKey::verify (--no-default-features --features pure-rust) ==="
(
  cd "$REPO_DIR"
  CARGO_HOME="${HOME}/.cargo" "$CHARON" cargo --preset=aeneas \
    --include "blincs_verify_kernels" \
    --start-from "blincs_verify::VerifyingKey::verify" \
    --start-from "blincs_verify::verified_path::verify_with_backend" \
    --start-from "blincs_verify::coding::wots_mt_unrank" \
    --start-from "blincs_verify::shape::t_wots_prf" \
    --start-from "blincs_verify::shape::t_fors_prf" \
    --start-from "blincs_verify::shape::t_fors_node" \
    --start-from "blincs_verify::shape::t_kdf" \
    --dest-file "$WORK/blincs_verify.llbc" \
    -- -p blincs-verify --no-default-features --features pure-rust --offline
)

echo "=== [2/2] Aeneas Lean translation -> $OUT_DIR/BlincsFlagshipVerify.lean ==="
mkdir -p "$OUT_DIR"
"$AENEAS" -backend lean -use-lean-modules false -dest "$OUT_DIR" "$WORK/blincs_verify.llbc"
if [[ -f "$OUT_DIR/BlincsVerify.lean" ]]; then
  mv "$OUT_DIR/BlincsVerify.lean" "$OUT_DIR/BlincsFlagshipVerify.lean"
fi

python3 - "$OUT_DIR/BlincsFlagshipVerify.lean" <<'PY'
import re, sys
p = sys.argv[1]
txt = open(p, encoding="utf-8").read()
axioms = re.findall(r"(?m)^axiom\s+.*$", txt)
defs = re.findall(r"(?m)^def\s+", txt)
print(f"Extracted {p}: {len(defs)} defs, {len(axioms)} axioms")
for a in axioms:
    print("  AXIOM:", a)
if "blake3_servil_core" in txt:
    print("WARNING: blake3_servil_core appeared in extracted Lean!", file=sys.stderr)
    sys.exit(1)
if axioms:
    sys.exit(1)
print("PASS: 0 axioms, 0 blake3_servil_core references!")
PY
