#!/usr/bin/env bash
# Live Charon + Aeneas extraction of the actual flagship `VerifyingKey::verify()`
# directly from `crates/blincs-verify` (default `#![no_std]` build, zero `pure-rust` fallback),
# keeping `blincs_verify_kernels::servil` abstract across `VerifyBackend` / `StreamHasher`.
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

WORK="$(mktemp -d "${TMPDIR:-$HOME/tmp}/blincs_flagship_extract_XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

echo "=== [1/2] Charon extraction of blincs_verify::VerifyingKey::verify (default no_std, opaque servil) ==="
(
  cd "$REPO_DIR"
  CARGO_HOME="${HOME}/.cargo" "$CHARON" cargo --preset=aeneas \
    --include "blincs_verify_kernels" \
    --opaque "blincs_verify_kernels::servil" \
    --start-from "blincs_verify::VerifyingKey::verify" \
    --start-from "blincs_verify::VerifyingKey::verifier" \
    --start-from "blincs_verify::Verifier::update" \
    --start-from "blincs_verify::Verifier::verify" \
    --start-from "blincs_verify::verified_path::verify_with_backend" \
    --start-from "blincs_verify::verified_path::verify_parsed_from_d_msg_with" \
    --start-from "blincs_verify::verified_path::VerifierState::new_with" \
    --start-from "blincs_verify::verified_path::VerifierState::update" \
    --start-from "blincs_verify::verified_path::VerifierState::verify_with" \
    --start-from "blincs_verify::coding::wots_mt_unrank" \
    --start-from "blincs_verify::coding::encode_base32_24" \
    --start-from "blincs_verify::coding::decode_base32_24_bytes" \
    --start-from "blincs_verify::quorum::Threshold::required_weight" \
    --start-from "blincs_verify::quorum::Threshold::meets" \
    --start-from "blincs_verify::quorum::Threshold::can_reach" \
    --start-from "blincs_verify::quorum::verify_quorum_flat" \
    --start-from "blincs_verify::quorum::verify_quorum_flat_with" \
    --start-from "blincs_verify::quorum::verify_batch_flat" \
    --start-from "blincs_verify::quorum::verify_batch_flat_with" \
    --start-from "blincs_verify::shape::Shape::from_bytes" \
    --start-from "blincs_verify::shape::t_wots_prf" \
    --start-from "blincs_verify::shape::t_fors_prf" \
    --start-from "blincs_verify::shape::t_fors_node" \
    --start-from "blincs_verify::shape::t_kdf" \
    --dest-file "$WORK/blincs_verify.llbc" \
    -- -p blincs-verify --no-default-features --offline
)

echo "=== [2/2] Aeneas Lean translation -> $OUT_DIR/BlincsVerify/{Types,Funs}.lean ==="
mkdir -p "$WORK/out" "$OUT_DIR/BlincsVerify"
"$AENEAS" -backend lean -use-lean-modules false -split-files -dest "$WORK/out" "$WORK/blincs_verify.llbc"

cp "$WORK/out/Types.lean" "$OUT_DIR/BlincsVerify/Types.lean"
python3 - "$WORK/out/Funs.lean" "$OUT_DIR/BlincsVerify/Funs.lean" "$OUT_DIR/BlincsVerify/Types.lean" <<'PY'
import re, sys
src_funs, dst_funs, dst_types = sys.argv[1], sys.argv[2], sys.argv[3]
txt = open(src_funs, encoding="utf-8").read()
needle = "namespace blincs_verify\n"
if txt.count(needle) != 1:
    print(f"ERROR: expected 1 {needle!r} in {src_funs}, found {txt.count(needle)}", file=sys.stderr)
    sys.exit(1)
out = txt.replace(
    needle,
    "set_option linter.concreteInstances false\n" + needle + "\nvariable [ServilVerifyHost]\n",
    1,
)
open(dst_funs, "w", encoding="utf-8").write(out)

for p in (dst_types, dst_funs):
    t = open(p, encoding="utf-8").read()
    axioms = re.findall(r"(?m)^axiom\s+.*$", t)
    defs = re.findall(r"(?m)^def\s+", t)
    print(f"Extracted {p}: {len(defs)} defs, {len(axioms)} axioms")
    for a in axioms:
        print("  AXIOM:", a)
    if "blake3_servil_core" in t:
        print(f"WARNING: blake3_servil_core appeared in {p}!", file=sys.stderr)
        sys.exit(1)
    if axioms:
        sys.exit(1)
print("PASS: 0 axioms, 0 blake3_servil_core references!")
PY
