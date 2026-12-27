#!/usr/bin/env bash
# Live Charon + Aeneas extraction of the `#![no_std]` zero-alloc BLINCS signer
# (`CompactSigningKey::from_seed`, `from_seed_and_cache`, `cache_bytes`, `sign_into`,
# plus `VerifyingKey::verify`) from root `blincs` (default `#![no_std]` build, zero `pure-rust`),
# keeping `blincs_verify_kernels::servil` abstract across `SignBackend` / `VerifyBackend`.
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

WORK="$(mktemp -d "${TMPDIR:-$HOME/tmp}/blincs_signer_extract_XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

echo "=== [1/2] Charon extraction of blincs::CompactSigningKey (default no_std, opaque servil) ==="
(
  cd "$REPO_DIR"
  CARGO_HOME="${HOME}/.cargo" "$CHARON" cargo --preset=aeneas \
    --include "blincs_verify" \
    --include "blincs_verify_kernels" \
    --opaque "blincs_verify_kernels::servil" \
    --opaque "core::hint::black_box" \
    --start-from "blincs::compact::CompactSigningKey::from_seed" \
    --start-from "blincs::compact::CompactSigningKey::from_seed_with" \
    --start-from "blincs::compact::CompactSigningKey::from_seed_and_cache" \
    --start-from "blincs::compact::CompactSigningKey::from_seed_and_cache_with" \
    --start-from "blincs::compact::CompactSigningKey::verifying_key" \
    --start-from "blincs::compact::CompactSigningKey::cache_bytes" \
    --start-from "blincs::compact::CompactSigningKey::sign_into" \
    --start-from "blincs::compact::CompactSigningKey::sign_into_with" \
    --start-from "blincs::compact::CompactSigningKey::start_stream_sign_with" \
    --start-from "blincs::compact::CompactSigningKey::stream_sign_pass2_with" \
    --start-from "blincs::compact::CompactSigningKey::finish_stream_sign_into_with" \
    --start-from "blincs::compact::CompactSigningKey::assemble_once_with" \
    --start-from "blincs::params::SecretKey::derive_with" \
    --start-from "blincs::params::SecretKey::derive_salt_slice_with" \
    --start-from "blincs::params::ct_eq_bytes" \
    --start-from "blincs::params::validate_host_shape" \
    --start-from "blincs::finalize_and_verify_sig_with" \
    --start-from "blincs::content::prepare_sign_slice_with" \
    --start-from "blincs::content::StreamSignPass1::new_with" \
    --start-from "blincs::content::StreamSignPass1::update" \
    --start-from "blincs::content::StreamSignPass1::into_pass2" \
    --start-from "blincs::content::StreamSignPass2::update" \
    --start-from "blincs::content::StreamSignPass2::finalize" \
    --start-from "blincs::few_time::fors_sign_compact_with" \
    --start-from "blincs::one_time::wots_pk_single_with" \
    --start-from "blincs::one_time::wots_sign_capture_with" \
    --dest-file "$WORK/blincs_signer.llbc" \
    -- -p blincs --no-default-features --offline
)

echo "=== [2/2] Aeneas Lean translation -> $OUT_DIR/BlincsSigner/{Types,Funs}.lean ==="
mkdir -p "$WORK/out" "$OUT_DIR/BlincsSigner"
"$AENEAS" -backend lean -use-lean-modules false -split-files -dest "$WORK/out" "$WORK/blincs_signer.llbc"

cp "$WORK/out/Types.lean" "$OUT_DIR/BlincsSigner/Types.lean"
python3 - "$WORK/out/Funs.lean" "$OUT_DIR/BlincsSigner/Funs.lean" "$OUT_DIR/BlincsSigner/Types.lean" <<'PY'
import re, sys
src_funs, dst_funs, dst_types = sys.argv[1], sys.argv[2], sys.argv[3]
txt = open(src_funs, encoding="utf-8").read()
needle = "namespace blincs\n"
if txt.count(needle) != 1:
    print(f"ERROR: expected 1 {needle!r} in {src_funs}, found {txt.count(needle)}", file=sys.stderr)
    sys.exit(1)
out = txt.replace(
    needle,
    "set_option linter.concreteInstances false\n" + needle + "\nvariable [ServilSignHost]\n",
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
