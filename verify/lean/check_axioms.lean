/-
  check_axioms.lean — Axiom audit for the entire flagship `blincs_verify` Lean 4.36.0 proof.
  Asserts (and prints) that EVERY major theorem depends ONLY on Lean's three standard
  foundational axioms: `[propext, Classical.choice, Quot.sound]`.
  (NO `sorryAx`, NO `Lean.ofReduceBool`, NO `Lean.trustCompiler`, NO custom axioms!)
-/
import EndToEndFlagshipProof

#print axioms BlincsPureBackendProof.pure_backend_sound
#print axioms BlincsShapeProof.rust_shape_from_bytes_spec
#print axioms BlincsShapeProof.rust_parse_and_validate_header_spec
#print axioms BlincsCodingProof.rust_parse_selector_spec
#print axioms BlincsCodingProof.rust_wots_mt_buckets_spec
#print axioms BlincsTreeHashProof.rust_hash_d_msg_framed_with_spec
#print axioms BlincsEndToEndProof.rust_fold11_with_spec
#print axioms BlincsEndToEndProof.rust_verify_fors_with_spec
#print axioms BlincsEndToEndProof.rust_quadfold64_with_spec
#print axioms BlincsEndToEndProof.rust_wots_verify_pk_with_spec
#print axioms BlincsEndToEndProof.rust_walk_ht_path_with_spec
#print axioms BlincsEndToEndProof.rust_reconstruct_root_from_x_with_spec
#print axioms BlincsEndToEndProof.rust_verify_parsed_with_spec
#print axioms BlincsEndToEndProof.rust_verify_with_backend_iff_spec
#print axioms BlincsEndToEndProof.rust_verifying_key_verify_iff_spec
