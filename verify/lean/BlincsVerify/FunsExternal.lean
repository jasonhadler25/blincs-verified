/-
  BlincsVerify/FunsExternal.lean — Universally quantified backend hooks for
  `blincs_verify_kernels::servil::{Blake3ServilBackend, ServilStreamHasher}`.

  Zero custom axioms and zero `opaque` declarations: top-level `VerifyingKey::verify`,
  `Verifier`, `verify_batch_flat`, and `verify_quorum_flat` are proved for EVERY
  `ServilVerifyHost` satisfying `VerifyBackendSound` / `StreamHasherSound`.
-/
import Aeneas
import BlincsVerify.Types
open Aeneas Aeneas.Std Result ControlFlow Error
open blincs_verify

class ServilVerifyHost where
  thash16_in16 : Array Std.U8 32#usize → Array Std.U8 16#usize → Std.U64 → Result (Array Std.U8 16#usize)
  thash16_in32 : Array Std.U8 32#usize → Array Std.U8 32#usize → Std.U64 → Result (Array Std.U8 16#usize)
  thash16_in48 : Array Std.U8 32#usize → Array Std.U8 48#usize → Std.U64 → Result (Array Std.U8 16#usize)
  thash16_in64 : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U64 → Result (Array Std.U8 16#usize)
  thash32_in60 : Array Std.U8 32#usize → Array Std.U8 60#usize → Std.U64 → Result (Array Std.U8 32#usize)
  thash32_in64 : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U64 → Result (Array Std.U8 32#usize)
  vk_commit_24 : Array Std.U8 32#usize → Array Std.U8 16#usize → Array Std.U8 4#usize → Result (Array Std.U8 24#usize)
  ct_eq_24 : Array Std.U8 24#usize → Array Std.U8 24#usize → Result Bool
  thash16_in16_x11 : Array Std.U8 32#usize → Array (Array Std.U8 16#usize) 11#usize → Array Std.U64 11#usize → Result (Array (Array Std.U8 16#usize) 11#usize)
  thash16_in32_x11 : Array Std.U8 32#usize → Array (Array Std.U8 32#usize) 11#usize → Array Std.U64 11#usize → Result (Array (Array Std.U8 16#usize) 11#usize)
  thash16_in16_x22 : Array Std.U8 32#usize → Array (Array Std.U8 16#usize) 22#usize → Array Std.U64 22#usize → Result (Array (Array Std.U8 16#usize) 22#usize)
  thash16_in16_x23 : Array Std.U8 32#usize → Array (Array Std.U8 16#usize) 23#usize → Array Std.U64 23#usize → Result (Array (Array Std.U8 16#usize) 23#usize)
  thash16_quad64_x16 : Array Std.U8 32#usize → Array (Array Std.U8 16#usize) 64#usize → Array Std.U64 16#usize → Result (Array (Array Std.U8 16#usize) 16#usize)
  thash16_quad16_x4 : Array Std.U8 32#usize → Array (Array Std.U8 16#usize) 16#usize → Array Std.U64 4#usize → Result (Array (Array Std.U8 16#usize) 4#usize)
  hash_d_msg_framed : Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 32#usize)
  stream_new_keyed : Array Std.U8 32#usize → Result blincs_verify_kernels.servil.ServilStreamHasher
  stream_update : blincs_verify_kernels.servil.ServilStreamHasher → Slice Std.U8 → Result blincs_verify_kernels.servil.ServilStreamHasher
  stream_finalize : blincs_verify_kernels.servil.ServilStreamHasher → Result (Array Std.U8 32#usize)

section
set_option linter.concreteInstances false
variable [host : ServilVerifyHost]

namespace blincs_verify

abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16 := host.thash16_in16
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32 := host.thash16_in32
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in48 := host.thash16_in48
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in64 := host.thash16_in64
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash32_in60 := host.thash32_in60
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash32_in64 := host.thash32_in64
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24 := host.vk_commit_24
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.ct_eq_24 := host.ct_eq_24
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x11 := host.thash16_in16_x11
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32_x11 := host.thash16_in32_x11
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x22 := host.thash16_in16_x22
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x23 := host.thash16_in16_x23
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad64_x16 := host.thash16_quad64_x16
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad16_x4 := host.thash16_quad16_x4
abbrev blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_d_msg_framed := host.hash_d_msg_framed

abbrev blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.new_keyed := host.stream_new_keyed
abbrev blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.update := host.stream_update
abbrev blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.finalize := host.stream_finalize

end blincs_verify
end
