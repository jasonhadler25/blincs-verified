/-
  BlincsVerify/TypesExternal.lean — Zero-axiom external type carriers for
  `blincs_verify_kernels::servil` (`Blake3ServilBackend`, `ServilStreamHasher`).

  Runtime behavior is universally quantified via `ServilVerifyHost` in `FunsExternal.lean`.
-/
import Aeneas
open Aeneas Aeneas.Std Result ControlFlow Error

/-- Rust zero-sized marker struct `blincs_verify_kernels::servil::Blake3ServilBackend`. -/
structure blincs_verify_kernels.servil.Blake3ServilBackend where

/-- Abstract carrier state for `blincs_verify_kernels::servil::ServilStreamHasher`.
    The actual transitions (`new_keyed`, `update`, `finalize`) are universally quantified
    through `ServilVerifyHost` in `BlincsVerify/FunsExternal.lean`. -/
structure blincs_verify_kernels.servil.ServilStreamHasher where
  key : List UInt8
  absorbed : List UInt8
