/-
  Base32Proof.lean — End-to-end Lean 4.36.0 formal verification of the canonical 39-character
  lowercase unpadded RFC 4648 Base32 codec for 24-byte BLINCS verifying keys:
    - `coding.encode_base32_24`
    - `coding.decode_base32_24_bytes`

  Main theorems (strictly `[propext, Classical.choice, Quot.sound]`):
    1. `rust_encode_base32_24_spec`: encodes any 24-byte key into 39 canonical lowercase Base32
       ASCII bytes whose big-endian base-32 value equals `bytesToNatBE key * 8` (exact 3 zero pad bits).
    2. `rust_decode_base32_24_bytes_spec`: accepts a byte slice iff its length is 39, every byte is
       in `a-z` / `2-7`, and the 3 trailing padding bits are 0; returns the unique 24-byte key.
    3. `rust_base32_roundtrip`: `decode_base32_24_bytes (encode_base32_24 vk) = some vk` for all `vk`.
    4. `rust_base32_canonical_iff`: `decode_base32_24_bytes raw = some vk ↔ raw = encode_base32_24 vk`
       (non-malleability: rejects uppercase, invalid symbols, wrong lengths, and non-zero pad bits).
-/
import Aeneas
import BlincsFlagshipVerify
import BackendContract

open Aeneas Aeneas.Std Result
open blincs_verify
open BlincsFlagshipProof

namespace BlincsBase32Proof

-- ========================================================================== --
-- 1. Pure Mathematical Base32 Digit Codec & Big-Endian Bitstream Value       --
-- ========================================================================== --

def b32EncodeDigitSpec (d : Nat) : UInt8 :=
  if d < 26 then UInt8.ofNat (97 + d) else UInt8.ofNat (50 + (d - 26))

def b32DecodeDigitSpec (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 97 ≤ n ∧ n ≤ 122 then some (n - 97)
  else if 50 ≤ n ∧ n ≤ 55 then some (n - 50 + 26)
  else none

def bytesToNatBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

def digitsToNatBE (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 32 + d) 0

def isCanonicalBase32 (s : List UInt8) (vk : List UInt8) : Prop :=
  ∃ (_hl : s.length = 39) (_hvl : vk.length = 24) (ds : List Nat) (_hdl : ds.length = 39),
    (∀ k (hk : k < 39),
      ds[k]'(by omega) < 32 ∧
      s[k]'(by omega) = b32EncodeDigitSpec (ds[k]'(by omega))) ∧
    digitsToNatBE ds = bytesToNatBE vk * 8

private theorem uint8_ofNat_toNat_lt (n : Nat) (hn : n < 256) : (UInt8.ofNat n).toNat = n := by
  change (BitVec.ofNat 8 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn

theorem b32Decode_encode_digit (d : Nat) (hd : d < 32) :
    b32DecodeDigitSpec (b32EncodeDigitSpec d) = some d := by
  unfold b32DecodeDigitSpec b32EncodeDigitSpec
  by_cases h26 : d < 26
  · simp only [h26, ↓reduceIte]
    rw [uint8_ofNat_toNat_lt (97 + d) (by omega)]
    simp [show 97 ≤ 97 + d ∧ 97 + d ≤ 122 by omega]
  · simp only [h26, ↓reduceIte]
    rw [uint8_ofNat_toNat_lt (50 + (d - 26)) (by omega)]
    have hnot : ¬ (97 ≤ 50 + (d - 26) ∧ 50 + (d - 26) ≤ 122) := by omega
    have hyes : 50 ≤ 50 + (d - 26) ∧ 50 + (d - 26) ≤ 55 := by omega
    simp [hnot, hyes]; omega

theorem b32Decode_eq_some_iff (c : UInt8) (d : Nat) :
    b32DecodeDigitSpec c = some d ↔ d < 32 ∧ c = b32EncodeDigitSpec d := by
  constructor
  · intro h
    unfold b32DecodeDigitSpec at h
    by_cases h1 : 97 ≤ c.toNat ∧ c.toNat ≤ 122
    · simp only [h1, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨by omega, ?_⟩
      unfold b32EncodeDigitSpec
      simp only [show c.toNat - 97 < 26 by omega, ↓reduceIte]
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change c.toNat = (97 + (c.toNat - 97)) % 256
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : 50 ≤ c.toNat ∧ c.toNat ≤ 55
      · simp only [h2, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨by omega, ?_⟩
        unfold b32EncodeDigitSpec
        simp only [show ¬ (c.toNat - 50 + 26 < 26) by omega, ↓reduceIte]
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change c.toNat = (50 + (c.toNat - 50 + 26 - 26)) % 256
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [h2, ↓reduceIte] at h; cases h
  · rintro ⟨hd, rfl⟩
    exact b32Decode_encode_digit d hd

private theorem foldl_base_append (base : Nat) (f : α → Nat) (xs ys : List α) (init : Nat) :
    (xs ++ ys).foldl (fun acc x => acc * base + f x) init =
      ys.foldl (fun acc x => acc * base + f x) (xs.foldl (fun acc x => acc * base + f x) init) :=
  List.foldl_append

private theorem foldl_base_snoc (base : Nat) (f : α → Nat) (xs : List α) (y : α) (init : Nat) :
    (xs ++ [y]).foldl (fun acc x => acc * base + f x) init =
      xs.foldl (fun acc x => acc * base + f x) init * base + f y := by
  rw [List.foldl_append]; rfl

private theorem foldl_base_shift (base : Nat) (f : α → Nat) (xs : List α) (a : Nat) :
    xs.foldl (fun acc x => acc * base + f x) a =
      a * base ^ xs.length + xs.foldl (fun acc x => acc * base + f x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (a * base + f x), ih (f x), Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc]

private theorem bytesToNatBE_snoc (xs : List UInt8) (b : UInt8) :
    bytesToNatBE (xs ++ [b]) = bytesToNatBE xs * 256 + b.toNat :=
  foldl_base_snoc 256 UInt8.toNat xs b 0

private theorem digitsToNatBE_snoc (xs : List Nat) (d : Nat) :
    digitsToNatBE (xs ++ [d]) = digitsToNatBE xs * 32 + d :=
  foldl_base_snoc 32 id xs d 0

private theorem bytesToNatBE_inj : ∀ {xs ys : List UInt8},
    xs.length = ys.length → bytesToNatBE xs = bytesToNatBE ys → xs = ys := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro ys hlen _
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton xs x ih =>
    intro ys hlen heq
    cases ys using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton ys y =>
      simp only [List.length_append, List.length_singleton] at hlen
      rw [bytesToNatBE_snoc, bytesToNatBE_snoc] at heq
      have hx : x.toNat < 256 := x.toBitVec.isLt
      have hy : y.toNat < 256 := y.toBitVec.isLt
      have hpre : bytesToNatBE xs = bytesToNatBE ys := by omega
      have hlast : x.toNat = y.toNat := by omega
      have hxy : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hlast)
      rw [ih (by omega) hpre, hxy]

private theorem digitsToNatBE_inj : ∀ {xs ys : List Nat},
    xs.length = ys.length →
    (∀ x ∈ xs, x < 32) → (∀ y ∈ ys, y < 32) →
    digitsToNatBE xs = digitsToNatBE ys → xs = ys := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro ys hlen _ _ _
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton xs x ih =>
    intro ys hlen hxb hyb heq
    cases ys using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton ys y =>
      simp only [List.length_append, List.length_singleton] at hlen
      rw [digitsToNatBE_snoc, digitsToNatBE_snoc] at heq
      have hx : x < 32 := hxb x (by simp)
      have hy : y < 32 := hyb y (by simp)
      have hpre : digitsToNatBE xs = digitsToNatBE ys := by omega
      have hlast : x = y := by omega
      rw [ih (by omega) (fun z hz => hxb z (by simp [hz])) (fun z hz => hyb z (by simp [hz])) hpre, hlast]

theorem isCanonicalBase32_unique_s {s1 s2 vk : List UInt8}
    (h1 : isCanonicalBase32 s1 vk) (h2 : isCanonicalBase32 s2 vk) : s1 = s2 := by
  rcases h1 with ⟨hl1, _, ds1, hdl1, hd1, hv1⟩
  rcases h2 with ⟨hl2, _, ds2, hdl2, hd2, hv2⟩
  have hds : ds1 = ds2 := digitsToNatBE_inj (by omega)
    (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact (hd1 k (by omega)).1)
    (fun y hy => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact (hd2 k (by omega)).1)
    (hv1.trans hv2.symm)
  subst hds
  apply List.ext_getElem (by omega)
  intro k hk1 _
  have h1k := (hd1 k (by omega)).2
  have h2k := (hd2 k (by omega)).2
  exact h1k.trans h2k.symm

theorem isCanonicalBase32_unique_vk {s vk1 vk2 : List UInt8}
    (h1 : isCanonicalBase32 s vk1) (h2 : isCanonicalBase32 s vk2) : vk1 = vk2 := by
  rcases h1 with ⟨_, hvl1, ds1, hdl1, hd1, hv1⟩
  rcases h2 with ⟨_, hvl2, ds2, hdl2, hd2, hv2⟩
  have hds : ds1 = ds2 := by
    apply List.ext_getElem (by omega)
    intro k hk1 _
    have hs1 := (hd1 k (by omega)).2
    have hs2 := (hd2 k (by omega)).2
    have heq : b32EncodeDigitSpec (ds1[k]'hk1) = b32EncodeDigitSpec (ds2[k]'(by omega)) := hs1.symm.trans hs2
    have hdec := congrArg b32DecodeDigitSpec heq
    rw [b32Decode_encode_digit _ (hd1 k (by omega)).1, b32Decode_encode_digit _ (hd2 k (by omega)).1] at hdec
    exact Option.some.inj hdec
  subst hds
  exact bytesToNatBE_inj (by omega) (by omega)

-- ========================================================================== --
-- 2. Rust Digit Codec Helpers (`b32_encode_digit`, `b32_decode_digit`)       --
-- ========================================================================== --

@[step]
theorem rust_b32_encode_digit_spec (d : Std.U32) (hd : d.val < 32) :
    coding.b32_encode_digit d ⦃ c => u8ToUInt8 c = b32EncodeDigitSpec d.val ⦄ := by
  unfold coding.b32_encode_digit b32EncodeDigitSpec
  have hdv_bv : d.bv.toNat = d.val := rfl
  by_cases h26 : d < 26#u32
  · simp only [h26, ↓reduceIte]; have hdv : d.val < 26 := h26
    step as ⟨i, hi⟩; step as ⟨r, hr⟩
    have hi_val : i.val = d.val := by
      rw [hi]; change (BitVec.setWidth 8 d.bv).toNat = d.val
      rw [BitVec.toNat_setWidth, hdv_bv]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hdv, ↓reduceIte]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change r.val = (97 + d.val) % 256
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h26, ↓reduceIte]; have hdv : 26 ≤ d.val := by have : ¬ (d.val < 26) := h26; omega
    step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨r, hr⟩
    have hiv_bv : i.bv.toNat = i.val := rfl
    have hi1_val : i1.val = d.val - 26 := by
      rw [hi1]; change (BitVec.setWidth 8 i.bv).toNat = d.val - 26
      rw [BitVec.toNat_setWidth, hiv_bv, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [show ¬ (d.val < 26) by omega, ↓reduceIte]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change r.val = (50 + (d.val - 26)) % 256
    rw [Nat.mod_eq_of_lt (by omega)]; omega

@[step]
theorem rust_b32_decode_digit_spec (ch : Std.U8) :
    coding.b32_decode_digit ch ⦃ o =>
      match o with
      | none => b32DecodeDigitSpec (u8ToUInt8 ch) = none
      | some v => v.val < 32 ∧ b32DecodeDigitSpec (u8ToUInt8 ch) = some v.val ⦄ := by
  unfold coding.b32_decode_digit b32DecodeDigitSpec
  have hcv : (u8ToUInt8 ch).toNat = ch.val := rfl
  by_cases h97 : ch >= 97#u8
  · simp only [h97, ↓reduceIte]; have h97v : 97 ≤ ch.val := h97
    by_cases h122 : ch <= 122#u8
    · simp only [h122, ↓reduceIte]; have h122v : ch.val ≤ 122 := h122
      step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
      have hiv_bv : i.bv.toNat = i.val := rfl
      have hi1v : i1.val = ch.val - 97 := by
        rw [hi1]; change (BitVec.setWidth 32 i.bv).toNat = ch.val - 97
        rw [BitVec.toNat_setWidth, hiv_bv, Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨by omega, ?_⟩
      simp [hcv, show 97 ≤ ch.val ∧ ch.val ≤ 122 by omega, hi1v]
    · simp only [h122, ↓reduceIte]; have hgt : 122 < ch.val := by have : ¬ (ch.val ≤ 122) := h122; omega
      have h50 : ch >= 50#u8 := by show 50 ≤ ch.val; omega
      have hnot55 : ¬ (ch <= 55#u8) := by intro h; have : ch.val ≤ 55 := h; omega
      simp only [h50, hnot55, ↓reduceIte]; apply wp_ok
      simp [hcv, show ¬ (97 ≤ ch.val ∧ ch.val ≤ 122) by omega, show ¬ (50 ≤ ch.val ∧ ch.val ≤ 55) by omega]
  · simp only [h97, ↓reduceIte]; have hlt97 : ch.val < 97 := by have : ¬ (97 ≤ ch.val) := h97; omega
    by_cases h50 : ch >= 50#u8
    · simp only [h50, ↓reduceIte]; have h50v : 50 ≤ ch.val := h50
      by_cases h55 : ch <= 55#u8
      · simp only [h55, ↓reduceIte]; have h55v : ch.val ≤ 55 := h55
        step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩
        have hiv_bv : i.bv.toNat = i.val := rfl
        have hi1v : i1.val = ch.val - 50 := by
          rw [hi1]; change (BitVec.setWidth 32 i.bv).toNat = ch.val - 50
          rw [BitVec.toNat_setWidth, hiv_bv, Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨by omega, ?_⟩
        simp [hcv, show ¬ (97 ≤ ch.val ∧ ch.val ≤ 122) by omega, show 50 ≤ ch.val ∧ ch.val ≤ 55 by omega]
        omega
      · simp only [h55, ↓reduceIte]; apply wp_ok
        have hgt55 : 55 < ch.val := by have : ¬ (ch.val ≤ 55) := h55; omega
        simp [hcv, show ¬ (97 ≤ ch.val ∧ ch.val ≤ 122) by omega, show ¬ (50 ≤ ch.val ∧ ch.val ≤ 55) by omega]
    · simp only [h50, ↓reduceIte]; apply wp_ok
      have hlt50 : ch.val < 50 := by have : ¬ (50 ≤ ch.val) := h50; omega
      simp [hcv, show ¬ (97 ≤ ch.val ∧ ch.val ≤ 122) by omega, show ¬ (50 ≤ ch.val ∧ ch.val ≤ 55) by omega]

-- ========================================================================== --
-- 3. Bit-Buffer Arithmetic Helpers                                           --
-- ========================================================================== --

private theorem nat_or_add_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or]
  by_cases hj : j < k
  · have ha : (a * 2 ^ k).testBit j = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬ (k ≤ j) by omega]
    have hsum : (a * 2 ^ k + b).testBit j = b.testBit j := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hd : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hm : (a * 2 ^ k + b) / 2 ^ j = a * 2 ^ (k - j) + b / 2 ^ j := by
        have hre : a * 2 ^ k = 2 ^ j * (a * 2 ^ (k - j)) := by
          rw [hd, Nat.mul_comm (2 ^ j) (2 ^ (k - j)), ← Nat.mul_assoc, Nat.mul_comm (a * 2 ^ (k - j)) (2 ^ j)]
        rw [hre, Nat.mul_add_div (Nat.two_pow_pos j)]
      have heven : 2 ∣ 2 ^ (k - j) := by
        obtain ⟨m, hm'⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
        rw [hm', Nat.pow_succ]; exact ⟨2 ^ m, Nat.mul_comm _ _⟩
      obtain ⟨c, hc⟩ := heven
      rw [hm, hc]
      have hmod2 : (a * (2 * c) + b / 2 ^ j) % 2 = (b / 2 ^ j) % 2 := by
        have : a * (2 * c) = 2 * (a * c) := by rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
        rw [this]; omega
      rw [hmod2]
    rw [ha, Bool.false_or, hsum]
  · have hb0 : b.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    have hsum : (a * 2 ^ k + b).testBit j = (a * 2 ^ k).testBit j := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hd : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [hd, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ k),
          Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_div_right a (Nat.two_pow_pos k)]
    rw [hb0, Bool.or_false, hsum]

private theorem u32_shl_or_mod (buf v : Std.U32) (s k : Nat) (hs : s < 32) (hk : k + s ≤ 32) (hv : v.val < 2 ^ s) :
    ((buf.bv <<< s) ||| v.bv).toNat % 2 ^ (k + s) = (buf.val % 2 ^ k) * 2 ^ s + v.val := by
  have hshl : (buf.bv <<< s).toNat = (buf.val * 2 ^ s) % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl
  have hdiv : 2 ^ (k + s) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hlt32 : (buf.val % 2 ^ k) * 2 ^ s + v.val < 2 ^ (k + s) := by
    have h1 : buf.val % 2 ^ k + 1 ≤ 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have h2 : (buf.val % 2 ^ k + 1) * 2 ^ s ≤ 2 ^ k * 2 ^ s := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h2; omega
  have hq : (buf.val * 2 ^ s) % 2 ^ 32 = ((buf.val * 2 ^ s) % 2 ^ 32 / 2 ^ s) * 2 ^ s := by
    have hds : 2 ^ s ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    have hmod0 : ((buf.val * 2 ^ s) % 2 ^ 32) % 2 ^ s = 0 := by
      rw [Nat.mod_mod_of_dvd _ hds, Nat.mul_mod_left]
    have := Nat.div_add_mod ((buf.val * 2 ^ s) % 2 ^ 32) (2 ^ s)
    rw [hmod0, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  rw [BitVec.toNat_or, hshl, hq, show v.bv.toNat = v.val from rfl, nat_or_add_lt hv, ← hq]
  have hcongr : ((buf.val * 2 ^ s) % 2 ^ 32 + v.val) % 2 ^ (k + s) = (buf.val * 2 ^ s + v.val) % 2 ^ (k + s) := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdiv, ← Nat.add_mod]
  rw [hcongr]
  have hsplit : buf.val * 2 ^ s = (buf.val / 2 ^ k) * 2 ^ (k + s) + (buf.val % 2 ^ k) * 2 ^ s := by
    have := Nat.div_add_mod buf.val (2 ^ k)
    calc buf.val * 2 ^ s = (2 ^ k * (buf.val / 2 ^ k) + buf.val % 2 ^ k) * 2 ^ s := by rw [this]
      _ = (buf.val / 2 ^ k) * (2 ^ k * 2 ^ s) + (buf.val % 2 ^ k) * 2 ^ s := by
        rw [Nat.add_mul, Nat.mul_comm (2 ^ k) (buf.val / 2 ^ k), Nat.mul_assoc]
      _ = (buf.val / 2 ^ k) * 2 ^ (k + s) + (buf.val % 2 ^ k) * 2 ^ s := by rw [Nat.pow_add]
  rw [hsplit, Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt32]

private theorem extract_top_bits (x m b : Nat) :
    ((x / 2 ^ b) % 2 ^ m) * 2 ^ b + (x % 2 ^ b) = x % 2 ^ (m + b) := by
  have h1 : x % 2 ^ (m + b) / 2 ^ b = (x / 2 ^ b) % 2 ^ m := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ m) (2 ^ b), Nat.mod_mul_right_div_self]
  have h2 : (x % 2 ^ (m + b)) % 2 ^ b = x % 2 ^ b :=
    Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega))
  have h3 := Nat.div_add_mod (x % 2 ^ (m + b)) (2 ^ b)
  rw [h1, h2, Nat.mul_comm] at h3; exact h3

private theorem u32_and_mask_val (x : Std.U32) (m : Nat) (mask : Std.U32) (hmask : mask.val = 2 ^ m - 1) :
    (x &&& mask).val = x.val % 2 ^ m := by
  change (x.bv &&& mask.bv).toNat = x.bv.toNat % 2 ^ m
  rw [BitVec.toNat_and, show mask.bv.toNat = 2 ^ m - 1 from hmask, Nat.and_two_pow_sub_one_eq_mod]

-- ========================================================================== --
-- 4. Proof of `coding.encode_base32_24`                                      --
-- ========================================================================== --

theorem rust_encode_base32_24_spec (bytes : Array Std.U8 24#usize) :
    coding.encode_base32_24 bytes ⦃ out =>
      isCanonicalBase32 (bytesToList out) (bytesToList bytes) ⦄ := by
  unfold coding.encode_base32_24
  have hmax := usize_max_ge
  have hloop :
      coding.encode_base32_24_loop bytes (Array.repeat 39#usize 0#u8) 0#u32 0#u32 0#usize 0#usize ⦃ r =>
        let (out1, bit_buf, oi) := r
        oi.val = 38 ∧
        ∃ (ds : List Nat) (_hdlen : ds.length = 38),
          (∀ k (hk : k < 38),
            ds[k]'(by omega) < 32 ∧
            u8ToUInt8 (out1.val[k]'(by have h : out1.val.length = 39 := out1.property; omega)) =
              b32EncodeDigitSpec (ds[k]'(by omega))) ∧
          bytesToNatBE (bytesToList bytes) = digitsToNatBE ds * 4 + (bit_buf.val % 4) ⦄ := by
    unfold coding.encode_base32_24_loop
    apply loop.spec_decr_nat
      (inv := fun s =>
        let (out, bb, bl, oi, i) := s
        ∃ (_hi : i.val ≤ 24) (_hbl : bl.val < 5) (_hcnt : 8 * i.val = 5 * oi.val + bl.val)
          (ds : List Nat) (_hdlen : ds.length = oi.val),
          (∀ k (hk : k < oi.val),
            ds[k]'(by omega) < 32 ∧
            u8ToUInt8 (out.val[k]'(by have h : out.val.length = 39 := out.property; omega)) =
              b32EncodeDigitSpec (ds[k]'(by omega))) ∧
          bytesToNatBE ((bytesToList bytes).take i.val) =
            digitsToNatBE ds * 2 ^ bl.val + (bb.val % 2 ^ bl.val))
      (measure := fun s => 24 - s.2.2.2.2.val)
    · intro ⟨out, bb, bl, oi, i⟩ ⟨hi, hbl, hcnt, ds, hdlen, hds, hval⟩
      unfold coding.encode_base32_24_loop.body
      by_cases hlt : i < shape.VERIFYING_KEY_LEN
      · simp only [hlt, ↓reduceIte]
        have hiv : i.val < 24 := by simpa [shape.VERIFYING_KEY_LEN] using hlt
        step as ⟨shl8, _, hshl8_bv⟩
        step as ⟨b, hb⟩
        have hfrom : lift (core.convert.num.FromU32U8.from b) ⦃ bu32 => bu32.val = b.val ⦄ := by
          apply wp_ok; rfl
        step with hfrom as ⟨bu32, hbu32_val⟩
        step as ⟨bb1, _, hbb1_bv⟩
        step as ⟨bl1, hbl1⟩
        have hb256 : b.val < 256 := b.bv.isLt
        have hbb1_mod : bb1.val % 2 ^ (bl.val + 8) = (bb.val % 2 ^ bl.val) * 256 + b.val := by
          have hbv : bb1.bv = (bb.bv <<< 8) ||| bu32.bv :=
            hbb1_bv.trans (congrArg (· ||| bu32.bv) hshl8_bv)
          have h := u32_shl_or_mod bb bu32 8 bl.val (by decide) (by omega) (by omega)
          change bb1.bv.toNat % 2 ^ (bl.val + 8) = _
          rw [hbv, h, hbu32_val]; rfl
        have htake_i1 : (bytesToList bytes).take (i.val + 1) = (bytesToList bytes).take i.val ++ [u8ToUInt8 b] := by
          rw [List.take_succ_eq_append_getElem (by rw [bytesToList_len24]; exact hiv)]
          congr 2; unfold bytesToList; rw [List.getElem_map, hb]
        have hval_mid : bytesToNatBE ((bytesToList bytes).take (i.val + 1)) =
            digitsToNatBE ds * 2 ^ bl1.val + (bb1.val % 2 ^ bl1.val) := by
          rw [htake_i1, bytesToNatBE_snoc, hval, Nat.add_mul, Nat.mul_assoc,
              show 2 ^ bl.val * 256 = 2 ^ (bl.val + 8) by rw [Nat.pow_add],
              Nat.add_assoc, show (u8ToUInt8 b).toNat = b.val from rfl,
              ← hbb1_mod, show bl1.val = bl.val + 8 by omega]
        have hstep1 :
            (if bl1 >= 5#u32 then do
              let bl2 ← bl1 - 5#u32
              let i4 ← bb1 >>> bl2
              let i5 ← lift (i4 &&& 31#u32)
              let i6 ← coding.b32_encode_digit i5
              let a ← Array.update out oi i6
              let oi2 ← oi + 1#usize
              ok (a, bl2, oi2)
             else ok (out, bl1, oi)) ⦃ p =>
              let (out1, bl2, oi1) := p
              ∃ (_hbl2 : bl2.val < 10) (_hcnt1 : 8 * (i.val + 1) = 5 * oi1.val + bl2.val)
                (ds1 : List Nat) (_hd1len : ds1.length = oi1.val),
                (∀ k (hk : k < oi1.val),
                  ds1[k]'(by omega) < 32 ∧
                  u8ToUInt8 (out1.val[k]'(by have h : out1.val.length = 39 := out1.property; omega)) =
                    b32EncodeDigitSpec (ds1[k]'(by omega))) ∧
                bytesToNatBE ((bytesToList bytes).take (i.val + 1)) =
                  digitsToNatBE ds1 * 2 ^ bl2.val + (bb1.val % 2 ^ bl2.val) ⦄ := by
          have hge5 : bl1 >= 5#u32 := by show 5 ≤ bl1.val; omega
          simp only [hge5, ↓reduceIte]
          step as ⟨bl2, hbl2⟩
          step as ⟨shr1, hshr1, _⟩
          step as ⟨dig1, hdig1, _⟩
          have hdig1_val : dig1.val = (bb1.val / 2 ^ bl2.val) % 32 := by
            rw [hdig1, u32_and_mask_val shr1 5 31#u32 rfl, hshr1, Nat.shiftRight_eq_div_pow]; rfl
          step with rust_b32_encode_digit_spec dig1 (by omega) as ⟨ch1, hch1⟩
          step as ⟨out1, hout1⟩
          step as ⟨oi1, hoi1⟩
          refine ⟨by omega, by omega, ds ++ [dig1.val], by simp [hdlen, hoi1], ?_, ?_⟩
          · intro k hk
            by_cases hkeq : k = oi.val
            · subst hkeq
              have hgk : (ds ++ [dig1.val])[oi.val]'(by simp [hdlen]) = dig1.val := by simp [hdlen]
              rw [hgk]; refine ⟨by omega, ?_⟩
              rw [hout1, array_set_get_self, hch1]
            · rw [List.getElem_append_left (by omega), hout1, array_set_get_ne _ _ _ _ _ (by omega)]
              exact hds k (by omega)
          · rw [hval_mid, digitsToNatBE_snoc, Nat.add_mul, Nat.mul_assoc,
                show 32 * 2 ^ bl2.val = 2 ^ bl1.val by rw [show bl1.val = 5 + bl2.val by omega, Nat.pow_add],
                Nat.add_assoc, hdig1_val, show (32 : Nat) = 2 ^ 5 from rfl,
                extract_top_bits bb1.val 5 bl2.val, show 5 + bl2.val = bl1.val by omega]
        step with hstep1 as ⟨out1, bl2, oi1, hr1⟩
        rcases hr1 with ⟨hbl2_lt, hcnt1, ds1, hd1len, hds1, hval1⟩
        have hstep2 :
            (if bl2 >= 5#u32 then do
              let bl3 ← bl2 - 5#u32
              let i4 ← bb1 >>> bl3
              let i5 ← lift (i4 &&& 31#u32)
              let i6 ← coding.b32_encode_digit i5
              let a ← Array.update out1 oi1 i6
              let oi2 ← oi1 + 1#usize
              ok (a, bl3, oi2)
             else ok (out1, bl2, oi1)) ⦃ p =>
              let (out2, bl3, oi2) := p
              ∃ (_hbl3 : bl3.val < 5) (_hcnt2 : 8 * (i.val + 1) = 5 * oi2.val + bl3.val)
                (ds2 : List Nat) (_hd2len : ds2.length = oi2.val),
                (∀ k (hk : k < oi2.val),
                  ds2[k]'(by omega) < 32 ∧
                  u8ToUInt8 (out2.val[k]'(by have h : out2.val.length = 39 := out2.property; omega)) =
                    b32EncodeDigitSpec (ds2[k]'(by omega))) ∧
                bytesToNatBE ((bytesToList bytes).take (i.val + 1)) =
                  digitsToNatBE ds2 * 2 ^ bl3.val + (bb1.val % 2 ^ bl3.val) ⦄ := by
          by_cases hge5 : bl2 >= 5#u32
          · simp only [hge5, ↓reduceIte]; have hbl2_ge5 : 5 ≤ bl2.val := hge5
            step as ⟨bl3, hbl3⟩
            step as ⟨shr2, hshr2, _⟩
            step as ⟨dig2, hdig2, _⟩
            have hdig2_val : dig2.val = (bb1.val / 2 ^ bl3.val) % 32 := by
              rw [hdig2, u32_and_mask_val shr2 5 31#u32 rfl, hshr2, Nat.shiftRight_eq_div_pow]; rfl
            step with rust_b32_encode_digit_spec dig2 (by omega) as ⟨ch2, hch2⟩
            step as ⟨out2, hout2⟩
            step as ⟨oi2, hoi2⟩
            refine ⟨by omega, by omega, ds1 ++ [dig2.val], by simp [hd1len, hoi2], ?_, ?_⟩
            · intro k hk
              by_cases hkeq : k = oi1.val
              · subst hkeq
                have hgk : (ds1 ++ [dig2.val])[oi1.val]'(by simp [hd1len]) = dig2.val := by simp [hd1len]
                rw [hgk]; refine ⟨by omega, ?_⟩
                rw [hout2, array_set_get_self, hch2]
              · rw [List.getElem_append_left (by omega), hout2, array_set_get_ne _ _ _ _ _ (by omega)]
                exact hds1 k (by omega)
            · rw [hval1, digitsToNatBE_snoc, Nat.add_mul, Nat.mul_assoc,
                  show 32 * 2 ^ bl3.val = 2 ^ bl2.val by rw [show bl2.val = 5 + bl3.val by omega, Nat.pow_add],
                  Nat.add_assoc, hdig2_val, show (32 : Nat) = 2 ^ 5 from rfl,
                  extract_top_bits bb1.val 5 bl3.val, show 5 + bl3.val = bl2.val by omega]
          · simp only [hge5, ↓reduceIte]; apply wp_ok
            have hbl2_lt5 : bl2.val < 5 := by have : ¬ (5 ≤ bl2.val) := hge5; omega
            exact ⟨hbl2_lt5, hcnt1, ds1, hd1len, hds1, hval1⟩
        step with hstep2 as ⟨out2, bl3, oi2, hr2⟩
        rcases hr2 with ⟨hbl3_lt, hcnt2, ds2, hd2len, hds2, hval2⟩
        step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, hbl3_lt, by omega, ds2, hd2len, hds2, by rw [hi1]; exact hval2⟩, by omega⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hnot24 : ¬ (i.val < 24) := by simpa [shape.VERIFYING_KEY_LEN] using hlt
        have hi24 : i.val = 24 := by omega
        have hoi38 : oi.val = 38 := by omega
        have hbl2 : bl.val = 2 := by omega
        have htk24 : (bytesToList bytes).take 24 = bytesToList bytes :=
          List.take_of_length_le (by rw [bytesToList_len24])
        rw [hi24, htk24, hbl2] at hval
        exact ⟨hoi38, ds, by omega, fun k hk => hds k (by omega), hval⟩
    · refine ⟨by decide, by decide, by decide, [], rfl, fun k hk => absurd hk (Nat.not_lt_zero k), by simp [bytesToNatBE, digitsToNatBE]⟩
  step with hloop as ⟨out1, bb, oi, hr⟩
  rcases hr with ⟨hoi38, ds, hdlen, hds, hval⟩
  step as ⟨shl3, hshl3_val, _⟩
  step as ⟨lastd, hlastd, _⟩
  have hlast_val : lastd.val = (bb.val % 4) * 8 := by
    rw [hlastd, u32_and_mask_val shl3 5 31#u32 rfl]
    have hbv : shl3.val = (bb.val * 8) % 2 ^ 32 := by
      rw [hshl3_val, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]
    rw [hbv, show (2 ^ 5 : Nat) = 32 from rfl, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 32)]
    omega
  step with rust_b32_encode_digit_spec lastd (by omega) as ⟨lastc, hlastc⟩
  step as ⟨out2, hout2⟩
  refine ⟨bytesToList_len39_aux out2, bytesToList_len24 bytes, ds ++ [lastd.val], by simp [hdlen], ?_, ?_⟩
  · intro k hk
    by_cases hk38 : k = 38
    · subst hk38
      have hget38 : (ds ++ [lastd.val])[38]'(by simp [hdlen]) = lastd.val := by simp [hdlen]
      rw [hget38]
      refine ⟨by omega, ?_⟩
      have hm : (bytesToList out2)[38]'(by rw [bytesToList_length]; decide) = u8ToUInt8 (out2.val[38]'(by have h : out2.val.length = 39 := out2.property; omega)) := by
        unfold bytesToList; exact List.getElem_map _
      have hset := array_set_get_self out1 oi lastc (by have h : (out1.set oi lastc).val.length = 39 := (out1.set oi lastc).property; omega)
      simp only [hoi38] at hset
      rw [hm, hout2, hset, hlastc]
    · rw [List.getElem_append_left (by omega)]
      have hm : (bytesToList out2)[k]'(by rw [bytesToList_length]; exact hk) = u8ToUInt8 (out2.val[k]'(by have h : out2.val.length = 39 := out2.property; omega)) := by
        unfold bytesToList; exact List.getElem_map _
      rw [hm, hout2, array_set_get_ne _ _ _ _ _ (by omega)]
      exact hds k (by omega)
  · rw [digitsToNatBE_snoc, hval, hlast_val]; omega
where
  bytesToList_len39_aux (a : Array Std.U8 39#usize) : (bytesToList a).length = 39 := bytesToList_length a

-- ========================================================================== --
-- 5. Proof of `coding.decode_base32_24_bytes`, Roundtrip & Canonicality      --
-- ========================================================================== --

theorem rust_decode_base32_24_bytes_spec (raw : Slice Std.U8) :
    coding.decode_base32_24_bytes raw ⦃ o =>
      match o with
      | none => ∀ vk : List UInt8, ¬ isCanonicalBase32 (sliceToList raw) vk
      | some vk => isCanonicalBase32 (sliceToList raw) (bytesToList vk) ⦄ := by
  unfold coding.decode_base32_24_bytes
  have hmax := usize_max_ge
  have hlen_val : (Slice.len raw).val = raw.val.length := rfl
  by_cases hne : (Slice.len raw != shape.VERIFYING_KEY_BASE32_LEN) = true
  · simp only [hne, ↓reduceIte]; apply wp_ok
    have hneq : raw.val.length ≠ 39 := by
      intro h39
      have heq : Slice.len raw = shape.VERIFYING_KEY_BASE32_LEN :=
        UScalar.eq_of_val_eq (by simpa [shape.VERIFYING_KEY_BASE32_LEN] using h39)
      simp [heq] at hne
    intro vk hcan; rcases hcan with ⟨hl, _, _⟩
    rw [sliceToList_length] at hl; exact hneq hl
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have h39 : raw.val.length = 39 := by
      have heq : Slice.len raw = shape.VERIFYING_KEY_BASE32_LEN := by
        by_contra h; exact hne (by simp [h])
      simpa [shape.VERIFYING_KEY_BASE32_LEN] using congrArg UScalar.val heq
    have hloop :
        coding.decode_base32_24_bytes_loop raw (Array.repeat 24#usize 0#u8) 0#u32 0#u32 0#usize 0#usize true ⦃ r =>
          (r.2.2 = false → ∃ k, ∃ hk : k < 39, b32DecodeDigitSpec (u8ToUInt8 (raw.val[k]'(by omega))) = none) ∧
          (r.2.2 = true →
            ∃ (ds : List Nat) (_hdlen : ds.length = 39),
              (∀ k (hk : k < 39),
                ds[k]'(by omega) < 32 ∧
                u8ToUInt8 (raw.val[k]'(by omega)) = b32EncodeDigitSpec (ds[k]'(by omega))) ∧
              digitsToNatBE ds = bytesToNatBE (bytesToList r.1) * 8 + (r.2.1.val % 8)) ⦄ := by
      unfold coding.decode_base32_24_bytes_loop
      apply loop.spec_decr_nat
        (inv := fun s =>
          let (out, bb, bl, oi, i, valid) := s
          ∃ (_hi : i.val ≤ 39),
            (valid = false → ∃ k, ∃ hk : k < 39, b32DecodeDigitSpec (u8ToUInt8 (raw.val[k]'(by omega))) = none) ∧
            (valid = true →
              bl.val < 8 ∧ 5 * i.val = 8 * oi.val + bl.val ∧
              ∃ (ds : List Nat) (_hdlen : ds.length = i.val),
                (∀ k (hk : k < i.val),
                  ds[k]'(by omega) < 32 ∧
                  u8ToUInt8 (raw.val[k]'(by omega)) = b32EncodeDigitSpec (ds[k]'(by omega))) ∧
                digitsToNatBE ds =
                  bytesToNatBE ((bytesToList out).take oi.val) * 2 ^ bl.val + (bb.val % 2 ^ bl.val)))
        (measure := fun s => if s.2.2.2.2.2 then 39 - s.2.2.2.2.1.val else 0)
      · intro ⟨out, bb, bl, oi, i, valid⟩ ⟨hi, hbad, hgood⟩
        unfold coding.decode_base32_24_bytes_loop.body
        by_cases hlt : i < shape.VERIFYING_KEY_BASE32_LEN
        · simp only [hlt, ↓reduceIte]
          have hiv : i.val < 39 := by simpa [shape.VERIFYING_KEY_BASE32_LEN] using hlt
          by_cases hv : valid = true
          · subst hv; simp only [↓reduceIte]
            obtain ⟨hbl, hcnt, ds, hdlen, hds, hval⟩ := hgood rfl
            step as ⟨ch, hch⟩
            step with rust_b32_decode_digit_spec ch as ⟨od, hod⟩
            cases od with
            | none =>
              simp only []
              step as ⟨i1, hi1⟩
              refine ⟨⟨by omega, fun _ => ⟨i.val, hiv, by rw [← hch]; exact hod⟩, by intro h; cases h⟩, by simp; omega⟩
            | some d =>
              obtain ⟨hd32, hdec⟩ := hod
              have hch_enc : u8ToUInt8 (raw.val[i.val]'(by omega)) = b32EncodeDigitSpec d.val := by
                rw [← hch]; exact ((b32Decode_eq_some_iff (u8ToUInt8 ch) d.val).mp hdec).2
              step as ⟨shl5, _, hshl5_bv⟩
              step as ⟨bb2, _, hbb2_bv⟩
              step as ⟨bl2, hbl2⟩
              have hbb2_mod : bb2.val % 2 ^ (bl.val + 5) = (bb.val % 2 ^ bl.val) * 32 + d.val := by
                have hbv : bb2.bv = (bb.bv <<< 5) ||| d.bv :=
                  hbb2_bv.trans (congrArg (· ||| d.bv) hshl5_bv)
                have h := u32_shl_or_mod bb d 5 bl.val (by decide) (by omega) (by omega)
                change bb2.bv.toNat % 2 ^ (bl.val + 5) = _
                rw [hbv, h]; rfl
              have hds1_val : digitsToNatBE (ds ++ [d.val]) =
                  bytesToNatBE ((bytesToList out).take oi.val) * 2 ^ bl2.val + (bb2.val % 2 ^ bl2.val) := by
                rw [digitsToNatBE_snoc, hval, Nat.add_mul, Nat.mul_assoc,
                    show 2 ^ bl.val * 32 = 2 ^ (bl.val + 5) by rw [Nat.pow_add],
                    Nat.add_assoc, ← hbb2_mod, show bl2.val = bl.val + 5 by omega]
              have hstep_byte :
                  (if bl2 >= 8#u32 then do
                    let bl3 ← bl2 - 8#u32
                    let i5 ← bb2 >>> bl3
                    let i6 ← lift (UScalar.cast .U8 i5)
                    let a1 ← Array.update out oi i6
                    let oi2 ← oi + 1#usize
                    ok (a1, bl3, oi2)
                   else ok (out, bl2, oi)) ⦃ p =>
                    p.2.1.val < 8 ∧ 5 * (i.val + 1) = 8 * p.2.2.val + p.2.1.val ∧
                    digitsToNatBE (ds ++ [d.val]) =
                      bytesToNatBE ((bytesToList p.1).take p.2.2.val) * 2 ^ p.2.1.val + (bb2.val % 2 ^ p.2.1.val) ⦄ := by
                by_cases hge8 : bl2 >= 8#u32
                · simp only [hge8, ↓reduceIte]; have hbl2_ge8 : 8 ≤ bl2.val := hge8
                  step as ⟨bl3, hbl3⟩
                  step as ⟨shr, hshr, _⟩
                  step as ⟨byte_u8, hbyte⟩
                  have hshr_bv : shr.bv.toNat = shr.val := rfl
                  have hbyte_val : byte_u8.val = (bb2.val / 2 ^ bl3.val) % 256 := by
                    rw [hbyte]; change (BitVec.setWidth 8 shr.bv).toNat = _
                    rw [BitVec.toNat_setWidth, hshr_bv, hshr, Nat.shiftRight_eq_div_pow]
                  step as ⟨out1, hout1⟩
                  step as ⟨oi1, hoi1⟩
                  have htake_eq : (bytesToList out1).take oi1.val = (bytesToList out).take oi.val ++ [u8ToUInt8 byte_u8] := by
                    rw [show oi1.val = oi.val + 1 by omega,
                        List.take_succ_eq_append_getElem (by rw [bytesToList_len24]; omega)]
                    congr 1
                    · subst hout1
                      apply List.ext_getElem (by simp [bytesToList_len24])
                      intro k hk1 _
                      simp only [List.getElem_take, bytesToList, List.getElem_map]
                      rw [array_set_get_ne _ _ _ _ _ (by simp [bytesToList_len24] at hk1; omega)]
                    · simp only [List.cons.injEq, and_true, bytesToList, List.getElem_map]
                      rw [hout1, array_set_get_self]
                  refine ⟨by omega, by omega, ?_⟩
                  rw [htake_eq, bytesToNatBE_snoc, Nat.add_mul, Nat.mul_assoc,
                      show 256 * 2 ^ bl3.val = 2 ^ bl2.val by rw [show bl2.val = 8 + bl3.val by omega, Nat.pow_add],
                      Nat.add_assoc, show (u8ToUInt8 byte_u8).toNat = byte_u8.val from rfl,
                      hbyte_val, show (256 : Nat) = 2 ^ 8 from rfl,
                      extract_top_bits bb2.val 8 bl3.val, show 8 + bl3.val = bl2.val by omega]
                  exact hds1_val
                · simp only [hge8, ↓reduceIte]; apply wp_ok; dsimp only
                  have hbl2_lt8 : bl2.val < 8 := by have : ¬ (8 ≤ bl2.val) := hge8; omega
                  exact ⟨hbl2_lt8, by omega, hds1_val⟩
              step with hstep_byte as ⟨p_b, hbl3_lt, hcnt1, hval1⟩
              rcases p_b with ⟨out1, bl3, oi1⟩
              dsimp only at hbl3_lt hcnt1 hval1
              step as ⟨i1, hi1⟩
              refine ⟨⟨by omega, ?_, ?_⟩, by simp; omega⟩
              · intro h; cases h
              · intro _
                refine ⟨hbl3_lt, by omega, ds ++ [d.val], by simp [hdlen, hi1], ?_, hval1⟩
                intro k hk
                by_cases hkeq : k = i.val
                · subst hkeq
                  have hgk : (ds ++ [d.val])[i.val]'(by simp [hdlen]) = d.val := by simp [hdlen]
                  rw [hgk]; exact ⟨hd32, hch_enc⟩
                · rw [List.getElem_append_left (by omega)]; exact hds k (by omega)
          · have hvf : valid = false := by cases valid <;> simp_all
            subst hvf; simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok; dsimp only
            exact ⟨hbad, by intro h; cases h⟩
        · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
          have hnot39 : ¬ (i.val < 39) := by simpa [shape.VERIFYING_KEY_BASE32_LEN] using hlt
          have hi39 : i.val = 39 := by omega
          refine ⟨hbad, fun hv => ?_⟩
          obtain ⟨hbl, hcnt, ds, hdlen, hds, hval⟩ := hgood hv
          have hoi24 : oi.val = 24 := by omega
          have hbl3 : bl.val = 3 := by omega
          have htk24 : (bytesToList out).take 24 = bytesToList out :=
            List.take_of_length_le (by rw [bytesToList_len24])
          rw [hoi24, htk24, hbl3] at hval
          exact ⟨ds, by omega, fun k hk => hds k (by omega), hval⟩
      · refine ⟨by decide, ?_, ?_⟩
        · intro h; cases h
        · intro _
          exact ⟨by decide, by decide, [], rfl, fun k hk => absurd hk (Nat.not_lt_zero k), by simp [bytesToNatBE, digitsToNatBE]⟩
    step with hloop as ⟨out1, bb, valid, hbad, hgood⟩
    by_cases hv : valid = true
    · subst hv; simp only [↓reduceIte]
      obtain ⟨ds, hdlen, hds, hval⟩ := hgood rfl
      step as ⟨pad, hpad, _⟩
      have hpad_val : pad.val = bb.val % 8 := by rw [hpad]; exact u32_and_mask_val bb 3 7#u32 rfl
      by_cases hnz : (pad != 0#u32) = true
      · simp only [hnz, ↓reduceIte]; apply wp_ok
        have hp_nz : bb.val % 8 ≠ 0 := by
          intro h0
          have h0v : (0#u32).val = 0 := rfl
          have heq : pad = 0#u32 := UScalar.eq_of_val_eq (by omega)
          simp [heq] at hnz
        intro vk hcan
        rcases hcan with ⟨_, _, ds', hd'len, hds', hv'⟩
        have hds_eq : ds = ds' := by
          apply List.ext_getElem (by omega)
          intro k hk1 _
          have hs1 := (hds k (by omega)).2
          have hs2 := (hds' k (by omega)).2
          have hraw : (sliceToList raw)[k]'(by rw [sliceToList_length]; omega) = u8ToUInt8 (raw.val[k]'(by omega)) := by
            unfold sliceToList; exact List.getElem_map _
          rw [hraw] at hs2
          have hdec := congrArg b32DecodeDigitSpec (hs1.symm.trans hs2)
          rw [b32Decode_encode_digit _ (hds k (by omega)).1, b32Decode_encode_digit _ (hds' k (by omega)).1] at hdec
          exact Option.some.inj hdec
        rw [hds_eq] at hval; omega
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte]; apply wp_ok
        have hp_z : bb.val % 8 = 0 := by
          have : pad = 0#u32 := by by_contra h; exact hnz (by simp [h])
          have : pad.val = 0 := congrArg UScalar.val this; omega
        refine ⟨by rw [sliceToList_length]; exact h39, bytesToList_len24 out1, ds, hdlen, ?_, by omega⟩
        intro k hk
        have hraw : (sliceToList raw)[k]'(by rw [sliceToList_length]; omega) = u8ToUInt8 (raw.val[k]'(by omega)) := by
          unfold sliceToList; exact List.getElem_map _
        rw [hraw]; exact hds k hk
    · have hvf : valid = false := by cases valid <;> simp_all
      subst hvf; simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok
      obtain ⟨k, hk, hnone⟩ := hbad rfl
      intro vk hcan
      rcases hcan with ⟨_, _, ds, _, hds, _⟩
      have hraw : (sliceToList raw)[k]'(by rw [sliceToList_length]; omega) = u8ToUInt8 (raw.val[k]'(by omega)) := by
        unfold sliceToList; exact List.getElem_map _
      have hs := (hds k hk).2
      rw [hraw] at hs
      have hdec := congrArg b32DecodeDigitSpec hs
      rw [hnone, b32Decode_encode_digit _ (hds k hk).1] at hdec
      cases hdec

private theorem listN_eq_of_toList_eq {α : Type _} : ∀ {n : Nat} {a b : Aeneas.Data.ListN.ListN α n},
    a.toList = b.toList → a = b
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons x xs, .cons y ys, h => by
    simp only [Aeneas.Data.ListN.ListN.toList, List.cons.injEq] at h
    rw [h.1, listN_eq_of_toList_eq h.2]

private theorem listN_toList_length {α : Type _} : ∀ {n : Nat} (a : Aeneas.Data.ListN.ListN α n),
    a.toList.length = n
  | 0, .nil => rfl
  | _ + 1, .cons _ xs => by simp [Aeneas.Data.ListN.ListN.toList, listN_toList_length xs]

private theorem array24_eq_of_bytesToList_eq {a b : Array Std.U8 24#usize}
    (h : bytesToList a = bytesToList b) : a = b := by
  cases a with
  | mk la =>
    cases b with
    | mk lb =>
      congr 1
      apply listN_eq_of_toList_eq
      have hla : la.toList.length = 24 := listN_toList_length la
      have hlb : lb.toList.length = 24 := listN_toList_length lb
      apply List.ext_getElem (hla.trans hlb.symm)
      intro k hk1 hk2
      have hget := congrArg (fun l => l[k]?) h
      rw [List.getElem?_eq_getElem (by rw [bytesToList_len24]; omega),
          List.getElem?_eq_getElem (by rw [bytesToList_len24]; omega)] at hget
      have hu8 := Option.some.inj hget
      simp only [bytesToList, List.getElem_map] at hu8
      exact UScalar.eq_of_val_eq (congrArg BitVec.toNat (congrArg UInt8.toBitVec hu8))

/-- Roundtrip soundness: for every 24-byte `VerifyingKey`, encoding then decoding recovers the exact key. -/
theorem rust_base32_roundtrip (vk : Array Std.U8 24#usize) :
    (do
      let enc ← coding.encode_base32_24 vk
      let s ← lift (Array.to_slice enc)
      coding.decode_base32_24_bytes s) ⦃ o => o = some vk ⦄ := by
  step with rust_encode_base32_24_spec vk as ⟨enc, henc⟩
  step as ⟨s, hs⟩
  have hs_eq : sliceToList s = bytesToList enc := by
    unfold sliceToList bytesToList; simp [hs, Array.to_slice]
  step with rust_decode_base32_24_bytes_spec s as ⟨o, ho⟩
  cases o with
  | none =>
    rw [hs_eq] at ho; exact absurd henc (ho (bytesToList vk))
  | some vk' =>
    rw [hs_eq] at ho
    exact congrArg some (array24_eq_of_bytesToList_eq (isCanonicalBase32_unique_vk ho henc))

/-- Canonical non-malleability: `decode_base32_24_bytes raw` succeeds with `some vk` IF AND ONLY IF
    `raw` is byte-for-byte identical to `encode_base32_24 vk`! -/
theorem rust_base32_canonical_iff (raw : Slice Std.U8) (vk : Array Std.U8 24#usize) :
    (do
      let dec ← coding.decode_base32_24_bytes raw
      let enc ← coding.encode_base32_24 vk
      ok (dec, enc)) ⦃ p => p.1 = some vk ↔ sliceToList raw = bytesToList p.2 ⦄ := by
  step with rust_decode_base32_24_bytes_spec raw as ⟨dec, hdec⟩
  step with rust_encode_base32_24_spec vk as ⟨enc, henc⟩
  constructor
  · intro hsome; subst hsome; exact isCanonicalBase32_unique_s hdec henc
  · intro hraw
    cases dec with
    | none => rw [hraw] at hdec; exact absurd henc (hdec (bytesToList vk))
    | some vk' =>
      rw [hraw] at hdec
      exact congrArg some (array24_eq_of_bytesToList_eq (isCanonicalBase32_unique_vk hdec henc))

end BlincsBase32Proof
