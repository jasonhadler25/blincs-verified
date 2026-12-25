/-
  TreeHashProof.lean — Parametric Lean 4.36.0 proof of flagship
  `verified_path.hash_d_msg_framed_with B` ≡ `BlincsSpec.blake3Keyed (bytesToList k_msg) (ctxFrame ctx msg)`
  for ANY cryptographic backend `B` satisfying `VerifyBackendSound B`!

  Covers EVERY path of the flagship verifier:
    - Fast path 1: `tot <= 64 B` (single block)
    - Fast path 2: `65..=128 B` (2 blocks)
    - Fast path 3: `129..=1024 B` (single chunk)
    - Multi-chunk Merkle tree (`tot > 1024 B`):
        * `1024`-chunk pure-SME2 super-slabs (`1 MiB` each: 8 × `128 -> 16`, then `128 -> 1`)
        * `128`-chunk slabs (`128 KiB` each: `128 -> 1`)
        * `< 128`-chunk remainder (optional `64 -> 1` batch + individual chunks)
        * Exact BLAKE3 binary CV-stack merge (`push_cv_merge_with`) and final collapse (`finalize_cv_stack_with`).
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSpec
import BackendContract
import PureBackendProof

open Aeneas Aeneas.Std Result
open blincs_verify
open BlincsFlagshipProof
open BlincsPureBackendProof

namespace BlincsTreeHashProof

-- ========================================================================== --
-- 1. Pure Mathematical BLAKE3 Merkle Tree & Binary CV-Stack Theory           --
-- ========================================================================== --

def subTreeCV (kw : List UInt32) (chunks : List (List UInt8)) (start len : Nat) (isRoot : Bool) : List UInt8 :=
  BlincsSpec.blake3TreeCV kw ((chunks.drop start).take len) start BlincsSpec.flagKeyed isRoot

theorem largestPow2LtAux_eq_of_bounds (n p target : Nat) (hp : 1 ≤ p)
    (ht_pos : 1 ≤ target) (ht_lt : target < n) (hn_le : n ≤ 2 * target)
    (hdiv : ∃ k, target = p * 2 ^ k) :
    BlincsSpec.largestPow2LtAux n p hp = target := by
  rcases hdiv with ⟨k, hk⟩
  induction k generalizing p with
  | zero =>
    have hpt : p = target := by simpa using hk.symm
    subst hpt
    unfold BlincsSpec.largestPow2LtAux
    have hnot : ¬ (2 * p < n) := by omega
    simp [hnot]
  | succ m ih =>
    have h2lt : 2 * p < n := by
      have h1 : 2 * p ≤ p * 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm p 2]
        simpa using Nat.mul_le_mul_left (2 * p) (Nat.one_le_two_pow (n := m))
      omega
    unfold BlincsSpec.largestPow2LtAux
    simp only [h2lt, ↓reduceIte]
    apply ih (2 * p) (by omega)
    rw [hk, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]

theorem largestPow2Lt_between (n e : Nat) (h1 : 2 ^ e < n) (h2 : n ≤ 2 ^ (e + 1)) :
    BlincsSpec.largestPow2Lt n = 2 ^ e := by
  unfold BlincsSpec.largestPow2Lt
  have hgt1 : ¬ (n ≤ 1) := by
    have : 1 ≤ 2 ^ e := Nat.one_le_two_pow; omega
  simp only [hgt1, ↓reduceIte]
  apply largestPow2LtAux_eq_of_bounds n 1 (2 ^ e) (by decide) Nat.one_le_two_pow h1 (by rw [Nat.pow_succ, Nat.mul_comm] at h2; exact h2)
  exact ⟨e, by simp⟩

theorem largestPow2Lt_two_pow (k : Nat) : BlincsSpec.largestPow2Lt (2 ^ (k + 1)) = 2 ^ k :=
  largestPow2Lt_between (2 ^ (k + 1)) k
    (Nat.pow_lt_pow_right (by decide) (by omega)) (Nat.le_refl _)

theorem subTreeCV_one (kw : List UInt32) (chunks : List (List UInt8)) (start : Nat)
    (hstart : start < chunks.length) (isRoot : Bool) :
    subTreeCV kw chunks start 1 isRoot =
      BlincsSpec.blake3ChunkCV kw (chunks[start]'hstart) (UInt64.ofNat start)
        BlincsSpec.flagKeyed (if isRoot then BlincsSpec.flagRoot else 0) := by
  unfold subTreeCV
  have htake : (chunks.drop start).take 1 = [chunks[start]'hstart] := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have hi : i = 0 := by simp at h2; exact h2
      subst hi; simp
  rw [htake]; unfold BlincsSpec.blake3TreeCV; simp

theorem subTreeCV_split (kw : List UInt32) (chunks : List (List UInt8)) (start len sp : Nat)
    (hlen : 2 ≤ len) (hbound : start + len ≤ chunks.length)
    (hsp : BlincsSpec.largestPow2Lt len = sp) (isRoot : Bool) :
    subTreeCV kw chunks start len isRoot =
      BlincsSpec.blake3ParentCV kw
        (subTreeCV kw chunks start sp false)
        (subTreeCV kw chunks (start + sp) (len - sp) false)
        BlincsSpec.flagKeyed (if isRoot then BlincsSpec.flagRoot else 0) := by
  unfold subTreeCV
  have hslice_len : ((chunks.drop start).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have hnot1 : ¬ (len ≤ 1) := by omega
  conv_lhs => unfold BlincsSpec.blake3TreeCV
  simp only [hslice_len, hnot1, ↓reduceDIte, hsp]
  have hsp_lt : sp < len := by
    rw [← hsp]; unfold BlincsSpec.largestPow2Lt; simp only [show ¬ (len ≤ 1) by omega, ↓reduceIte]
    exact (BlincsSpec.largestPow2LtAux_bounds len 1 (by decide) (by omega)).2
  have htake_eq : ((chunks.drop start).take len).take sp = (chunks.drop start).take sp := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hdrop_eq : ((chunks.drop start).take len).drop sp = (chunks.drop (start + sp)).take (len - sp) := by
    rw [List.drop_take, List.drop_drop, Nat.add_comm]
  rw [htake_eq, hdrop_eq]

theorem subTreeCV_pow2_split (kw : List UInt32) (chunks : List (List UInt8)) (start k : Nat)
    (hbound : start + 2 ^ (k + 1) ≤ chunks.length) :
    subTreeCV kw chunks start (2 ^ (k + 1)) false =
      BlincsSpec.blake3ParentCV kw
        (subTreeCV kw chunks start (2 ^ k) false)
        (subTreeCV kw chunks (start + 2 ^ k) (2 ^ k) false)
        BlincsSpec.flagKeyed 0 := by
  have h2le : 2 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [Nat.pow_succ]; omega
  have h := subTreeCV_split kw chunks start (2 ^ (k + 1)) (2 ^ k) h2le hbound (largestPow2Lt_two_pow k) false
  simpa [hsub] using h

-- Split-chunk correspondence (`splitChunks1024`)
theorem splitChunks1024_spec (bs : List UInt8) (hne : 1 ≤ bs.length) :
    let chunks := BlincsSpec.splitChunks1024 bs
    chunks.length = (bs.length - 1) / 1024 + 1 ∧
    ∀ i (hi : i < chunks.length), chunks[i]'hi = (bs.drop (1024 * i)).take 1024 := by
  unfold BlincsSpec.splitChunks1024
  split
  · next hle =>
    have hdiv : (bs.length - 1) / 1024 = 0 := Nat.div_eq_of_lt (by omega)
    refine ⟨by simp [hdiv], ?_⟩
    intro i hi
    have hi0 : i = 0 := by simp at hi; exact hi
    subst hi0; simp [List.take_of_length_le hle]
  · next hgt =>
    have hdrop_pos : 1 ≤ (bs.drop 1024).length := by rw [List.length_drop]; omega
    have hih := splitChunks1024_spec (bs.drop 1024) hdrop_pos
    have hdrop_len : (bs.drop 1024).length = bs.length - 1024 := List.length_drop
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, hih.1, hdrop_len]
      have : (bs.length - 1) / 1024 = (bs.length - 1024 - 1) / 1024 + 1 := by
        have hrew : bs.length - 1 = (bs.length - 1024 - 1) + 1024 := by omega
        rw [hrew, Nat.add_div_right _ (by decide)]
      omega
    · intro i hi
      cases i with
      | zero => simp
      | succ m =>
        simp only [List.getElem_cons_succ]
        rw [hih.2 m (by simp at hi; exact hi), List.drop_drop, show 1024 + 1024 * m = 1024 * (m + 1) by omega]
termination_by bs.length
decreasing_by
  simp only [List.length_drop]; omega

-- Binary set-bit representation `bitsOf n` (strictly decreasing list of exponents)
def bitsOfAux (n e : Nat) : List Nat :=
  if n = 0 then []
  else if n % 2 = 1 then bitsOfAux (n / 2) (e + 1) ++ [e]
  else bitsOfAux (n / 2) (e + 1)
termination_by n
decreasing_by all_goals omega

def bitsOf (n : Nat) : List Nat := bitsOfAux n 0

def sumPow2 : List Nat → Nat
  | [] => 0
  | e :: es => 2 ^ e + sumPow2 es

def blockOffsets : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | e :: es, base => (base, 2 ^ e) :: blockOffsets es (base + 2 ^ e)

theorem sumPow2_append (a b : List Nat) : sumPow2 (a ++ b) = sumPow2 a + sumPow2 b := by
  induction a with
  | nil => simp [sumPow2]
  | cons x xs ih => simp [sumPow2, ih, Nat.add_assoc]

theorem blockOffsets_length (es : List Nat) (base : Nat) :
    (blockOffsets es base).length = es.length := by
  induction es generalizing base with
  | nil => rfl
  | cons e rest ih => simp [blockOffsets, ih]

theorem blockOffsets_append (a b : List Nat) (base : Nat) :
    blockOffsets (a ++ b) base = blockOffsets a base ++ blockOffsets b (base + sumPow2 a) := by
  induction a generalizing base with
  | nil => simp [blockOffsets, sumPow2]
  | cons e rest ih =>
    simp only [List.cons_append, blockOffsets, sumPow2]
    rw [ih (base + 2 ^ e), Nat.add_assoc]

theorem bitsOfAux_sumPow2 (n e : Nat) : sumPow2 (bitsOfAux n e) = n * 2 ^ e := by
  unfold bitsOfAux
  split
  · next h0 => subst h0; simp [sumPow2]
  · next hne =>
    have ih := bitsOfAux_sumPow2 (n / 2) (e + 1)
    split
    · next hodd =>
      rw [sumPow2_append, ih, show sumPow2 [e] = 2 ^ e by simp [sumPow2]]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, ← Nat.mul_assoc]
      have hdiv : (n / 2) * 2 + 1 = n := by omega
      calc (n / 2) * 2 * 2 ^ e + 2 ^ e = ((n / 2) * 2 + 1) * 2 ^ e := by rw [Nat.add_mul, Nat.one_mul]
        _ = n * 2 ^ e := by rw [hdiv]
    · next heven =>
      rw [ih, Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, ← Nat.mul_assoc]
      have hdiv : (n / 2) * 2 = n := by omega
      rw [hdiv]
termination_by n
decreasing_by omega

theorem bitsOf_sumPow2 (n : Nat) : sumPow2 (bitsOf n) = n := by
  unfold bitsOf; rw [bitsOfAux_sumPow2]; simp

theorem bitsOfAux_ge (n e : Nat) : ∀ x ∈ bitsOfAux n e, e ≤ x := by
  unfold bitsOfAux
  split
  · simp
  · next hne =>
    have ih := bitsOfAux_ge (n / 2) (e + 1)
    split
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · have := ih x h1; omega
      · simp at h2; omega
    · intro x hx; have := ih x hx; omega
termination_by n
decreasing_by omega

theorem bitsOfAux_strict_decr (n e : Nat) : (bitsOfAux n e).Pairwise (· > ·) := by
  unfold bitsOfAux
  split
  · simp
  · next hne =>
    have ih := bitsOfAux_strict_decr (n / 2) (e + 1)
    split
    · rw [List.pairwise_append]
      refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp at hb; rw [hb]
      have := bitsOfAux_ge (n / 2) (e + 1) a ha; omega
    · exact ih
termination_by n
decreasing_by omega

theorem bitsOf_strict_decr (n : Nat) : (bitsOf n).Pairwise (· > ·) := bitsOfAux_strict_decr n 0

theorem bitsOfAux_len_le (n e k : Nat) (hn : n < 2 ^ k) : (bitsOfAux n e).length ≤ k := by
  induction k generalizing n e with
  | zero =>
    have h0 : n = 0 := by omega
    subst h0; unfold bitsOfAux; simp
  | succ m ih =>
    unfold bitsOfAux
    split
    · simp
    · next hne =>
      have hdiv : n / 2 < 2 ^ m := by rw [Nat.pow_succ] at hn; omega
      have h1 := ih (n / 2) (e + 1) hdiv
      split <;> simp <;> omega

theorem bitsOf_len_le (n k : Nat) (hn : n < 2 ^ k) : (bitsOf n).length ≤ k :=
  bitsOfAux_len_le n 0 k hn

theorem bitsOfAux_mul_pow2 (q b e : Nat) : bitsOfAux (q * 2 ^ b) e = bitsOfAux q (e + b) := by
  induction b generalizing e with
  | zero => simp
  | succ m ih =>
    by_cases hq : q = 0
    · subst hq; simp [bitsOfAux]
    · conv_lhs => unfold bitsOfAux
      have hnz : q * 2 ^ (m + 1) ≠ 0 := Nat.mul_ne_zero hq (Nat.ne_of_gt (Nat.two_pow_pos _))
      have hev : (q * 2 ^ (m + 1)) % 2 = 0 := by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
      have hdiv : (q * 2 ^ (m + 1)) / 2 = q * 2 ^ m := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
      simp only [hnz, hev, ↓reduceIte, show ¬ (0 = 1) by decide, hdiv]
      rw [ih (e + 1), show e + 1 + m = e + (m + 1) by omega]

theorem bitsOf_mul_pow2 (q b : Nat) : bitsOf (q * 2 ^ b) = bitsOfAux q b := by
  unfold bitsOf; rw [bitsOfAux_mul_pow2, Nat.zero_add]

theorem bitsOfAux_succ_even (q e : Nat) (heven : q % 2 = 0) :
    bitsOfAux (q + 1) e = bitsOfAux q e ++ [e] := by
  conv_lhs => unfold bitsOfAux
  conv_rhs => unfold bitsOfAux
  by_cases hq0 : q = 0
  · subst hq0; simp [bitsOfAux]
  · have hodd : (q + 1) % 2 = 1 := by omega
    have hdiv : (q + 1) / 2 = q / 2 := by omega
    simp [hq0, heven, hodd, hdiv]

theorem bitsOfAux_succ_odd (q e : Nat) (hodd : q % 2 = 1) :
    bitsOfAux q e = bitsOfAux (q / 2) (e + 1) ++ [e] ∧
    bitsOfAux (q + 1) e = bitsOfAux (q / 2 + 1) (e + 1) := by
  have hqnz : q ≠ 0 := by omega
  constructor
  · conv_lhs => unfold bitsOfAux; simp [hqnz, hodd]
  · conv_lhs => unfold bitsOfAux
    have hev : (q + 1) % 2 = 0 := by omega
    have hdiv : (q + 1) / 2 = q / 2 + 1 := by omega
    simp [hev, hdiv]

-- Strict-decreasing tail sum bound + `subTreeCV_fold_stack`!
theorem sumPow2_lt_of_strict_decr (es : List Nat) (hi : Nat)
    (hdecr : es.Pairwise (· > ·)) (hlt : ∀ x ∈ es, x < hi) :
    sumPow2 es < 2 ^ hi := by
  induction es generalizing hi with
  | nil => simp [sumPow2]
  | cons a tl ih =>
    have ⟨hgt, htl⟩ := List.pairwise_cons.mp hdecr
    have ha_lt : a < hi := hlt a (List.mem_cons_self ..)
    have htl_lt : sumPow2 tl < 2 ^ a := ih a htl (fun x hx => hgt x hx)
    simp only [sumPow2]
    have hpow : 2 ^ (a + 1) ≤ 2 ^ hi := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at hpow
    omega

def foldStackCV (kw : List UInt32) (chunks : List (List UInt8)) : List (Nat × Nat) → List UInt8 → Bool → List UInt8
  | [], cv, _ => cv
  | [(off, len)], cv, r =>
      BlincsSpec.blake3ParentCV kw (subTreeCV kw chunks off len false) cv
        BlincsSpec.flagKeyed (if r then BlincsSpec.flagRoot else 0)
  | (off, len) :: rest, cv, r =>
      BlincsSpec.blake3ParentCV kw (subTreeCV kw chunks off len false) (foldStackCV kw chunks rest cv false)
        BlincsSpec.flagKeyed (if r then BlincsSpec.flagRoot else 0)

theorem subTreeCV_fold_decr (kw : List UInt32) (chunks : List (List UInt8))
    (es : List Nat) (base : Nat)
    (hdecr : es.Pairwise (· > ·))
    (hbound : base + sumPow2 es + 1 ≤ chunks.length)
    (es_nonempty : es ≠ []) (isRoot : Bool) :
    foldStackCV kw chunks (blockOffsets es base)
      (subTreeCV kw chunks (base + sumPow2 es) 1 false) isRoot =
      subTreeCV kw chunks base (sumPow2 es + 1) isRoot := by
  induction es generalizing base isRoot with
  | nil => exact absurd rfl es_nonempty
  | cons e rest ih =>
    have ⟨hgt_e, hdecr_r⟩ := List.pairwise_cons.mp hdecr
    have hsum_r : sumPow2 rest < 2 ^ e := sumPow2_lt_of_strict_decr rest e hdecr_r (fun x hx => hgt_e x hx)
    have htot_gt : 2 ^ e < 2 ^ e + sumPow2 rest + 1 := by omega
    have htot_le : 2 ^ e + sumPow2 rest + 1 ≤ 2 ^ (e + 1) := by rw [Nat.pow_succ]; omega
    have hsplit := subTreeCV_split kw chunks base (2 ^ e + sumPow2 rest + 1) (2 ^ e)
      (by have := Nat.one_le_two_pow (n := e); omega) (by simp only [sumPow2] at hbound; omega)
      (largestPow2Lt_between _ e htot_gt htot_le) isRoot
    have hsub_eq : 2 ^ e + sumPow2 rest + 1 - 2 ^ e = sumPow2 rest + 1 := by omega
    rw [hsub_eq] at hsplit
    cases rest with
    | nil =>
      simp only [sumPow2, Nat.add_zero, Nat.zero_add, blockOffsets, foldStackCV] at hsplit ⊢
      exact hsplit.symm
    | cons e2 tl2 =>
      simp only [blockOffsets, foldStackCV]
      have hih := ih (base + 2 ^ e) hdecr_r
        (by simp only [sumPow2] at hbound ⊢; omega) (by simp) false
      simp only [sumPow2, blockOffsets] at hsplit hih ⊢
      rw [show base + (2 ^ e + (2 ^ e2 + sumPow2 tl2)) = base + 2 ^ e + (2 ^ e2 + sumPow2 tl2) by omega]
      rw [hih, ← hsplit]

-- ========================================================================== --
-- 2. Parametric Helpers: `pack_pair32`, `CvStackInv`, `finalize_cv_stack`,   --
--    `push_cv_merge`, `reduce_pow2_cvs`, `reduce_128_to_16`, `hash_chunk`    --
-- ========================================================================== --

def CvStackInv (kw : List UInt32) (chunks : List (List UInt8)) (done : Nat)
    (stack : Array (Array Std.U8 32#usize) 54#usize) (stack_len : Std.Usize) : Prop :=
  stack_len.val = (bitsOf done).length ∧
  ∃ (hslen54 : stack_len.val ≤ 54),
    ∀ k (hk : k < stack_len.val),
      let blk := (blockOffsets (bitsOf done) 0).getD k (0, 0)
      bytesToList (stack.val[k]'(by have h : stack.val.length = 54 := stack.property; omega)) =
        subTreeCV kw chunks blk.1 blk.2 false

@[step]
theorem rust_pack_pair32_spec (a b : Array Std.U8 32#usize) :
    verified_path.pack_pair32 a b ⦃ out =>
      bytesToList out = bytesToList a ++ bytesToList b ⦄ := by
  unfold verified_path.pack_pair32 verified_path.pack_pair32_loop
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 32),
      ∀ k (hk : k < p.2.val),
        p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
          a.val[k]'(by have h : a.val.length = 32 := a.property; omega) ∧
        p.1.val[32 + k]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
          b.val[k]'(by have h : b.val.length = 32 := b.property; omega))
    (measure := fun p => 32 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold verified_path.pack_pair32_loop.body
    by_cases hlt : i < 32#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := hlt
      step as ⟨i1, hi1⟩; step as ⟨out1, hout1⟩; step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩; step as ⟨a1, ha1⟩; step as ⟨i4, hi4⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        constructor
        · rw [ha1, array_set_get_ne _ _ _ _ _ (by omega), hout1, array_set_get_self, hi1]
        · have hidx : (32 + i.val) = i3.val := by omega
          have := array_set_get_self out1 i3 i2 (by have h : (out1.set i3 i2).val.length = 64 := (out1.set i3 i2).property; omega)
          rw [ha1]; simp only [hidx]; rw [this, hi2]
      · constructor
        · rw [ha1, array_set_get_ne _ _ _ _ _ (by omega), hout1, array_set_get_ne _ _ _ _ _ (by omega)]
          exact (hinv k (by omega)).1
        · rw [ha1, array_set_get_ne _ _ _ _ _ (by omega), hout1, array_set_get_ne _ _ _ _ _ (by omega)]
          exact (hinv k (by omega)).2
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hi32 : i.val = 32 := by have : ¬ (i.val < 32) := hlt; omega
      apply bytesToList_ext 64 rfl (by simp)
      intro k hk
      by_cases h32 : k < 32
      · rw [List.getElem_append_left (by simp; omega)]
        have ha : (bytesToList a)[k]'(by simp; omega) = u8ToUInt8 (a.val[k]'(by have h : a.val.length = 32 := a.property; omega)) := by
          unfold bytesToList; exact List.getElem_map _
        rw [ha, (hinv k (by omega)).1]
      · rw [List.getElem_append_right (by simp; omega)]
        have hb : (bytesToList b)[k - (bytesToList a).length]'(by simp; omega) =
            u8ToUInt8 (b.val[k - 32]'(by have h : b.val.length = 32 := b.property; omega)) := by
          simp only [bytesToList_len32]; unfold bytesToList; exact List.getElem_map _
        rw [hb]; have := (hinv (k - 32) (by omega)).2
        have hadd : 32 + (k - 32) = k := by omega
        simp only [hadd] at this; rw [this]
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

private theorem blake3ParentCV_of_32 (kw : List UInt32) (a b : Array Std.U8 32#usize) (extra : UInt32) :
    BlincsSpec.blake3ParentCV kw (bytesToList a) (bytesToList b) BlincsSpec.flagKeyed extra =
      BlincsSpec.wordsToBytes (BlincsSpec.blake3CompressCV kw (bytesToList a ++ bytesToList b) 64 0
        (BlincsSpec.flagKeyed ||| BlincsSpec.flagParent ||| extra)) := by
  unfold BlincsSpec.blake3ParentCV
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]

private theorem foldStackCV_snoc (kw : List UInt32) (chunks : List (List UInt8))
    (pref : List (Nat × Nat)) (last : Nat × Nat) (cv : List UInt8) (isRoot : Bool)
    (hp : pref ≠ []) :
    foldStackCV kw chunks (pref ++ [last]) cv isRoot =
      foldStackCV kw chunks pref
        (BlincsSpec.blake3ParentCV kw (subTreeCV kw chunks last.1 last.2 false) cv BlincsSpec.flagKeyed 0) isRoot := by
  induction pref generalizing isRoot with
  | nil => exact absurd rfl hp
  | cons hd tl ih =>
    cases tl with
    | nil => simp [foldStackCV]
    | cons hd2 tl2 =>
      simp only [List.cons_append, foldStackCV]
      rw [← List.cons_append, ih false (by simp)]

theorem rust_finalize_cv_stack_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (chunks : List (List UInt8)) (done : Nat)
    (hdone_pos : 1 ≤ done) (hbound : done + 1 ≤ chunks.length)
    (stack : Array (Array Std.U8 32#usize) 54#usize) (stack_len : Std.Usize)
    (cv : Array Std.U8 32#usize)
    (hstk : CvStackInv (wordsToList kw) chunks done stack stack_len)
    (hcv : bytesToList cv = subTreeCV (wordsToList kw) chunks done 1 false) :
    verified_path.finalize_cv_stack_with B kw stack stack_len cv ⦃ out =>
      bytesToList out = subTreeCV (wordsToList kw) chunks 0 (done + 1) true ⦄ := by
  unfold verified_path.finalize_cv_stack_with
  have ⟨hslen_eq, hslen54, hstk_get⟩ := hstk
  have hbits_ne : bitsOf done ≠ [] := by
    intro heq
    have h0 := bitsOf_sumPow2 done
    rw [heq] at h0; simp [sumPow2] at h0; omega
  have hslen_ge1 : 1 ≤ stack_len.val := by
    rw [hslen_eq]; cases h : bitsOf done with | nil => exact absurd h hbits_ne | cons _ _ => simp
  have hblks_len : (blockOffsets (bitsOf done) 0).length = stack_len.val := by
    rw [blockOffsets_length, hslen_eq]
  have hloop :
      verified_path.finalize_cv_stack_with_loop B kw stack stack_len cv ⦃ cv1 =>
        let blks := blockOffsets (bitsOf done) 0
        foldStackCV (wordsToList kw) chunks blks (subTreeCV (wordsToList kw) chunks done 1 false) true =
          BlincsSpec.blake3ParentCV (wordsToList kw)
            (subTreeCV (wordsToList kw) chunks (blks.getD 0 (0, 0)).1 (blks.getD 0 (0, 0)).2 false)
            (bytesToList cv1) BlincsSpec.flagKeyed BlincsSpec.flagRoot ⦄ := by
    unfold verified_path.finalize_cv_stack_with_loop
    apply loop.spec_decr_nat
      (inv := fun p => 1 ≤ p.1.val ∧ p.1.val ≤ stack_len.val ∧
        foldStackCV (wordsToList kw) chunks (blockOffsets (bitsOf done) 0)
          (subTreeCV (wordsToList kw) chunks done 1 false) true =
        foldStackCV (wordsToList kw) chunks ((blockOffsets (bitsOf done) 0).take p.1.val)
          (bytesToList p.2) true)
      (measure := fun p => p.1.val - 1)
    · intro ⟨sl, cur⟩ ⟨hsl1, hsl_le, hfold⟩
      dsimp only at hsl1 hsl_le hfold
      unfold verified_path.finalize_cv_stack_with_loop.body
      by_cases hgt : sl > 1#usize
      · simp only [hgt, ↓reduceIte]; have hsl_gt1 : 1 < sl.val := hgt
        step as ⟨sl1, hsl1'⟩
        step as ⟨a, ha⟩
        step with rust_pack_pair32_spec a cur as ⟨pair, hpair⟩
        step as ⟨flags, _, hflags_bv⟩
        have hf_eq : u32ToUInt32 flags = BlincsSpec.flagKeyed ||| BlincsSpec.flagParent ||| 0 := by
          apply UInt32.eq_of_toBitVec_eq
          exact hflags_bv.trans (by
            unfold blincs_verify_kernels.KEYED_HASH blincs_verify_kernels.PARENT BlincsSpec.flagKeyed BlincsSpec.flagParent
            decide)
        step with hB.compress_block_spec kw pair 64#u32 0#u64 flags as ⟨next, hnext⟩
        step with rust_words_to_bytes32_spec next as ⟨cv1, hcv1⟩
        have hcv1_eq : bytesToList cv1 =
            BlincsSpec.blake3ParentCV (wordsToList kw) (bytesToList a) (bytesToList cur) BlincsSpec.flagKeyed 0 := by
          rw [blake3ParentCV_of_32, hcv1, hnext, hpair, hf_eq]; rfl
        have htake_split : (blockOffsets (bitsOf done) 0).take sl.val =
            (blockOffsets (bitsOf done) 0).take sl1.val ++ [(blockOffsets (bitsOf done) 0)[sl1.val]'(by omega)] := by
          have hadd : sl.val = sl1.val + 1 := by omega
          rw [hadd]
          have h1 := List.take_succ_eq_append_getElem (l := blockOffsets (bitsOf done) 0) (i := sl1.val) (by omega)
          exact h1
        have hpref_ne : (blockOffsets (bitsOf done) 0).take sl1.val ≠ [] := by
          intro heq
          have hlen := congrArg List.length heq
          rw [List.length_take_of_le (by omega)] at hlen; simp at hlen; omega
        have hget_a : bytesToList a =
            subTreeCV (wordsToList kw) chunks ((blockOffsets (bitsOf done) 0)[sl1.val]'(by omega)).1
              ((blockOffsets (bitsOf done) 0)[sl1.val]'(by omega)).2 false := by
          rw [ha]
          have := hstk_get sl1.val (by omega)
          rw [List.getD_eq_getElem _ _ (by omega)] at this; exact this
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hfold, htake_split, foldStackCV_snoc _ _ _ _ _ _ hpref_ne, hcv1_eq, hget_a]
      · simp only [hgt, ↓reduceIte]; apply wp_ok; dsimp only
        have hsl_eq1 : sl.val = 1 := by have : ¬ (1 < sl.val) := hgt; omega
        rw [hsl_eq1] at hfold
        have htake1 : (blockOffsets (bitsOf done) 0).take 1 = [(blockOffsets (bitsOf done) 0).getD 0 (0, 0)] := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2; have hi0 : i = 0 := by simp at h2; exact h2
            subst hi0; simp
        rw [htake1] at hfold; simpa [foldStackCV] using hfold
    · refine ⟨hslen_ge1, Nat.le_refl _, ?_⟩
      rw [← hblks_len, List.take_length, hcv]
  step with hloop as ⟨cv1, hcv1_fold⟩
  step as ⟨a0, ha0⟩
  step with rust_pack_pair32_spec a0 cv1 as ⟨root_pair, hroot_pair⟩
  step as ⟨f1, _, hf1_bv⟩; step as ⟨f2, _, hf2_bv⟩
  have hf2_eq : u32ToUInt32 f2 = BlincsSpec.flagKeyed ||| BlincsSpec.flagParent ||| BlincsSpec.flagRoot := by
    apply UInt32.eq_of_toBitVec_eq
    exact (hf2_bv.trans (congrArg (· ||| blincs_verify_kernels.ROOT.bv) hf1_bv)).trans (by
      unfold blincs_verify_kernels.KEYED_HASH blincs_verify_kernels.PARENT blincs_verify_kernels.ROOT
        BlincsSpec.flagKeyed BlincsSpec.flagParent BlincsSpec.flagRoot
      decide)
  step with hB.compress_block_spec kw root_pair 64#u32 0#u64 f2 as ⟨root_cv, hroot_cv⟩
  step with rust_words_to_bytes32_spec root_cv as ⟨out, hout⟩
  have ha0_eq : bytesToList a0 =
      subTreeCV (wordsToList kw) chunks ((blockOffsets (bitsOf done) 0).getD 0 (0, 0)).1
        ((blockOffsets (bitsOf done) 0).getD 0 (0, 0)).2 false := by
    rw [ha0]; exact hstk_get 0 (by omega)
  have hout_eq : bytesToList out =
      BlincsSpec.blake3ParentCV (wordsToList kw) (bytesToList a0) (bytesToList cv1)
        BlincsSpec.flagKeyed BlincsSpec.flagRoot := by
    rw [blake3ParentCV_of_32, hout, hroot_cv, hroot_pair, hf2_eq]; rfl
  rw [hout_eq, ha0_eq, ← hcv1_fold]
  have hfold_main := subTreeCV_fold_decr (wordsToList kw) chunks (bitsOf done) 0
    (bitsOf_strict_decr done) (by rw [bitsOf_sumPow2]; omega) hbits_ne true
  simpa [bitsOf_sumPow2] using hfold_main

private theorem u64_and1_val (x : Std.U64) : (x &&& 1#u64).val = x.val % 2 := by
  have h : (x &&& 1#u64).bv.toNat = x.bv.toNat % 2 := by
    change (x.bv &&& 1#64).toNat = x.bv.toNat % 2
    rw [BitVec.toNat_and]
    change x.bv.toNat &&& 1 = x.bv.toNat % 2
    exact Nat.and_one_is_mod x.bv.toNat
  exact h

private theorem u64_shr1_val (x : Std.U64) : (x >>> 1#i32) ⦃ y => y.val = x.val / 2 ⦄ := by
  step as ⟨y, hy, _⟩; exact hy

theorem rust_push_cv_merge_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (chunks : List (List UInt8)) (q b : Nat)
    (hnext_lt54 : (q + 1) * 2 ^ b < 2 ^ 54)
    (hbound : (q + 1) * 2 ^ b ≤ chunks.length)
    (stack : Array (Array Std.U8 32#usize) 54#usize) (stack_len : Std.Usize)
    (cv : Array Std.U8 32#usize) (merge_count : Std.U64)
    (hmc : merge_count.val = q + 1)
    (hstk : CvStackInv (wordsToList kw) chunks (q * 2 ^ b) stack stack_len)
    (hcv : bytesToList cv = subTreeCV (wordsToList kw) chunks (q * 2 ^ b) (2 ^ b) false) :
    verified_path.push_cv_merge_with B kw stack stack_len cv merge_count ⦃ r =>
      CvStackInv (wordsToList kw) chunks ((q + 1) * 2 ^ b) r.2 r.1 ⦄ := by
  unfold verified_path.push_cv_merge_with
  have hmax := usize_max_ge
  have ⟨hslen_eq, hslen54, hstk_get⟩ := hstk
  have hbits_init : bitsOf (q * 2 ^ b) = bitsOfAux q b := bitsOf_mul_pow2 q b
  have hbits_target : bitsOf ((q + 1) * 2 ^ b) = bitsOfAux (q + 1) b := bitsOf_mul_pow2 (q + 1) b
  have htarget_len : (bitsOf ((q + 1) * 2 ^ b)).length ≤ 54 := bitsOf_len_le _ 54 hnext_lt54
  have hloop :
      verified_path.push_cv_merge_with_loop B kw stack cv merge_count stack_len ⦃ p =>
        ∃ (m e : Nat) (_ : p.2.val ≤ stack_len.val),
          m % 2 = 0 ∧
          (m + 1) * 2 ^ e = (q + 1) * 2 ^ b ∧
          bitsOfAux (m + 1) e = bitsOf ((q + 1) * 2 ^ b) ∧
          p.2.val = (bitsOfAux m e).length ∧
          bytesToList p.1 = subTreeCV (wordsToList kw) chunks (m * 2 ^ e) (2 ^ e) false ∧
          ∀ k (hk : k < p.2.val),
            let blk := (blockOffsets (bitsOfAux m e) 0).getD k (0, 0)
            bytesToList (stack.val[k]'(by have h : stack.val.length = 54 := stack.property; omega)) =
              subTreeCV (wordsToList kw) chunks blk.1 blk.2 false ⦄ := by
    unfold verified_path.push_cv_merge_with_loop
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (m e : Nat) (_ : s.2.2.val ≤ stack_len.val),
        s.2.1.val = m + 1 ∧
        (m + 1) * 2 ^ e = (q + 1) * 2 ^ b ∧
        bitsOfAux (m + 1) e = bitsOf ((q + 1) * 2 ^ b) ∧
        s.2.2.val = (bitsOfAux m e).length ∧
        bytesToList s.1 = subTreeCV (wordsToList kw) chunks (m * 2 ^ e) (2 ^ e) false ∧
        ∀ k (hk : k < s.2.2.val),
          let blk := (blockOffsets (bitsOfAux m e) 0).getD k (0, 0)
          bytesToList (stack.val[k]'(by have h : stack.val.length = 54 := stack.property; omega)) =
            subTreeCV (wordsToList kw) chunks blk.1 blk.2 false)
      (measure := fun s => s.2.1.val)
    · intro ⟨cur, mc, sl⟩ ⟨m, e, hsl_le, hmc_m, hmul, hbits_eq, hsl_len, hcur_cv, hstk_m⟩
      dsimp only at hsl_le hmc_m hmul hbits_eq hsl_len hcur_cv hstk_m
      unfold verified_path.push_cv_merge_with_loop.body
      step as ⟨bit, hbit, _⟩
      have hbit_mod : bit.val = (m + 1) % 2 := by rw [hbit, u64_and1_val, hmc_m]
      by_cases hzero : bit = 0#u64
      · simp only [hzero, ↓reduceIte]
        have hm_odd : m % 2 = 1 := by
          have : bit.val = 0 := congrArg UScalar.val hzero; omega
        have ⟨hbits_m, hbits_succ⟩ := bitsOfAux_succ_odd m e hm_odd
        have hlen_split : (bitsOfAux m e).length = (bitsOfAux (m / 2) (e + 1)).length + 1 := by
          rw [hbits_m]; simp
        have hsl_pos : 1 ≤ sl.val := by omega
        step as ⟨sl1, hsl1⟩
        step as ⟨a, ha⟩
        step with rust_pack_pair32_spec a cur as ⟨pair, hpair⟩
        step as ⟨flags, _, hflags_bv⟩
        have hf_eq : u32ToUInt32 flags = BlincsSpec.flagKeyed ||| BlincsSpec.flagParent ||| 0 := by
          apply UInt32.eq_of_toBitVec_eq
          exact hflags_bv.trans (by
            unfold blincs_verify_kernels.KEYED_HASH blincs_verify_kernels.PARENT BlincsSpec.flagKeyed BlincsSpec.flagParent
            decide)
        step with hB.compress_block_spec kw pair 64#u32 0#u64 flags as ⟨next, hnext⟩
        step with rust_words_to_bytes32_spec next as ⟨cv1, hcv1⟩
        step with u64_shr1_val mc as ⟨mc1, hmc1⟩
        have hbo_split : blockOffsets (bitsOfAux m e) 0 =
            blockOffsets (bitsOfAux (m / 2) (e + 1)) 0 ++ [((m / 2) * 2 ^ (e + 1), 2 ^ e)] := by
          rw [hbits_m, blockOffsets_append, Nat.zero_add, bitsOfAux_sumPow2]; rfl
        have hbo_pref_len : (blockOffsets (bitsOfAux (m / 2) (e + 1)) 0).length = sl1.val := by
          rw [blockOffsets_length]; omega
        have ha_cv : bytesToList a = subTreeCV (wordsToList kw) chunks ((m / 2) * 2 ^ (e + 1)) (2 ^ e) false := by
          rw [ha]
          have hget := hstk_m sl1.val (by omega)
          rw [hbo_split] at hget
          have hgd : (blockOffsets (bitsOfAux (m / 2) (e + 1)) 0 ++ [((m / 2) * 2 ^ (e + 1), 2 ^ e)]).getD sl1.val (0, 0) =
              ((m / 2) * 2 ^ (e + 1), 2 ^ e) := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
            simp [hbo_pref_len]
          rw [hgd] at hget; exact hget
        have hm_mul_eq : m * 2 ^ e = (m / 2) * 2 ^ (e + 1) + 2 ^ e := by
          have hm_eq : m = 2 * (m / 2) + 1 := by omega
          calc m * 2 ^ e = (2 * (m / 2) + 1) * 2 ^ e := congrArg (· * 2 ^ e) hm_eq
            _ = (m / 2) * (2 ^ e * 2) + 2 ^ e := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 (m / 2), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ e)]
            _ = (m / 2) * 2 ^ (e + 1) + 2 ^ e := by rw [Nat.pow_succ]
        have hmul_next : (m / 2 + 1) * 2 ^ (e + 1) = (q + 1) * 2 ^ b := by
          have hm1 : m + 1 = (m / 2 + 1) * 2 := by omega
          calc (m / 2 + 1) * 2 ^ (e + 1) = (m / 2 + 1) * (2 * 2 ^ e) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2]
            _ = ((m / 2 + 1) * 2) * 2 ^ e := by rw [Nat.mul_assoc]
            _ = (m + 1) * 2 ^ e := by rw [← hm1]
            _ = (q + 1) * 2 ^ b := hmul
        have hcv1_eq : bytesToList cv1 = subTreeCV (wordsToList kw) chunks ((m / 2) * 2 ^ (e + 1)) (2 ^ (e + 1)) false := by
          rw [hcv1, hnext, hpair, hf_eq]
          have hp := blake3ParentCV_of_32 (wordsToList kw) a cur 0
          change BlincsSpec.wordsToBytes (BlincsSpec.blake3CompressCV (wordsToList kw) (bytesToList a ++ bytesToList cur) 64 0 (BlincsSpec.flagKeyed ||| BlincsSpec.flagParent ||| 0)) = _
          rw [← hp, ha_cv, hcur_cv, hm_mul_eq, ← subTreeCV_pow2_split]
          have hle : (m / 2) * 2 ^ (e + 1) + 2 ^ (e + 1) = (m / 2 + 1) * 2 ^ (e + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        refine ⟨⟨m / 2, e + 1, by omega, by omega, hmul_next, hbits_succ.symm.trans hbits_eq, by omega, hcv1_eq, ?_⟩, by omega⟩
        intro k hk
        have hget := hstk_m k (by omega)
        rw [hbo_split] at hget
        have hgd : (blockOffsets (bitsOfAux (m / 2) (e + 1)) 0 ++ [((m / 2) * 2 ^ (e + 1), 2 ^ e)]).getD k (0, 0) =
            (blockOffsets (bitsOfAux (m / 2) (e + 1)) 0).getD k (0, 0) := by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
              List.getElem_append_left (by omega)]
        rw [hgd] at hget; exact hget
      · simp only [hzero, ↓reduceIte]; apply wp_ok; dsimp only
        have hm_even : m % 2 = 0 := by
          have : bit.val ≠ 0 := fun h0 => hzero (UScalar.eq_of_val_eq h0)
          omega
        exact ⟨m, e, hsl_le, hm_even, hmul, hbits_eq, hsl_len, hcur_cv, hstk_m⟩
    · refine ⟨q, b, Nat.le_refl _, hmc, rfl, hbits_target.symm, by rw [hslen_eq, hbits_init], hcv, ?_⟩
      intro k hk; simpa [hbits_init] using hstk_get k hk
  step with hloop as ⟨cv1, len, m, e, hlen_le, hm_even, hmul, hbits_eq, hlen_eq, hcv1_eq, hstk_m⟩
  have hbits_final : bitsOf ((q + 1) * 2 ^ b) = bitsOfAux m e ++ [e] := by
    rw [← hbits_eq, bitsOfAux_succ_even m e hm_even]
  have hlen_lt54 : len.val + 1 ≤ 54 := by
    have : (bitsOf ((q + 1) * 2 ^ b)).length = len.val + 1 := by rw [hbits_final]; simp [hlen_eq]
    omega
  step as ⟨stack1, hstack1⟩
  step as ⟨len1, hlen1⟩
  refine ⟨by rw [hbits_final]; simp [hlen1, hlen_eq], by omega, ?_⟩
  intro k hk
  have hbo_final : blockOffsets (bitsOf ((q + 1) * 2 ^ b)) 0 =
      blockOffsets (bitsOfAux m e) 0 ++ [(m * 2 ^ e, 2 ^ e)] := by
    rw [hbits_final, blockOffsets_append, Nat.zero_add, bitsOfAux_sumPow2]; rfl
  have hbo_len : (blockOffsets (bitsOfAux m e) 0).length = len.val := by rw [blockOffsets_length]; omega
  rw [hbo_final]
  by_cases hkeq : k = len.val
  · subst hkeq
    rw [hstack1, array_set_get_self]
    have hgd : (blockOffsets (bitsOfAux m e) 0 ++ [(m * 2 ^ e, 2 ^ e)]).getD len.val (0, 0) = (m * 2 ^ e, 2 ^ e) := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]; simp [hbo_len]
    rw [hgd]; exact hcv1_eq
  · rw [hstack1, array_set_get_ne _ _ _ _ _ (by omega)]
    have hgd : (blockOffsets (bitsOfAux m e) 0 ++ [(m * 2 ^ e, 2 ^ e)]).getD k (0, 0) =
        (blockOffsets (bitsOfAux m e) 0).getD k (0, 0) := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
          List.getElem_append_left (by omega)]
    rw [hgd]; exact hstk_m k (by omega)

theorem rust_reduce_pow2_cvs_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (chunks : List (List UInt8)) (base m b : Nat)
    (hm : m ≤ 7) (hbound : base + 2 ^ (m + b) ≤ chunks.length)
    (cvs : Array (Array Std.U8 32#usize) 128#usize)
    (next : Array (Array Std.U8 32#usize) 64#usize) (count : Std.Usize)
    (hcount : count.val = 2 ^ m)
    (hinit : ∀ j (hj : j < 2 ^ m),
      bytesToList (cvs.val[j]'(by have h : cvs.val.length = 128 := cvs.property; have : 2 ^ m ≤ 128 := Nat.pow_le_pow_right (by decide) hm; omega)) =
        subTreeCV (wordsToList kw) chunks (base + j * 2 ^ b) (2 ^ b) false) :
    verified_path.reduce_pow2_cvs_with B kw cvs next count ⦃ r =>
      bytesToList r.1 = subTreeCV (wordsToList kw) chunks base (2 ^ (m + b)) false ∧
      ∀ j (_hj1 : count.val ≤ j) (hj2 : j < 128),
        r.2.1.val[j]'(by have h : r.2.1.val.length = 128 := r.2.1.property; omega) =
          cvs.val[j]'(by have h : cvs.val.length = 128 := cvs.property; omega) ⦄ := by
  unfold verified_path.reduce_pow2_cvs_with
  have hmax := usize_max_ge
  have hloop :
      verified_path.reduce_pow2_cvs_with_loop0 B kw cvs next count ⦃ p =>
        bytesToList (p.1.val[0]'(by have h : p.1.val.length = 128 := p.1.property; omega)) =
          subTreeCV (wordsToList kw) chunks base (2 ^ (m + b)) false ∧
        ∀ j (hj1 : count.val ≤ j) (hj2 : j < 128),
          p.1.val[j]'(by have h : p.1.val.length = 128 := p.1.property; omega) =
            cvs.val[j]'(by have h : cvs.val.length = 128 := cvs.property; omega) ⦄ := by
    unfold verified_path.reduce_pow2_cvs_with_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (r e : Nat) (hr7 : r ≤ 7),
        r + e = m + b ∧ s.2.2.val = 2 ^ r ∧ s.2.2.val ≤ count.val ∧
        (∀ j (hj : j < 2 ^ r),
          bytesToList (s.1.val[j]'(by have h : s.1.val.length = 128 := s.1.property; have : 2 ^ r ≤ 128 := Nat.pow_le_pow_right (n := 2) (by decide) hr7; omega)) =
            subTreeCV (wordsToList kw) chunks (base + j * 2 ^ e) (2 ^ e) false) ∧
        (∀ j (hj1 : count.val ≤ j) (hj2 : j < 128),
          s.1.val[j]'(by have h : s.1.val.length = 128 := s.1.property; omega) =
            cvs.val[j]'(by have h : cvs.val.length = 128 := cvs.property; omega)))
      (measure := fun s => s.2.2.val)
    · intro ⟨c, nx, cur⟩ ⟨r, e, hr7, hre, hcur, hcur_le, hc, hpres⟩
      dsimp only at hr7 hre hcur hcur_le hc hpres
      unfold verified_path.reduce_pow2_cvs_with_loop0.body
      by_cases hgt : cur > 1#usize
      · simp only [hgt, ↓reduceIte]
        have hr_pos : 1 ≤ r := by
          by_contra hr0; have h0 : r = 0 := by omega
          subst h0; have : 1 < cur.val := hgt; simp at hcur; omega
        have hr_pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
          have : r = (r - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
        have h2r_le : 2 ^ r ≤ 128 := Nat.pow_le_pow_right (n := 2) (by decide) hr7
        have h2r1_le : 2 ^ (r - 1) ≤ 64 := by
          have : 2 * 2 ^ (r - 1) ≤ 128 := by omega
          omega
        step as ⟨half, hhalf⟩
        have hhalf_pow : half.val = 2 ^ (r - 1) := by omega
        step as ⟨s_in, hs_in, hsin_len⟩
        step as ⟨s_out, index_mut_back, hs_out, hsout_len, hback⟩
        have hsin_vlen : s_in.val.length = cur.val := hsin_len
        have hsout_vlen : s_out.val.length = half.val := hsout_len
        step with hB.hash_adjacent_parents_spec kw s_in blincs_verify_kernels.KEYED_HASH s_out
          (by omega) as ⟨s2, hs2_len, hs2_get⟩
        let nx1 := index_mut_back s2
        have hnx1_get : ∀ j (hj : j < half.val),
            bytesToList (nx1.val[j]'(by have h : nx1.val.length = 64 := nx1.property; omega)) =
              subTreeCV (wordsToList kw) chunks (base + j * 2 ^ (e + 1)) (2 ^ (e + 1)) false := by
          intro j hj
          have hval : nx1.val[j]'(by have h : nx1.val.length = 64 := nx1.property; omega) =
              s2.val[j]'(by omega) := by
            have h1 := hback s2
            have hj_lt_nx : j < nx.val.length := by have h : nx.val.length = 64 := nx.property; omega
            have hget := List.getElem_setSlice!_middle nx.val s2.val 0 j (by omega)
            have hopt := congrArg (fun l => l[j]?) h1
            rw [List.getElem?_eq_getElem (by have h : nx1.val.length = 64 := nx1.property; omega : j < nx1.val.length),
                List.getElem?_eq_getElem (by rw [List.length_setSlice!]; exact hj_lt_nx)] at hopt
            exact (Option.some.inj hopt).trans (by rw [hget]; rfl)
          rw [hval, hs2_get j (by omega)]
          have hslice_eq : ∀ idx (hidx : idx < cur.val),
              s_in.val[idx]'(by omega) = c.val[idx]'(by have h : c.val.length = 128 := c.property; omega) := by
            intro idx hidx
            have hcs : c.to_slice.val = c.val := by simp [Array.to_slice]
            have h1 := congrArg (fun l => l[idx]?) (hs_in.trans (by rw [hcs]))
            rw [List.getElem?_eq_getElem (by omega : idx < s_in.val.length)] at h1
            simp only [List.slice, List.drop_zero, Nat.sub_zero, List.getElem?_take_of_lt hidx] at h1
            rw [List.getElem?_eq_getElem (by have h : c.val.length = 128 := c.property; omega : idx < c.val.length)] at h1
            exact Option.some.inj h1
          rw [hslice_eq (2 * j) (by omega), hslice_eq (2 * j + 1) (by omega),
              hc (2 * j) (by omega), hc (2 * j + 1) (by omega)]
          have hkf : u32ToUInt32 blincs_verify_kernels.KEYED_HASH = BlincsSpec.flagKeyed := by
            apply UInt32.eq_of_toBitVec_eq; unfold blincs_verify_kernels.KEYED_HASH BlincsSpec.flagKeyed; decide
          rw [hkf]
          have h2j : base + (2 * j) * 2 ^ e = base + j * 2 ^ (e + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, ← Nat.mul_assoc, Nat.mul_comm j 2]
          have h2j1 : base + (2 * j + 1) * 2 ^ e = base + j * 2 ^ (e + 1) + 2 ^ e := by
            rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, h2j]
          have hsub_bd : base + j * 2 ^ (e + 1) + 2 ^ (e + 1) ≤ chunks.length := by
            have hj1 : j + 1 ≤ 2 ^ (r - 1) := by omega
            have hmul_le : (j + 1) * 2 ^ (e + 1) ≤ 2 ^ (r - 1) * 2 ^ (e + 1) := Nat.mul_le_mul_right _ hj1
            rw [← Nat.pow_add, show (r - 1) + (e + 1) = m + b by omega] at hmul_le
            rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega
          rw [h2j, h2j1, ← subTreeCV_pow2_split (wordsToList kw) chunks (base + j * 2 ^ (e + 1)) e hsub_bd]
        have hcopy :
            verified_path.reduce_pow2_cvs_with_loop0_loop0 c nx1 half 0#usize ⦃ c1 =>
              (∀ j (hj : j < half.val),
                bytesToList (c1.val[j]'(by have h : c1.val.length = 128 := c1.property; omega)) =
                  subTreeCV (wordsToList kw) chunks (base + j * 2 ^ (e + 1)) (2 ^ (e + 1)) false) ∧
              (∀ j (hj1 : count.val ≤ j) (hj2 : j < 128),
                c1.val[j]'(by have h : c1.val.length = 128 := c1.property; omega) =
                  cvs.val[j]'(by have h : cvs.val.length = 128 := cvs.property; omega)) ⦄ := by
          unfold verified_path.reduce_pow2_cvs_with_loop0_loop0
          apply loop.spec_decr_nat
            (inv := fun p => ∃ (hk : p.2.val ≤ half.val),
              (∀ j (hj : j < p.2.val),
                bytesToList (p.1.val[j]'(by have h : p.1.val.length = 128 := p.1.property; omega)) =
                  subTreeCV (wordsToList kw) chunks (base + j * 2 ^ (e + 1)) (2 ^ (e + 1)) false) ∧
              (∀ j (hj1 : count.val ≤ j) (hj2 : j < 128),
                p.1.val[j]'(by have h : p.1.val.length = 128 := p.1.property; omega) =
                  cvs.val[j]'(by have h : cvs.val.length = 128 := cvs.property; omega)))
            (measure := fun p => half.val - p.2.val)
          · intro ⟨c', k⟩ ⟨hk, hinv, hpr⟩
            dsimp only at hk hinv hpr
            unfold verified_path.reduce_pow2_cvs_with_loop0_loop0.body
            by_cases hlt : k < half
            · simp only [hlt, ↓reduceIte]; have hkv : k.val < half.val := hlt
              step as ⟨a, ha⟩; step as ⟨a1, ha1⟩; step as ⟨k1, hk1⟩
              refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
              · intro j hj
                by_cases hjk : j = k.val
                · subst hjk; rw [ha1, array_set_get_self, ha]; exact hnx1_get k.val hkv
                · rw [ha1, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
              · intro j hj1 hj2
                rw [ha1, array_set_get_ne _ _ _ _ _ (by omega)]; exact hpr j hj1 hj2
            · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
              have hkeq : k.val = half.val := by have : ¬ (k.val < half.val) := hlt; omega
              exact ⟨fun j hj => hinv j (by omega), hpr⟩
          · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j), hpres⟩
        step with hcopy as ⟨c1, hc1, hc1_pres⟩
        have hlt_cur : half.val < cur.val := by
          have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
          omega
        refine ⟨⟨r - 1, e + 1, by omega, by omega, hhalf_pow, by omega, ?_, hc1_pres⟩, hlt_cur⟩
        intro j hj; exact hc1 j (by omega)
      · simp only [hgt, ↓reduceIte]; apply wp_ok; dsimp only
        have hr0 : r = 0 := by
          by_contra hne
          have h1 : 1 ≤ r := by omega
          have h2 : 2 ≤ 2 ^ r := by
            have := Nat.pow_le_pow_right (n := 2) (by decide) h1; simpa using this
          have hnot : ¬ (1 < cur.val) := hgt; omega
        subst hr0
        have he_eq : e = m + b := by omega
        have := hc 0 (by simp)
        exact ⟨by simpa [he_eq] using this, hpres⟩
    · refine ⟨m, b, hm, rfl, hcount, Nat.le_refl _, hinit, fun j _ _ => rfl⟩
  step with hloop as ⟨cvs1, next1, hcvs1, hcvs1_pres⟩
  step as ⟨a, ha⟩
  exact ⟨by rw [ha]; exact hcvs1, hcvs1_pres⟩

theorem rust_reduce_128_to_16_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (chunks : List (List UInt8)) (base : Nat) (hbound : base + 128 ≤ chunks.length)
    (cvs : Array (Array Std.U8 32#usize) 128#usize)
    (mid64 : Array (Array Std.U8 32#usize) 64#usize)
    (mid32 : Array (Array Std.U8 32#usize) 32#usize)
    (out16 : Slice (Array Std.U8 32#usize)) (hout16 : out16.val.length = 16)
    (hinit : ∀ j (hj : j < 128),
      bytesToList (cvs.val[j]'(by have h : cvs.val.length = 128 := cvs.property; omega)) =
        subTreeCV (wordsToList kw) chunks (base + j) 1 false) :
    verified_path.reduce_128_to_16_with B kw cvs mid64 mid32 out16 ⦃ r =>
      ∃ (hlen : r.2.2.val.length = 16),
        ∀ j (hj : j < 16),
          bytesToList (r.2.2.val[j]'(by omega)) =
            subTreeCV (wordsToList kw) chunks (base + j * 8) 8 false ⦄ := by
  unfold verified_path.reduce_128_to_16_with
  have hkf : u32ToUInt32 blincs_verify_kernels.KEYED_HASH = BlincsSpec.flagKeyed := by
    apply UInt32.eq_of_toBitVec_eq; unfold blincs_verify_kernels.KEYED_HASH BlincsSpec.flagKeyed; decide
  have hcvs_len : cvs.val.length = 128 := cvs.property
  have hmid64_len : mid64.val.length = 64 := mid64.property
  have hmid32_len : mid32.val.length = 32 := mid32.property
  step as ⟨s, hs⟩
  step as ⟨s1, b1, hs1, hb1⟩
  have hs1_len : s1.val.length = 64 := by rw [hs1, hmid64_len]
  step with hB.hash_adjacent_parents_spec kw s blincs_verify_kernels.KEYED_HASH s1 (by simp [hs, hcvs_len, hs1_len]) as ⟨s2, hs2_len, hs2_get⟩
  let m64 := b1 s2
  have hm64_val : m64.val = s2.val := by
    rw [show m64 = b1 s2 from rfl, hb1]
    exact Array.from_slice_val mid64 s2 (by show s2.val.length = 64; omega)
  step as ⟨s3, hs3⟩
  step as ⟨s4, b2, hs4, hb2⟩
  have hs4_len : s4.val.length = 32 := by rw [hs4, hmid32_len]
  have hm64_len : m64.val.length = 64 := m64.property
  step with hB.hash_adjacent_parents_spec kw s3 blincs_verify_kernels.KEYED_HASH s4 (by simp [hs3, hs4_len]) as ⟨s5, hs5_len, hs5_get⟩
  let m32 := b2 s5
  have hm32_val : m32.val = s5.val := by
    rw [show m32 = b2 s5 from rfl, hb2]
    exact Array.from_slice_val mid32 s5 (by show s5.val.length = 32; omega)
  have hm32_len : m32.val.length = 32 := m32.property
  step as ⟨s6, hs6⟩
  step with hB.hash_adjacent_parents_spec kw s6 blincs_verify_kernels.KEYED_HASH out16 (by simp [hs6, hout16]) as ⟨o16, ho16_len, ho16_get⟩
  have h64_get : ∀ j (hj : j < 64),
      bytesToList (m64.val[j]'(by omega)) =
        subTreeCV (wordsToList kw) chunks (base + j * 2) 2 false := by
    intro j hj
    have h1 := hs2_get j (by omega)
    have hidx : m64.val[j]'(by omega) = s2.val[j]'(by omega) := by simp [hm64_val]
    rw [hidx, h1, hkf]
    have h0 := hinit (2 * j) (by omega); have h2 := hinit (2 * j + 1) (by omega)
    have hs2j : s.val[2 * j]'(by simp [hs, hcvs_len]; omega) = cvs.val[2 * j]'(by omega) := by simp [hs]
    have hs2j1 : s.val[2 * j + 1]'(by simp [hs, hcvs_len]; omega) = cvs.val[2 * j + 1]'(by omega) := by simp [hs]
    rw [hs2j, hs2j1, h0, h2]
    have hsp := subTreeCV_pow2_split (wordsToList kw) chunks (base + j * 2) 0 (by omega)
    simpa [show base + 2 * j = base + j * 2 by omega, show base + (2 * j + 1) = base + j * 2 + 1 by omega] using hsp.symm
  have h32_get : ∀ j (hj : j < 32),
      bytesToList (m32.val[j]'(by omega)) =
        subTreeCV (wordsToList kw) chunks (base + j * 4) 4 false := by
    intro j hj
    have h1 := hs5_get j (by omega)
    have hidx : m32.val[j]'(by omega) = s5.val[j]'(by omega) := by simp [hm32_val]
    rw [hidx, h1, hkf]
    have h0 := h64_get (2 * j) (by omega); have h2 := h64_get (2 * j + 1) (by omega)
    have hs2j : s3.val[2 * j]'(by simp [hs3]; omega) = m64.val[2 * j]'(by omega) := by simp [hs3]; rfl
    have hs2j1 : s3.val[2 * j + 1]'(by simp [hs3]; omega) = m64.val[2 * j + 1]'(by omega) := by simp [hs3]; rfl
    rw [hs2j, hs2j1, h0, h2]
    have hsp := subTreeCV_pow2_split (wordsToList kw) chunks (base + j * 4) 1 (by omega)
    simpa [show base + 2 * j * 2 = base + j * 4 by omega, show base + (2 * j + 1) * 2 = base + j * 4 + 2 by omega] using hsp.symm
  refine ⟨by omega, ?_⟩
  intro j hj
  rw [ho16_get j (by omega), hkf]
  have h0 := h32_get (2 * j) (by omega); have h2 := h32_get (2 * j + 1) (by omega)
  have hs2j : s6.val[2 * j]'(by simp [hs6]; omega) = m32.val[2 * j]'(by omega) := by simp [hs6]; rfl
  have hs2j1 : s6.val[2 * j + 1]'(by simp [hs6]; omega) = m32.val[2 * j + 1]'(by omega) := by simp [hs6]; rfl
  rw [hs2j, hs2j1, h0, h2]
  have hsp := subTreeCV_pow2_split (wordsToList kw) chunks (base + j * 8) 2 (by omega)
  simpa [show base + 2 * j * 4 = base + j * 8 by omega, show base + (2 * j + 1) * 4 = base + j * 8 + 4 by omega] using hsp.symm

theorem rust_hash_chunk_slice_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (data : Slice Std.U8) (off len : Std.Usize) (ctr : Std.U64) (extra : Std.U32)
    (hlen_pos : 1 ≤ len.val) (hlen_le : len.val ≤ 1024)
    (hbound : off.val + len.val ≤ data.val.length) :
    verified_path.hash_chunk_slice_with B kw data off len ctr extra ⦃ out =>
      bytesToList out = BlincsSpec.blake3ChunkCV (wordsToList kw)
        (((sliceToList data).drop off.val).take len.val) (u64ToUInt64 ctr)
        BlincsSpec.flagKeyed (u32ToUInt32 extra) ⦄ := by
  unfold verified_path.hash_chunk_slice_with
  have hmax := usize_max_ge
  let chunk := ((sliceToList data).drop off.val).take len.val
  have hchunk_len : chunk.length = len.val := by
    simp [chunk, sliceToList, List.length_take, List.length_drop]; omega
  have hchunk_get : ∀ i (hi : i < len.val),
      chunk[i]'(by omega) = u8ToUInt8 (data.val[off.val + i]'(by omega)) := by
    intro i hi; simp [chunk, sliceToList]
  have hloop0 :
      verified_path.hash_chunk_slice_with_loop0 B data off len ctr kw 0#usize 0#usize ⦃ p =>
        p.2.1.val < len.val ∧ len.val ≤ p.2.1.val + 64 ∧ (p.2.2.val = 0 ↔ p.2.1.val = 0) ∧
        BlincsSpec.blake3ChunkBlocks (wordsToList kw) chunk (u64ToUInt64 ctr)
          BlincsSpec.flagKeyed (u32ToUInt32 extra) true =
        BlincsSpec.blake3ChunkBlocks (wordsToList p.1) (chunk.drop p.2.1.val) (u64ToUInt64 ctr)
          BlincsSpec.flagKeyed (u32ToUInt32 extra) (decide (p.2.2.val = 0)) ⦄ := by
    unfold verified_path.hash_chunk_slice_with_loop0
    apply loop.spec_decr_nat
      (inv := fun s => s.2.1.val < len.val ∧ (s.2.2.val = 0 ↔ s.2.1.val = 0) ∧ s.2.2.val ≤ s.2.1.val ∧
        BlincsSpec.blake3ChunkBlocks (wordsToList kw) chunk (u64ToUInt64 ctr)
          BlincsSpec.flagKeyed (u32ToUInt32 extra) true =
        BlincsSpec.blake3ChunkBlocks (wordsToList s.1) (chunk.drop s.2.1.val) (u64ToUInt64 ctr)
          BlincsSpec.flagKeyed (u32ToUInt32 extra) (decide (s.2.2.val = 0)))
      (measure := fun s => len.val - s.2.1.val)
    · intro ⟨cv, pos, bidx⟩ ⟨hpos_lt, hbidx0, hbidx_le, hcb⟩
      dsimp only at hpos_lt hbidx0 hbidx_le hcb
      unfold verified_path.hash_chunk_slice_with_loop0.body
      step as ⟨pos64, hpos64⟩
      by_cases hlt : pos64 < len
      · simp only [hlt, ↓reduceIte]; have hpos64_lt : pos.val + 64 < len.val := by have : pos64.val < len.val := hlt; omega
        step as ⟨base, hbase⟩
        have hblk :
            verified_path.hash_chunk_slice_with_loop0_loop0 data (Array.repeat 64#usize 0#u8) base 0#usize ⦃ blk1 =>
              bytesToList blk1 = (chunk.drop pos.val).take 64 ⦄ := by
          unfold verified_path.hash_chunk_slice_with_loop0_loop0
          apply loop.spec_decr_nat
            (inv := fun p => ∃ (hj : p.2.val ≤ 64),
              ∀ k (hk : k < p.2.val),
                p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
                  data.val[base.val + k]'(by omega))
            (measure := fun p => 64 - p.2.val)
          · intro ⟨blk, j⟩ ⟨hj, hinv⟩
            dsimp only at hj hinv
            unfold verified_path.hash_chunk_slice_with_loop0_loop0.body
            by_cases hjl : j < 64#usize
            · simp only [hjl, ↓reduceIte]; have hjv : j.val < 64 := hjl
              step as ⟨idx, hidx⟩; step as ⟨b, hb⟩; step as ⟨blk', hblk'⟩; step as ⟨j1, hj1⟩
              refine ⟨⟨by omega, ?_⟩, by omega⟩
              intro k hk
              by_cases hkj : k = j.val
              · subst hkj; rw [hblk', array_set_get_self, hb]; simp [hidx]
              · rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv k (by omega)
            · simp only [hjl, ↓reduceIte]; apply wp_ok; dsimp only
              have hj64 : j.val = 64 := by have : ¬ (j.val < 64) := hjl; omega
              apply bytesToList_ext 64 rfl (by rw [List.length_take, List.length_drop]; omega)
              intro k hk
              rw [hinv k (by omega), List.getElem_take, List.getElem_drop, hchunk_get (pos.val + k) (by omega)]
              simp [hbase, Nat.add_assoc]
          · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
        step with hblk as ⟨blk1, hblk1⟩
        have hflag_eq : ∀ i1 : Std.U32,
            i1 = (if bidx = 0#usize then blincs_verify_kernels.CHUNK_START else 0#u32) →
            ∀ f : Std.U32, f.bv = blincs_verify_kernels.KEYED_HASH.bv ||| i1.bv →
            u32ToUInt32 f = BlincsSpec.flagKeyed ||| (if decide (bidx.val = 0) then BlincsSpec.flagChunkStart else 0) := by
          intro i1 hi1 f hfbv
          by_cases hb0 : bidx = 0#usize
          · have hbv : bidx.val = 0 := congrArg UScalar.val hb0
            rw [show decide (bidx.val = 0) = true from decide_eq_true hbv]; simp only [↓reduceIte]
            rw [ite_eq_left_iff.mpr (fun h => absurd hb0 h)] at hi1; subst hi1
            apply UInt32.eq_of_toBitVec_eq; exact hfbv.trans (by
              unfold blincs_verify_kernels.KEYED_HASH blincs_verify_kernels.CHUNK_START BlincsSpec.flagKeyed BlincsSpec.flagChunkStart
              decide)
          · have hbv : ¬ (bidx.val = 0) := fun h0 => hb0 (UScalar.eq_of_val_eq h0)
            rw [show decide (bidx.val = 0) = false from decide_eq_false hbv]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hb0)] at hi1; subst hi1
            apply UInt32.eq_of_toBitVec_eq; exact hfbv.trans (by
              unfold blincs_verify_kernels.KEYED_HASH BlincsSpec.flagKeyed; decide)
        have hi1_step : (if bidx = 0#usize then ok blincs_verify_kernels.CHUNK_START else ok 0#u32) ⦃ i1 =>
            i1 = (if bidx = 0#usize then blincs_verify_kernels.CHUNK_START else 0#u32) ⦄ := by
          by_cases hb0 : bidx = 0#usize <;> simp [hb0]
        step with hi1_step as ⟨i1, hi1⟩
        step as ⟨f, _, hfbv⟩
        have hf := hflag_eq i1 hi1 f hfbv
        step with hB.compress_block_spec cv blk1 64#u32 ctr f as ⟨cv1, hcv1⟩
        step as ⟨pos1, hpos1⟩; step as ⟨bidx1, hbidx1⟩
        have hdrop_gt : ¬ ((chunk.drop pos.val).length ≤ 64) := by rw [List.length_drop]; omega
        have hunfold : BlincsSpec.blake3ChunkBlocks (wordsToList cv) (chunk.drop pos.val) (u64ToUInt64 ctr)
            BlincsSpec.flagKeyed (u32ToUInt32 extra) (decide (bidx.val = 0)) =
          BlincsSpec.blake3ChunkBlocks (wordsToList cv1) (chunk.drop pos1.val) (u64ToUInt64 ctr)
            BlincsSpec.flagKeyed (u32ToUInt32 extra) false := by
          conv_lhs => unfold BlincsSpec.blake3ChunkBlocks
          simp only [hdrop_gt, ↓reduceIte, List.drop_drop]
          rw [show pos.val + 64 = pos1.val by omega, hcv1, hblk1, hf]; rfl
        refine ⟨by omega, by omega, by omega, ?_, by omega⟩
        rw [hcb, hunfold]; simp [show ¬ (bidx1.val = 0) by omega]
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hle : len.val ≤ pos.val + 64 := by have : ¬ (pos64.val < len.val) := hlt; omega
        exact ⟨hpos_lt, hle, hbidx0, hcb⟩
    · refine ⟨by simp; omega, by simp, by simp, by simp⟩
  step with hloop0 as ⟨cv, pos, bidx, hpos_lt, hlen_le64, hbidx0, hcb⟩
  step as ⟨rem, hrem⟩
  step as ⟨base, hbase⟩
  have hblk_end :
      verified_path.hash_chunk_slice_with_loop1 data rem (Array.repeat 64#usize 0#u8) base 0#usize ⦃ blk1 =>
        bytesToList blk1 = BlincsSpec.padBlock64 (chunk.drop pos.val) ⦄ := by
    unfold verified_path.hash_chunk_slice_with_loop1
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hj : p.2.val ≤ rem.val),
        (∀ k (hk : k < p.2.val),
          p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega) = data.val[base.val + k]'(by omega)) ∧
        (∀ k (hk1 : p.2.val ≤ k) (hk2 : k < 64),
          p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega) = 0#u8))
      (measure := fun p => rem.val - p.2.val)
    · intro ⟨blk, j⟩ ⟨hj, hinv_lo, hinv_hi⟩
      dsimp only at hj hinv_lo hinv_hi
      unfold verified_path.hash_chunk_slice_with_loop1.body
      by_cases hjl : j < rem
      · simp only [hjl, ↓reduceIte]; have hjv : j.val < rem.val := hjl
        step as ⟨idx, hidx⟩; step as ⟨b, hb⟩; step as ⟨blk', hblk'⟩; step as ⟨j1, hj1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro k hk
          by_cases hkj : k = j.val
          · subst hkj; rw [hblk', array_set_get_self, hb]; simp [hidx]
          · rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv_lo k (by omega)
        · intro k hk1 hk2
          rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv_hi k (by omega) hk2
      · simp only [hjl, ↓reduceIte]; apply wp_ok; dsimp only
        have hjeq : j.val = rem.val := by have : ¬ (j.val < rem.val) := hjl; omega
        have hdroplen : (chunk.drop pos.val).length = rem.val := by rw [List.length_drop]; omega
        apply bytesToList_ext 64 rfl (by unfold BlincsSpec.padBlock64; simp)
        intro k hk
        unfold BlincsSpec.padBlock64
        by_cases hkr : k < rem.val
        · rw [List.getElem_append_left (by simp [hdroplen]; omega), List.getElem_take, List.getElem_drop,
              hinv_lo k (by omega), hchunk_get (pos.val + k) (by omega)]
          simp [hbase, Nat.add_assoc]
        · rw [List.getElem_append_right (by simp [hdroplen]; omega), List.getElem_replicate, hinv_hi k (by omega) hk]
          rfl
    · refine ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k), fun k _ hk2 => ?_⟩
      change (List.replicate 64 0#u8)[k]'(by simp; omega) = 0#u8
      exact List.getElem_replicate _
  step with hblk_end as ⟨blk1, hblk1⟩
  have hi_step : (if bidx = 0#usize then ok blincs_verify_kernels.CHUNK_START else ok 0#u32) ⦃ i =>
      i = (if bidx = 0#usize then blincs_verify_kernels.CHUNK_START else 0#u32) ⦄ := by
    by_cases hb0 : bidx = 0#usize <;> simp [hb0]
  step with hi_step as ⟨i, hi⟩
  step as ⟨i1, _, hi1⟩
  step as ⟨i2, _, hi2⟩
  step as ⟨f, _, hfbv⟩
  have hf : u32ToUInt32 f = BlincsSpec.flagKeyed ||| (if decide (bidx.val = 0) then BlincsSpec.flagChunkStart else 0) |||
      BlincsSpec.flagChunkEnd ||| u32ToUInt32 extra := by
    by_cases hb0 : bidx = 0#usize
    · have hbv : bidx.val = 0 := congrArg UScalar.val hb0
      rw [show decide (bidx.val = 0) = true from decide_eq_true hbv]; simp only [↓reduceIte]
      rw [ite_eq_left_iff.mpr (fun h => absurd hb0 h)] at hi; subst hi
      apply UInt32.eq_of_toBitVec_eq
      let eb : BitVec 32 := extra.bv
      let ce : BitVec 32 := blincs_verify_kernels.CHUNK_END.bv
      let kh : BitVec 32 := blincs_verify_kernels.KEYED_HASH.bv
      let cs : BitVec 32 := blincs_verify_kernels.CHUNK_START.bv
      have hconst : (kh ||| cs) ||| ce =
          (BlincsSpec.flagKeyed ||| BlincsSpec.flagChunkStart ||| BlincsSpec.flagChunkEnd).toBitVec := by
        unfold kh cs ce blincs_verify_kernels.KEYED_HASH blincs_verify_kernels.CHUNK_START blincs_verify_kernels.CHUNK_END
          BlincsSpec.flagKeyed BlincsSpec.flagChunkStart BlincsSpec.flagChunkEnd
        decide
      have h1 : (f.bv : BitVec 32) = (i2.bv : BitVec 32) ||| eb := hfbv
      have h2 : (i2.bv : BitVec 32) = (i1.bv : BitVec 32) ||| ce := hi2
      have h3 : (i1.bv : BitVec 32) = kh ||| cs := hi1
      exact h1.trans (congrArg (· ||| eb) (h2.trans (congrArg (· ||| ce) h3) |>.trans hconst))
    · have hbv : ¬ (bidx.val = 0) := fun h0 => hb0 (UScalar.eq_of_val_eq h0)
      rw [show decide (bidx.val = 0) = false from decide_eq_false hbv]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hb0)] at hi; subst hi
      apply UInt32.eq_of_toBitVec_eq
      let eb : BitVec 32 := extra.bv
      let ce : BitVec 32 := blincs_verify_kernels.CHUNK_END.bv
      let kh : BitVec 32 := blincs_verify_kernels.KEYED_HASH.bv
      let z0 : BitVec 32 := 0#u32.bv
      have hconst : (kh ||| z0) ||| ce =
          (BlincsSpec.flagKeyed ||| 0 ||| BlincsSpec.flagChunkEnd).toBitVec := by
        unfold kh z0 ce blincs_verify_kernels.KEYED_HASH blincs_verify_kernels.CHUNK_END
          BlincsSpec.flagKeyed BlincsSpec.flagChunkEnd
        decide
      have h1 : (f.bv : BitVec 32) = (i2.bv : BitVec 32) ||| eb := hfbv
      have h2 : (i2.bv : BitVec 32) = (i1.bv : BitVec 32) ||| ce := hi2
      have h3 : (i1.bv : BitVec 32) = kh ||| z0 := hi1
      exact h1.trans (congrArg (· ||| eb) (h2.trans (congrArg (· ||| ce) h3) |>.trans hconst))
  step as ⟨rem32, hrem32⟩
  step with hB.compress_block_spec cv blk1 rem32 ctr f as ⟨cv1, hcv1⟩
  step with rust_words_to_bytes32_spec cv1 as ⟨out, hout⟩
  have hdroplen : (chunk.drop pos.val).length = rem.val := by rw [List.length_drop]; omega
  have hrem32_eq : u32ToUInt32 rem32 = UInt32.ofNat (chunk.drop pos.val).length := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have hlt32 : rem.val < 2 ^ 32 := by omega
    have hcast : rem32.val = rem.val := by
      rw [hrem32]; change (BitVec.setWidth 32 rem.bv).toNat = rem.val
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hlt32
    change rem32.val = (chunk.drop pos.val).length % 2 ^ 32
    rw [hcast, hdroplen, Nat.mod_eq_of_lt hlt32]
  unfold BlincsSpec.blake3ChunkCV
  rw [hout, hcb]
  have hblk_end_eq : BlincsSpec.blake3ChunkBlocks (wordsToList cv) (chunk.drop pos.val) (u64ToUInt64 ctr)
      BlincsSpec.flagKeyed (u32ToUInt32 extra) (decide (bidx.val = 0)) =
      BlincsSpec.blake3CompressCV (wordsToList cv) (BlincsSpec.padBlock64 (chunk.drop pos.val))
        (UInt32.ofNat (chunk.drop pos.val).length) (u64ToUInt64 ctr)
        (BlincsSpec.flagKeyed ||| (if decide (bidx.val = 0) then BlincsSpec.flagChunkStart else 0) |||
          BlincsSpec.flagChunkEnd ||| u32ToUInt32 extra) := by
    conv_lhs => unfold BlincsSpec.blake3ChunkBlocks
    simp only [show (chunk.drop pos.val).length ≤ 64 by omega, ↓reduceIte]
  change BlincsSpec.wordsToBytes (wordsToList cv1) =
    BlincsSpec.wordsToBytes (BlincsSpec.blake3ChunkBlocks (wordsToList cv) (chunk.drop pos.val) (u64ToUInt64 ctr)
      BlincsSpec.flagKeyed (u32ToUInt32 extra) (decide (bidx.val = 0)))
  rw [hblk_end_eq, hcv1, hblk1, hrem32_eq, hf]

-- ========================================================================== --
-- 3. Parametric Short Paths: `hash_framed_{1blk,2blk,1chunk}_with`           --
-- ========================================================================== --

private theorem ctxFrame_length (ctx msg : Slice Std.U8) :
    (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)).length = 2 + ctx.val.length + msg.val.length := by
  unfold BlincsSpec.ctxFrame sliceToList; simp; omega

private theorem ctxFrame_get (ctx msg : Slice Std.U8) (k : Nat)
    (hk : k < 2 + ctx.val.length + msg.val.length) :
    (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))[k]'(by rw [ctxFrame_length]; exact hk) =
      if _h0 : k = 0 then (0 : UInt8)
      else if _h1 : k = 1 then UInt8.ofNat ctx.val.length
      else if _h2 : k < 2 + ctx.val.length then u8ToUInt8 (ctx.val[k - 2]'(by omega))
      else u8ToUInt8 (msg.val[k - (2 + ctx.val.length)]'(by omega)) := by
  unfold BlincsSpec.ctxFrame
  have hcl : (sliceToList ctx).length = ctx.val.length := by simp [sliceToList]
  have hml : (sliceToList msg).length = msg.val.length := by simp [sliceToList]
  by_cases h2 : k < 2 + ctx.val.length
  · rw [List.getElem_append_left (by simp [hcl]; omega)]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h1 : k = 1
      · subst h1; simp [hcl]
      · simp only [h0, h1, h2, ↓reduceDIte]
        rw [List.getElem_append_right (by simp; omega)]
        simp [sliceToList]
  · rw [List.getElem_append_right (by simp [hcl]; omega)]
    simp only [show ¬ (k = 0) by omega, show ¬ (k = 1) by omega, h2, ↓reduceDIte, sliceToList, List.getElem_map]
    congr 1; congr 1; simp; omega

private theorem array_set_get_0 {α : Type} {n : Std.Usize} (a : Array α n) (v : α)
    (hn : 0 < (a.set 0#usize v).val.length) : (a.set 0#usize v).val[0]'hn = v :=
  array_set_get_self a 0#usize v hn

private theorem array_set_get_1 {α : Type} {n : Std.Usize} (a : Array α n) (v : α)
    (hn : 1 < (a.set 1#usize v).val.length) : (a.set 1#usize v).val[1]'hn = v :=
  array_set_get_self a 1#usize v hn

private theorem u8_cast_usize_eq (x : Std.Usize) :
    u8ToUInt8 (UScalar.cast .U8 x) = UInt8.ofNat x.val := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 8 x.bv).toNat = x.val % 2 ^ 8
  rw [BitVec.toNat_setWidth]; rfl

theorem rust_hash_framed_1blk_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (htot : 2 + ctx.val.length + msg.val.length ≤ 64) :
    verified_path.hash_framed_1blk_with B kw ctx msg ⦃ out =>
      bytesToList out = BlincsSpec.blake3TreeCV (wordsToList kw)
        (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)))
        0 BlincsSpec.flagKeyed true ⦄ := by
  unfold verified_path.hash_framed_1blk_with
  have hmax := usize_max_ge
  have hclen : (Slice.len ctx).val = ctx.val.length := rfl
  have hmlen : (Slice.len msg).val = msg.val.length := rfl
  let framed := BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)
  have hflen : framed.length = 2 + ctx.val.length + msg.val.length := ctxFrame_length ctx msg
  step as ⟨prefix_len, hplen⟩
  step as ⟨tot, htot_val⟩
  have htot_eq : tot.val = framed.length := by omega
  step as ⟨blk1, hblk1⟩
  step as ⟨ctx_u8, hctx_u8⟩
  step as ⟨a, ha⟩
  have hloop0 :
      verified_path.hash_framed_1blk_with_loop0 ctx (Slice.len ctx) a 0#usize ⦃ blk2 =>
        (∀ k (hk : k < 2 + ctx.val.length),
          u8ToUInt8 (blk2.val[k]'(by have h : blk2.val.length = 64 := blk2.property; omega)) =
            framed[k]'(by omega)) ∧
        (∀ k (hk1 : 2 + ctx.val.length ≤ k) (hk2 : k < 64),
          blk2.val[k]'(by have h : blk2.val.length = 64 := blk2.property; omega) = 0#u8) ⦄ := by
    unfold verified_path.hash_framed_1blk_with_loop0
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ ctx.val.length),
        (∀ k (hk : k < 2 + p.2.val),
          u8ToUInt8 (p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega)) = framed[k]'(by omega)) ∧
        (∀ k (hk1 : 2 + p.2.val ≤ k) (hk2 : k < 64),
          p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega) = 0#u8))
      (measure := fun p => ctx.val.length - p.2.val)
    · intro ⟨blk, i⟩ ⟨hi, hlo, hhi⟩
      dsimp only at hi hlo hhi
      unfold verified_path.hash_framed_1blk_with_loop0.body
      by_cases hlt : i < Slice.len ctx
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < ctx.val.length := hlt
        step as ⟨b, hb⟩; step as ⟨idx, hidx⟩; step as ⟨blk', hblk'⟩; step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro k hk
          by_cases hkeq : k = 2 + i.val
          · subst hkeq
            have hidx_eq : idx.val = 2 + i.val := by omega
            have hset := array_set_get_self blk idx b (by have h : (blk.set idx b).val.length = 64 := (blk.set idx b).property; omega)
            rw [hblk']; simp only [← hidx_eq]; rw [hset, hb]
            have hfg := ctxFrame_get ctx msg idx.val (by omega)
            change u8ToUInt8 (ctx.val[i.val]'(by omega)) = framed[idx.val]'(by omega)
            rw [hfg]; simp only [show idx.val ≠ 0 by omega, show idx.val ≠ 1 by omega,
              show idx.val < 2 + ctx.val.length by omega, ↓reduceDIte, show idx.val - 2 = i.val by omega]
          · rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hlo k (by omega)
        · intro k hk1 hk2; rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hhi k (by omega) hk2
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hieq : i.val = ctx.val.length := by have : ¬ (i.val < ctx.val.length) := hlt; omega
        exact ⟨fun k hk => hlo k (by omega), fun k hk1 hk2 => hhi k (by omega) hk2⟩
    · refine ⟨Nat.zero_le _, ?_, ?_⟩
      · intro k hk
        change k < 2 + 0 at hk
        have hfg := ctxFrame_get ctx msg k (by omega)
        by_cases hk0 : k = 0
        · subst hk0
          change u8ToUInt8 (a.val[0]'(by have h : a.val.length = 64 := a.property; omega)) = framed[0]'(by omega)
          rw [ha, array_set_get_ne _ _ _ _ _ (by decide), hblk1, array_set_get_0, hfg]; rfl
        · have hk1 : k = 1 := by omega
          subst hk1
          change u8ToUInt8 (a.val[1]'(by have h : a.val.length = 64 := a.property; omega)) = framed[1]'(by omega)
          rw [ha, array_set_get_1, hctx_u8, u8_cast_usize_eq, hclen, hfg]; rfl
      · intro k hk1 hk2
        change 2 + 0 ≤ k at hk1
        change a.val[k]'(by have h : a.val.length = 64 := a.property; omega) = 0#u8
        rw [ha, array_set_get_ne _ _ _ _ _ (by change 1 ≠ k; omega), hblk1, array_set_get_ne _ _ _ _ _ (by change 0 ≠ k; omega)]
        change (List.replicate 64 0#u8)[k]'(by simp; omega) = 0#u8
        exact List.getElem_replicate _
  step with hloop0 as ⟨blk2, hblk2_lo, hblk2_hi⟩
  have hloop1 :
      verified_path.hash_framed_1blk_with_loop1 msg prefix_len (Slice.len msg) blk2 0#usize ⦃ blk3 =>
        bytesToList blk3 = BlincsSpec.padBlock64 framed ⦄ := by
    unfold verified_path.hash_framed_1blk_with_loop1
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hj : p.2.val ≤ msg.val.length),
        (∀ k (hk : k < 2 + ctx.val.length + p.2.val),
          u8ToUInt8 (p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega)) = framed[k]'(by omega)) ∧
        (∀ k (hk1 : 2 + ctx.val.length + p.2.val ≤ k) (hk2 : k < 64),
          p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega) = 0#u8))
      (measure := fun p => msg.val.length - p.2.val)
    · intro ⟨blk, j⟩ ⟨hj, hlo, hhi⟩
      dsimp only at hj hlo hhi
      unfold verified_path.hash_framed_1blk_with_loop1.body
      by_cases hlt : j < Slice.len msg
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < msg.val.length := hlt
        step as ⟨b, hb⟩; step as ⟨idx, hidx⟩; step as ⟨blk', hblk'⟩; step as ⟨j1, hj1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro k hk
          by_cases hkeq : k = 2 + ctx.val.length + j.val
          · subst hkeq
            have hidx_eq : idx.val = 2 + ctx.val.length + j.val := by omega
            have hset := array_set_get_self blk idx b (by have h : (blk.set idx b).val.length = 64 := (blk.set idx b).property; omega)
            rw [hblk']; simp only [← hidx_eq]; rw [hset, hb]
            have hfg := ctxFrame_get ctx msg idx.val (by omega)
            change u8ToUInt8 (msg.val[j.val]'(by omega)) = framed[idx.val]'(by omega)
            rw [hfg]; simp only [show idx.val ≠ 0 by omega, show idx.val ≠ 1 by omega,
              show ¬ (idx.val < 2 + ctx.val.length) by omega, ↓reduceDIte, show idx.val - (2 + ctx.val.length) = j.val by omega]
          · rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hlo k (by omega)
        · intro k hk1 hk2; rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hhi k (by omega) hk2
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hjeq : j.val = msg.val.length := by have : ¬ (j.val < msg.val.length) := hlt; omega
        apply bytesToList_ext 64 rfl (by unfold BlincsSpec.padBlock64; simp)
        intro k hk; unfold BlincsSpec.padBlock64
        by_cases hkf : k < framed.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take]; exact hlo k (by omega)
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, hhi k (by omega) hk]; rfl
    · exact ⟨Nat.zero_le _, fun k hk => hblk2_lo k (by change k < 2 + ctx.val.length + 0 at hk; omega),
        fun k hk1 hk2 => hblk2_hi k (by change 2 + ctx.val.length + 0 ≤ k at hk1; omega) hk2⟩
  step with hloop1 as ⟨blk3, hblk3⟩
  step as ⟨tot32, htot32⟩
  step as ⟨i2, _, hi2⟩; step as ⟨i3, _, hi3⟩; step as ⟨i4, _, hi4⟩
  step with hB.compress_block_spec kw blk3 tot32 0#u64 i4 as ⟨cv, hcv⟩
  step with rust_words_to_bytes32_spec cv as ⟨out, hout⟩
  have hspl : BlincsSpec.splitChunks1024 framed = [framed] := by
    unfold BlincsSpec.splitChunks1024; simp [show framed.length ≤ 1024 by omega]
  have hf_eq : u32ToUInt32 i4 = BlincsSpec.flagKeyed ||| BlincsSpec.flagChunkStart ||| BlincsSpec.flagChunkEnd ||| BlincsSpec.flagRoot := by
    apply UInt32.eq_of_toBitVec_eq
    have h1 : (i4.bv : BitVec 32) = (i3.bv : BitVec 32) ||| blincs_verify_kernels.KEYED_HASH.bv := hi4
    have h2 : (i3.bv : BitVec 32) = (i2.bv : BitVec 32) ||| blincs_verify_kernels.ROOT.bv := hi3
    have h3 : (i2.bv : BitVec 32) = blincs_verify_kernels.CHUNK_START.bv ||| blincs_verify_kernels.CHUNK_END.bv := hi2
    exact (h1.trans (congrArg (· ||| blincs_verify_kernels.KEYED_HASH.bv)
      (h2.trans (congrArg (· ||| blincs_verify_kernels.ROOT.bv) h3)))).trans (by
        unfold blincs_verify_kernels.CHUNK_START blincs_verify_kernels.CHUNK_END blincs_verify_kernels.ROOT
          blincs_verify_kernels.KEYED_HASH BlincsSpec.flagKeyed BlincsSpec.flagChunkStart
          BlincsSpec.flagChunkEnd BlincsSpec.flagRoot
        decide)
  have htot32_eq : u32ToUInt32 tot32 = UInt32.ofNat framed.length := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hcast : tot32.val = tot.val := by
      rw [htot32]; change (BitVec.setWidth 32 tot.bv).toNat = tot.val
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by change tot.val < 2 ^ 32; omega)
    change tot32.val = framed.length % 2 ^ 32
    rw [hcast, htot_eq, Nat.mod_eq_of_lt (by omega)]
  rw [hout, hspl]
  unfold BlincsSpec.blake3TreeCV BlincsSpec.blake3ChunkCV
  simp only [List.length_singleton, Nat.le_refl, ↓reduceDIte, List.headD_cons, ↓reduceIte]
  conv_rhs => unfold BlincsSpec.blake3ChunkBlocks
  simp only [show framed.length ≤ 64 by omega, ↓reduceIte]
  rw [hcv, hblk3, htot32_eq, hf_eq]; rfl

theorem rust_hash_framed_2blk_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (htot_lo : 64 < 2 + ctx.val.length + msg.val.length)
    (htot_hi : 2 + ctx.val.length + msg.val.length ≤ 128) :
    verified_path.hash_framed_2blk_with B kw ctx msg ⦃ out =>
      bytesToList out = BlincsSpec.blake3TreeCV (wordsToList kw)
        (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)))
        0 BlincsSpec.flagKeyed true ⦄ := by
  unfold verified_path.hash_framed_2blk_with
  have hmax := usize_max_ge
  have hclen : (Slice.len ctx).val = ctx.val.length := rfl
  have hmlen : (Slice.len msg).val = msg.val.length := rfl
  let framed := BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)
  have hflen : framed.length = 2 + ctx.val.length + msg.val.length := ctxFrame_length ctx msg
  step as ⟨prefix_len, hplen⟩
  step as ⟨tot, htot_val⟩
  have htot_eq : tot.val = framed.length := by omega
  step as ⟨buf1, hbuf1⟩
  step as ⟨ctx_u8, hctx_u8⟩
  step as ⟨a, ha⟩
  have hloop0 :
      verified_path.hash_framed_2blk_with_loop0 ctx (Slice.len ctx) a 0#usize ⦃ buf2 =>
        ∀ k (hk : k < 2 + ctx.val.length),
          u8ToUInt8 (buf2.val[k]'(by have h : buf2.val.length = 128 := buf2.property; omega)) =
            framed[k]'(by omega) ⦄ := by
    unfold verified_path.hash_framed_2blk_with_loop0
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ ctx.val.length),
        ∀ k (hk : k < 2 + p.2.val),
          u8ToUInt8 (p.1.val[k]'(by have h : p.1.val.length = 128 := p.1.property; omega)) = framed[k]'(by omega))
      (measure := fun p => ctx.val.length - p.2.val)
    · intro ⟨buf, i⟩ ⟨hi, hlo⟩
      dsimp only at hi hlo
      unfold verified_path.hash_framed_2blk_with_loop0.body
      by_cases hlt : i < Slice.len ctx
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < ctx.val.length := hlt
        step as ⟨b, hb⟩; step as ⟨idx, hidx⟩; step as ⟨buf', hbuf'⟩; step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hkeq : k = 2 + i.val
        · subst hkeq
          have hidx_eq : idx.val = 2 + i.val := by omega
          have hset := array_set_get_self buf idx b (by have h : (buf.set idx b).val.length = 128 := (buf.set idx b).property; omega)
          rw [hbuf']; simp only [← hidx_eq]; rw [hset, hb]
          have hfg := ctxFrame_get ctx msg idx.val (by omega)
          change u8ToUInt8 (ctx.val[i.val]'(by omega)) = framed[idx.val]'(by omega)
          rw [hfg]; simp only [show idx.val ≠ 0 by omega, show idx.val ≠ 1 by omega,
            show idx.val < 2 + ctx.val.length by omega, ↓reduceDIte, show idx.val - 2 = i.val by omega]
        · rw [hbuf', array_set_get_ne _ _ _ _ _ (by omega)]; exact hlo k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hieq : i.val = ctx.val.length := by have : ¬ (i.val < ctx.val.length) := hlt; omega
        exact fun k hk => hlo k (by omega)
    · refine ⟨Nat.zero_le _, ?_⟩
      intro k hk
      change k < 2 + 0 at hk
      have hfg := ctxFrame_get ctx msg k (by omega)
      by_cases hk0 : k = 0
      · subst hk0
        change u8ToUInt8 (a.val[0]'(by have h : a.val.length = 128 := a.property; omega)) = framed[0]'(by omega)
        rw [ha, array_set_get_ne _ _ _ _ _ (by decide), hbuf1, array_set_get_0, hfg]; rfl
      · have hk1 : k = 1 := by omega
        subst hk1
        change u8ToUInt8 (a.val[1]'(by have h : a.val.length = 128 := a.property; omega)) = framed[1]'(by omega)
        rw [ha, array_set_get_1, hctx_u8, u8_cast_usize_eq, hclen, hfg]; rfl
  step with hloop0 as ⟨buf2, hbuf2⟩
  have hloop1 :
      verified_path.hash_framed_2blk_with_loop1 msg prefix_len (Slice.len msg) buf2 0#usize ⦃ buf3 =>
        ∀ k (hk : k < framed.length),
          u8ToUInt8 (buf3.val[k]'(by have h : buf3.val.length = 128 := buf3.property; omega)) =
            framed[k]'(by omega) ⦄ := by
    unfold verified_path.hash_framed_2blk_with_loop1
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hj : p.2.val ≤ msg.val.length),
        ∀ k (hk : k < 2 + ctx.val.length + p.2.val),
          u8ToUInt8 (p.1.val[k]'(by have h : p.1.val.length = 128 := p.1.property; omega)) = framed[k]'(by omega))
      (measure := fun p => msg.val.length - p.2.val)
    · intro ⟨buf, j⟩ ⟨hj, hlo⟩
      dsimp only at hj hlo
      unfold verified_path.hash_framed_2blk_with_loop1.body
      by_cases hlt : j < Slice.len msg
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < msg.val.length := hlt
        step as ⟨b, hb⟩; step as ⟨idx, hidx⟩; step as ⟨buf', hbuf'⟩; step as ⟨j1, hj1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hkeq : k = 2 + ctx.val.length + j.val
        · subst hkeq
          have hidx_eq : idx.val = 2 + ctx.val.length + j.val := by omega
          have hset := array_set_get_self buf idx b (by have h : (buf.set idx b).val.length = 128 := (buf.set idx b).property; omega)
          rw [hbuf']; simp only [← hidx_eq]; rw [hset, hb]
          have hfg := ctxFrame_get ctx msg idx.val (by omega)
          change u8ToUInt8 (msg.val[j.val]'(by omega)) = framed[idx.val]'(by omega)
          rw [hfg]; simp only [show idx.val ≠ 0 by omega, show idx.val ≠ 1 by omega,
            show ¬ (idx.val < 2 + ctx.val.length) by omega, ↓reduceDIte, show idx.val - (2 + ctx.val.length) = j.val by omega]
        · rw [hbuf', array_set_get_ne _ _ _ _ _ (by omega)]; exact hlo k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hjeq : j.val = msg.val.length := by have : ¬ (j.val < msg.val.length) := hlt; omega
        exact fun k hk => hlo k (by omega)
    · exact ⟨Nat.zero_le _, fun k hk => hbuf2 k (by change k < 2 + ctx.val.length + 0 at hk; omega)⟩
  step with hloop1 as ⟨buf3, hbuf3⟩
  have hloop2 :
      verified_path.hash_framed_2blk_with_loop2 buf3 (Array.repeat 64#usize 0#u8) 0#usize ⦃ blk0 =>
        bytesToList blk0 = framed.take 64 ⦄ := by
    unfold verified_path.hash_framed_2blk_with_loop2
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hk : p.2.val ≤ 64),
        ∀ j (hj : j < p.2.val),
          p.1.val[j]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
            buf3.val[j]'(by have h : buf3.val.length = 128 := buf3.property; omega))
      (measure := fun p => 64 - p.2.val)
    · intro ⟨blk, k⟩ ⟨hk, hinv⟩
      dsimp only at hk hinv
      unfold verified_path.hash_framed_2blk_with_loop2.body
      by_cases hlt : k < 64#usize
      · simp only [hlt, ↓reduceIte]; have hkv : k.val < 64 := hlt
        step as ⟨b, hb⟩; step as ⟨blk', hblk'⟩; step as ⟨k1, hk1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hjk : j = k.val
        · subst hjk; rw [hblk', array_set_get_self, hb]
        · rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hkeq : k.val = 64 := by have : ¬ (k.val < 64) := hlt; omega
        apply bytesToList_ext 64 rfl (by simp; omega)
        intro j hj; rw [hinv j (by omega), List.getElem_take]; exact hbuf3 j (by show j < framed.length; omega)
    · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  step with hloop2 as ⟨blk01, hblk01⟩
  step as ⟨i1, _, hi1⟩
  step with hB.compress_block_spec kw blk01 64#u32 0#u64 i1 as ⟨cv0, hcv0⟩
  step as ⟨rem, hrem⟩
  have hrem_eq : rem.val = framed.length - 64 := by omega
  have hloop3 :
      verified_path.hash_framed_2blk_with_loop3 buf3 rem (Array.repeat 64#usize 0#u8) 0#usize ⦃ blk1 =>
        bytesToList blk1 = BlincsSpec.padBlock64 (framed.drop 64) ⦄ := by
    unfold verified_path.hash_framed_2blk_with_loop3
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hm : p.2.val ≤ rem.val),
        (∀ j (hj : j < p.2.val),
          p.1.val[j]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
            buf3.val[64 + j]'(by have h : buf3.val.length = 128 := buf3.property; omega)) ∧
        (∀ j (hj1 : p.2.val ≤ j) (hj2 : j < 64),
          p.1.val[j]'(by have h : p.1.val.length = 64 := p.1.property; omega) = 0#u8))
      (measure := fun p => rem.val - p.2.val)
    · intro ⟨blk, m⟩ ⟨hm, hlo, hhi⟩
      dsimp only at hm hlo hhi
      unfold verified_path.hash_framed_2blk_with_loop3.body
      by_cases hlt : m < rem
      · simp only [hlt, ↓reduceIte]; have hmv : m.val < rem.val := hlt
        step as ⟨idx, hidx⟩; step as ⟨b, hb⟩; step as ⟨blk', hblk'⟩; step as ⟨m1, hm1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro j hj
          by_cases hjm : j = m.val
          · subst hjm; rw [hblk', array_set_get_self, hb]; simp [hidx]
          · rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hlo j (by omega)
        · intro j hj1 hj2; rw [hblk', array_set_get_ne _ _ _ _ _ (by omega)]; exact hhi j (by omega) hj2
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hmeq : m.val = rem.val := by have : ¬ (m.val < rem.val) := hlt; omega
        have hdroplen : (framed.drop 64).length = rem.val := by rw [List.length_drop]; omega
        apply bytesToList_ext 64 rfl (by unfold BlincsSpec.padBlock64; simp)
        intro j hj; unfold BlincsSpec.padBlock64
        by_cases hjr : j < rem.val
        · rw [List.getElem_append_left (by simp [hdroplen]; omega), List.getElem_take, List.getElem_drop, hlo j (by omega)]
          exact hbuf3 (64 + j) (by show 64 + j < framed.length; omega)
        · rw [List.getElem_append_right (by simp [hdroplen]; omega), List.getElem_replicate, hhi j (by omega) hj]; rfl
    · refine ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ hj2 => ?_⟩
      change (List.replicate 64 0#u8)[j]'(by simp; omega) = 0#u8; exact List.getElem_replicate _
  step with hloop3 as ⟨blk11, hblk11⟩
  step as ⟨rem32, hrem32⟩
  step as ⟨i3, _, hi3⟩; step as ⟨i4, _, hi4⟩
  step with hB.compress_block_spec cv0 blk11 rem32 0#u64 i4 as ⟨cv1, hcv1⟩
  step with rust_words_to_bytes32_spec cv1 as ⟨out, hout⟩
  have hspl : BlincsSpec.splitChunks1024 framed = [framed] := by
    unfold BlincsSpec.splitChunks1024; simp [show framed.length ≤ 1024 by omega]
  have hf1 : u32ToUInt32 i1 = BlincsSpec.flagKeyed ||| BlincsSpec.flagChunkStart := by
    apply UInt32.eq_of_toBitVec_eq; exact hi1.trans (by
      unfold blincs_verify_kernels.CHUNK_START blincs_verify_kernels.KEYED_HASH BlincsSpec.flagKeyed BlincsSpec.flagChunkStart
      decide)
  have hf2 : u32ToUInt32 i4 = BlincsSpec.flagKeyed ||| 0 ||| BlincsSpec.flagChunkEnd ||| BlincsSpec.flagRoot := by
    apply UInt32.eq_of_toBitVec_eq
    have h1 : (i4.bv : BitVec 32) = (i3.bv : BitVec 32) ||| blincs_verify_kernels.KEYED_HASH.bv := hi4
    have h2 : (i3.bv : BitVec 32) = blincs_verify_kernels.CHUNK_END.bv ||| blincs_verify_kernels.ROOT.bv := hi3
    exact (h1.trans (congrArg (· ||| blincs_verify_kernels.KEYED_HASH.bv) h2)).trans (by
      unfold blincs_verify_kernels.CHUNK_END blincs_verify_kernels.ROOT blincs_verify_kernels.KEYED_HASH
        BlincsSpec.flagKeyed BlincsSpec.flagChunkEnd BlincsSpec.flagRoot
      decide)
  have hrem32_eq : u32ToUInt32 rem32 = UInt32.ofNat (framed.drop 64).length := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hcast : rem32.val = rem.val := by
      rw [hrem32]; change (BitVec.setWidth 32 rem.bv).toNat = rem.val
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by change rem.val < 2 ^ 32; omega)
    change rem32.val = (framed.drop 64).length % 2 ^ 32
    rw [hcast, List.length_drop, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hout, hspl]
  unfold BlincsSpec.blake3TreeCV BlincsSpec.blake3ChunkCV
  simp only [List.length_singleton, Nat.le_refl, ↓reduceDIte, List.headD_cons, ↓reduceIte]
  conv_rhs => unfold BlincsSpec.blake3ChunkBlocks
  simp only [show ¬ (framed.length ≤ 64) by omega, ↓reduceIte]
  conv_rhs => unfold BlincsSpec.blake3ChunkBlocks
  simp only [show (framed.drop 64).length ≤ 64 by rw [List.length_drop]; omega, ↓reduceIte, Bool.false_eq_true]
  rw [hcv1, hcv0, hblk01, hblk11, hrem32_eq, hf1, hf2]; rfl

theorem rust_hash_framed_1chunk_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (htot_hi : 2 + ctx.val.length + msg.val.length ≤ 1024) :
    verified_path.hash_framed_1chunk_with B kw ctx msg ⦃ out =>
      bytesToList out = BlincsSpec.blake3TreeCV (wordsToList kw)
        (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)))
        0 BlincsSpec.flagKeyed true ⦄ := by
  unfold verified_path.hash_framed_1chunk_with
  have hmax := usize_max_ge
  have hclen : (Slice.len ctx).val = ctx.val.length := rfl
  have hmlen : (Slice.len msg).val = msg.val.length := rfl
  let framed := BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)
  have hflen : framed.length = 2 + ctx.val.length + msg.val.length := ctxFrame_length ctx msg
  step as ⟨prefix_len, hplen⟩
  step as ⟨tot, htot_val⟩
  have htot_eq : tot.val = framed.length := by omega
  step as ⟨chunk1, hchunk1⟩
  step as ⟨ctx_u8, hctx_u8⟩
  step as ⟨a, ha⟩
  have hloop0 :
      verified_path.hash_framed_1chunk_with_loop0 ctx (Slice.len ctx) a 0#usize ⦃ chunk2 =>
        ∀ k (hk : k < 2 + ctx.val.length),
          u8ToUInt8 (chunk2.val[k]'(by have h : chunk2.val.length = 1024 := chunk2.property; omega)) =
            framed[k]'(by omega) ⦄ := by
    unfold verified_path.hash_framed_1chunk_with_loop0
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ ctx.val.length),
        ∀ k (hk : k < 2 + p.2.val),
          u8ToUInt8 (p.1.val[k]'(by have h : p.1.val.length = 1024 := p.1.property; omega)) = framed[k]'(by omega))
      (measure := fun p => ctx.val.length - p.2.val)
    · intro ⟨ch, i⟩ ⟨hi, hlo⟩
      dsimp only at hi hlo
      unfold verified_path.hash_framed_1chunk_with_loop0.body
      by_cases hlt : i < Slice.len ctx
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < ctx.val.length := hlt
        step as ⟨b, hb⟩; step as ⟨idx, hidx⟩; step as ⟨ch', hch'⟩; step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hkeq : k = 2 + i.val
        · subst hkeq
          have hidx_eq : idx.val = 2 + i.val := by omega
          have hset := array_set_get_self ch idx b (by have h : (ch.set idx b).val.length = 1024 := (ch.set idx b).property; omega)
          rw [hch']; simp only [← hidx_eq]; rw [hset, hb]
          have hfg := ctxFrame_get ctx msg idx.val (by omega)
          change u8ToUInt8 (ctx.val[i.val]'(by omega)) = framed[idx.val]'(by omega)
          rw [hfg]; simp only [show idx.val ≠ 0 by omega, show idx.val ≠ 1 by omega,
            show idx.val < 2 + ctx.val.length by omega, ↓reduceDIte, show idx.val - 2 = i.val by omega]
        · rw [hch', array_set_get_ne _ _ _ _ _ (by omega)]; exact hlo k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hieq : i.val = ctx.val.length := by have : ¬ (i.val < ctx.val.length) := hlt; omega
        exact fun k hk => hlo k (by omega)
    · refine ⟨Nat.zero_le _, ?_⟩
      intro k hk
      change k < 2 + 0 at hk
      have hfg := ctxFrame_get ctx msg k (by omega)
      by_cases hk0 : k = 0
      · subst hk0
        change u8ToUInt8 (a.val[0]'(by have h : a.val.length = 1024 := a.property; omega)) = framed[0]'(by omega)
        rw [ha, array_set_get_ne _ _ _ _ _ (by decide), hchunk1, array_set_get_0, hfg]; rfl
      · have hk1 : k = 1 := by omega
        subst hk1
        change u8ToUInt8 (a.val[1]'(by have h : a.val.length = 1024 := a.property; omega)) = framed[1]'(by omega)
        rw [ha, array_set_get_1, hctx_u8, u8_cast_usize_eq, hclen, hfg]; rfl
  step with hloop0 as ⟨chunk2, hchunk2⟩
  have hloop1 :
      verified_path.hash_framed_1chunk_with_loop1 msg prefix_len (Slice.len msg) chunk2 0#usize ⦃ chunk3 =>
        ∀ k (hk : k < framed.length),
          u8ToUInt8 (chunk3.val[k]'(by have h : chunk3.val.length = 1024 := chunk3.property; omega)) =
            framed[k]'(by omega) ⦄ := by
    unfold verified_path.hash_framed_1chunk_with_loop1
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hj : p.2.val ≤ msg.val.length),
        ∀ k (hk : k < 2 + ctx.val.length + p.2.val),
          u8ToUInt8 (p.1.val[k]'(by have h : p.1.val.length = 1024 := p.1.property; omega)) = framed[k]'(by omega))
      (measure := fun p => msg.val.length - p.2.val)
    · intro ⟨ch, j⟩ ⟨hj, hlo⟩
      dsimp only at hj hlo
      unfold verified_path.hash_framed_1chunk_with_loop1.body
      by_cases hlt : j < Slice.len msg
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < msg.val.length := hlt
        step as ⟨b, hb⟩; step as ⟨idx, hidx⟩; step as ⟨ch', hch'⟩; step as ⟨j1, hj1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hkeq : k = 2 + ctx.val.length + j.val
        · subst hkeq
          have hidx_eq : idx.val = 2 + ctx.val.length + j.val := by omega
          have hset := array_set_get_self ch idx b (by have h : (ch.set idx b).val.length = 1024 := (ch.set idx b).property; omega)
          rw [hch']; simp only [← hidx_eq]; rw [hset, hb]
          have hfg := ctxFrame_get ctx msg idx.val (by omega)
          change u8ToUInt8 (msg.val[j.val]'(by omega)) = framed[idx.val]'(by omega)
          rw [hfg]; simp only [show idx.val ≠ 0 by omega, show idx.val ≠ 1 by omega,
            show ¬ (idx.val < 2 + ctx.val.length) by omega, ↓reduceDIte, show idx.val - (2 + ctx.val.length) = j.val by omega]
        · rw [hch', array_set_get_ne _ _ _ _ _ (by omega)]; exact hlo k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hjeq : j.val = msg.val.length := by have : ¬ (j.val < msg.val.length) := hlt; omega
        exact fun k hk => hlo k (by omega)
    · exact ⟨Nat.zero_le _, fun k hk => hchunk2 k (by change k < 2 + ctx.val.length + 0 at hk; omega)⟩
  step with hloop1 as ⟨chunk3, hchunk3⟩
  step as ⟨s, hs⟩
  have hs_len : s.val.length = 1024 := by
    have hch3_len : chunk3.val.length = 1024 := chunk3.property
    simp [hs, Array.to_slice, hch3_len]
  step with rust_hash_chunk_slice_with_spec B hB kw s 0#usize tot 0#u64 blincs_verify_kernels.ROOT
    (by omega) (by omega) (by simp; omega) as ⟨out, hout⟩
  have hspl : BlincsSpec.splitChunks1024 framed = [framed] := by
    unfold BlincsSpec.splitChunks1024; simp [show framed.length ≤ 1024 by omega]
  have hslice_eq : ((sliceToList s).drop 0).take tot.val = framed := by
    apply List.ext_getElem
    · simp [sliceToList, hs_len]; omega
    · intro k h1 h2
      simp only [List.drop_zero, List.getElem_take, sliceToList, List.getElem_map]
      have hget : s.val[k]'(by omega) = chunk3.val[k]'(by have h : chunk3.val.length = 1024 := chunk3.property; omega) := by
        simp [hs, Array.to_slice]
      rw [hget]; exact hchunk3 k (by omega)
  have hrf : u32ToUInt32 blincs_verify_kernels.ROOT = BlincsSpec.flagRoot := by
    apply UInt32.eq_of_toBitVec_eq; unfold blincs_verify_kernels.ROOT BlincsSpec.flagRoot; decide
  rw [hout, hspl, hslice_eq, hrf]
  unfold BlincsSpec.blake3TreeCV; simp; rfl

-- ========================================================================== --
-- 4. Parametric Multi-Chunk Tree: `hash_framed_multi_with` & Top-Level       --
--    `rust_hash_d_msg_framed_with_spec`                                      --
-- ========================================================================== --

private theorem u64_shr_val (x : Std.U64) (s : Std.I32) (hs : s.val < 64) (hsn : 0 ≤ s.val) :
    (x >>> s) ⦃ y => y.val = x.val / 2 ^ s.val.toNat ⦄ := by
  step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow]

private theorem usize_max_lt_2p64 : Usize.max < 2 ^ 64 := by
  have hnb : Usize.numBits = System.Platform.numBits := by
    simp [Usize.numBits]
  have h1 : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp only [Usize.max, hnb]
  cases System.Platform.numBits_eq with
  | inl h32 => simp [h1, h32]
  | inr h64 => simp [h1, h64]

private theorem slice_len_lt_2p64 {α : Type _} (s : Slice α) : s.val.length < 2 ^ 64 := by
  have hb := (Slice.len s).hBounds
  have hlen : (Slice.len s).val = s.val.length := rfl
  have hnb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hlen, hnb] at hb
  cases System.Platform.numBits_eq with
  | inl h32 => rw [h32] at hb; omega
  | inr h64 => rw [h64] at hb; exact hb

private theorem framed_chunk_eq_msg (ctx msg : Slice Std.U8)
    (hctx : ctx.val.length ≤ 255) (htot_gt : 1024 < 2 + ctx.val.length + msg.val.length)
    (i : Nat) (hi1 : 1 ≤ i)
    (hi2 : i < (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))).length) :
    let framed := BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)
    let first_msg := 1024 - (2 + ctx.val.length)
    (BlincsSpec.splitChunks1024 framed)[i]'hi2 =
      ((sliceToList msg).drop (first_msg + (i - 1) * 1024)).take 1024 := by
  intro framed first_msg
  have hflen : framed.length = 2 + ctx.val.length + msg.val.length := ctxFrame_length ctx msg
  have hsp := splitChunks1024_spec framed (by omega)
  rw [hsp.2 i hi2]
  have hdrop_le : 1024 * i ≤ framed.length := by
    have : i < (framed.length - 1) / 1024 + 1 := by rw [← hsp.1]; exact hi2
    omega
  have hmoff : first_msg + (i - 1) * 1024 ≤ msg.val.length := by omega
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, sliceToList, hflen]; omega
  · intro k h1 h2
    simp only [List.getElem_take, List.getElem_drop, sliceToList, List.getElem_map]
    have hk_lt : 1024 * i + k < 2 + ctx.val.length + msg.val.length := by
      simp only [List.length_take, List.length_drop, hflen] at h1; omega
    have hfg := ctxFrame_get ctx msg (1024 * i + k) hk_lt
    change framed[1024 * i + k]'(by omega) = _
    rw [hfg]
    simp only [show ¬ (1024 * i + k = 0) by omega, show ¬ (1024 * i + k = 1) by omega,
      show ¬ (1024 * i + k < 2 + ctx.val.length) by omega, ↓reduceDIte]
    congr 1; congr 1; omega

private theorem batch_chunks_to_subtrees {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (htot_gt : 1024 < 2 + ctx.val.length + msg.val.length)
    (chunk0 : Array Std.U8 1024#usize)
    (hchunk0 : bytesToList chunk0 = (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)).take 1024)
    (base cnt : Nat) (hcnt_pos : 1 ≤ cnt)
    (base_u64 : Std.U64) (hbase_u64 : base_u64.val = base)
    (first_opt : Option (Array Std.U8 1024#usize))
    (hfirst_opt : first_opt = if base = 0 then some chunk0 else none)
    (rest_slice : Slice Std.U8) (out_slice : Slice (Array Std.U8 32#usize))
    (hbound_chunks : base + cnt < (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))).length)
    (hrest_len : rest_slice.val.length = (if base = 0 then cnt - 1 else cnt) * 1024)
    (hrest_val : ∀ idx (hidx : idx < rest_slice.val.length),
      rest_slice.val[idx]'hidx =
        msg.val[(1024 - (2 + ctx.val.length) + (if base = 0 then 0 else (base - 1) * 1024)) + idx]'(by
          have hflen := ctxFrame_length ctx msg
          have hsp := splitChunks1024_spec (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)) (by omega)
          have : base + cnt ≤ (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)).length / 1024 := by
            have := hsp.1; omega
          by_cases hb0 : base = 0 <;> simp only [hb0, ↓reduceIte] at hrest_len ⊢ <;> omega))
    (hout_len : out_slice.val.length = cnt) :
    B.hash_chunks_with_first kw first_opt rest_slice base_u64 blincs_verify_kernels.KEYED_HASH out_slice ⦃ res =>
      ∃ (hlen : res.val.length = cnt),
        ∀ j (hj : j < cnt),
          bytesToList (res.val[j]'(by omega)) =
            subTreeCV (wordsToList kw)
              (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)))
              (base + j) 1 false ⦄ := by
  let framed := BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)
  let chunks := BlincsSpec.splitChunks1024 framed
  have hflen : framed.length = 2 + ctx.val.length + msg.val.length := ctxFrame_length ctx msg
  have hsp := splitChunks1024_spec framed (by omega)
  have hkf : u32ToUInt32 blincs_verify_kernels.KEYED_HASH = BlincsSpec.flagKeyed := by
    apply UInt32.eq_of_toBitVec_eq; unfold blincs_verify_kernels.KEYED_HASH BlincsSpec.flagKeyed; decide
  subst hfirst_opt
  have hrest_ge : match (generalizing := false) (if base = 0 then some chunk0 else none), out_slice with
      | some _, out => rest_slice.val.length ≥ (out.val.length - 1) * 1024
      | none, out => rest_slice.val.length ≥ out.val.length * 1024 := by
    by_cases hb0 : base = 0
    · simp only [hb0, ↓reduceIte] at hrest_len ⊢; omega
    · simp only [hb0, ↓reduceIte] at hrest_len ⊢; omega
  have hclen : chunks.length = (framed.length - 1) / 1024 + 1 := hsp.1
  have hbc : base + cnt < chunks.length := hbound_chunks
  have htot_lt64 : base_u64.val + out_slice.val.length < 2 ^ 64 := by
    have hmsg64 := slice_len_lt_2p64 msg
    omega
  step with hB.hash_chunks_with_first_spec kw (if base = 0 then some chunk0 else none) rest_slice base_u64 blincs_verify_kernels.KEYED_HASH out_slice
    htot_lt64 hrest_ge as ⟨res, hres_len, hres_get⟩
  refine ⟨by omega, ?_⟩
  intro j hj
  rw [hres_get j (by omega), subTreeCV_one (wordsToList kw) chunks (base + j) (by omega) false, hkf]
  have hctr_eq : UInt64.ofNat (base_u64.val + j) = UInt64.ofNat (base + j) := by rw [hbase_u64]
  rw [hctr_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  by_cases hb0 : base = 0
  · subst hb0; simp only [↓reduceIte]
    have hrl : rest_slice.val.length = (cnt - 1) * 1024 := by simpa using hrest_len
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.add_zero]
      rw [hchunk0, hsp.2 0 (by omega)]; simp; rfl
    · have hbeq : (j == 0) = false := beq_false_of_ne hj0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [framed_chunk_eq_msg ctx msg hctx htot_gt j (by omega) (by omega)]
      apply List.ext_getElem
      · simp [sliceToList, hrl]; omega
      · intro k h1 h2
        simp only [List.getElem_take, List.getElem_drop, sliceToList, List.getElem_map]
        have hidx_lt : (j - 1) * 1024 + k < rest_slice.val.length := by
          simp only [List.length_take, List.length_drop, sliceToList, List.length_map] at h1; omega
        rw [hrest_val ((j - 1) * 1024 + k) hidx_lt]
        have heq : (1024 - (2 + ctx.val.length) + if True then 0 else (0 - 1) * 1024) + ((j - 1) * 1024 + k) =
            1024 - (2 + ctx.val.length) + (j - 1) * 1024 + k := by simp; omega
        congr 1; simp only [heq]
  · simp only [hb0, ↓reduceIte]
    have hrl : rest_slice.val.length = cnt * 1024 := by simp only [hb0, ↓reduceIte] at hrest_len; exact hrest_len
    rw [framed_chunk_eq_msg ctx msg hctx htot_gt (base + j) (by omega) (by omega)]
    apply List.ext_getElem
    · simp [sliceToList, hrl]; omega
    · intro k h1 h2
      simp only [List.getElem_take, List.getElem_drop, sliceToList, List.getElem_map]
      have hidx_lt : j * 1024 + k < rest_slice.val.length := by
        simp only [List.length_take, List.length_drop, sliceToList, List.length_map] at h1; omega
      rw [hrest_val (j * 1024 + k) hidx_lt]
      have heq : (1024 - (2 + ctx.val.length) + (if base = 0 then 0 else (base - 1) * 1024)) + (j * 1024 + k) =
          1024 - (2 + ctx.val.length) + (base + j - 1) * 1024 + k := by simp only [hb0, ↓reduceIte]; omega
      exact congrArg u8ToUInt8 (by simp only [heq])

private theorem slice_range_getElem {α : Type} (s : Slice α) (lo hi : Std.Usize) (res : Slice α)
    (hval : res.val = List.slice lo.val hi.val s.val) (hlen : res.length = hi.val - lo.val)
    (hhi : hi.val ≤ s.val.length) (idx : Nat) (hidx : idx < res.val.length) :
    res.val[idx]'hidx = s.val[lo.val + idx]'(by have : res.val.length = hi.val - lo.val := hlen; omega) := by
  have h1 := congrArg (fun l => l[idx]?) hval
  have hl : res.val.length = hi.val - lo.val := hlen
  rw [List.getElem?_eq_getElem hidx] at h1
  simp only [List.slice, List.getElem?_take_of_lt (by omega : idx < hi.val - lo.val), List.getElem?_drop] at h1
  rw [List.getElem?_eq_getElem (by omega : lo.val + idx < s.val.length)] at h1
  exact Option.some.inj h1

private theorem multi_loop2_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (htot_gt : 1024 < 2 + ctx.val.length + msg.val.length)
    (htot_le : 2 + ctx.val.length + msg.val.length ≤ Usize.max)
    (chunk0 : Array Std.U8 1024#usize)
    (hchunk0 : bytesToList chunk0 = (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)).take 1024)
    (first_msg_bytes : Std.Usize) (hfmb : first_msg_bytes.val = 1024 - (2 + ctx.val.length))
    (stack : Array (Array Std.U8 32#usize) 54#usize)
    (cvs l3_cvs : Array (Array Std.U8 32#usize) 128#usize)
    (next_cvs : Array (Array Std.U8 32#usize) 64#usize)
    (mid32 : Array (Array Std.U8 32#usize) 32#usize)
    (full_chunks : Std.Usize)
    (hfc : full_chunks.val + 1 = (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))).length) :
    verified_path.hash_framed_multi_with_loop2 B kw msg chunk0 first_msg_bytes stack 0#usize 0#u64
      cvs next_cvs mid32 l3_cvs full_chunks true ⦃ r =>
        let chunks := BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))
        r.2.2.2.1.val + r.2.2.2.2.2.2.1.val = full_chunks.val ∧
        r.2.2.2.1.val % 1024 = 0 ∧
        r.2.2.2.2.2.2.1.val < 1024 ∧
        r.2.2.2.2.2.2.2 = decide (r.2.2.2.1.val = 0) ∧
        r.1.val = first_msg_bytes.val + (if r.2.2.2.1.val = 0 then 0 else (r.2.2.2.1.val - 1) * 1024) ∧
        CvStackInv (wordsToList kw) chunks r.2.2.2.1.val r.2.1 r.2.2.1 ⦄ := by
  let framed := BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)
  let chunks := BlincsSpec.splitChunks1024 framed
  have hflen : framed.length = 2 + ctx.val.length + msg.val.length := ctxFrame_length ctx msg
  have hsp := splitChunks1024_spec framed (by omega)
  have hchunks_len : chunks.length = (framed.length - 1) / 1024 + 1 := hsp.1
  have hfc_eq : full_chunks.val + 1 = chunks.length := hfc
  have hfc_lt54 : full_chunks.val < 2 ^ 54 := by
    have humax := usize_max_lt_2p64
    omega
  unfold verified_path.hash_framed_multi_with_loop2
  apply loop.spec_decr_nat
    (inv := fun s =>
      s.2.2.2.1.val + s.2.2.2.2.2.2.2.2.1.val = full_chunks.val ∧
      s.2.2.2.1.val % 1024 = 0 ∧
      s.2.2.2.2.2.2.2.2.2 = decide (s.2.2.2.1.val = 0) ∧
      s.1.val = first_msg_bytes.val + (if s.2.2.2.1.val = 0 then 0 else (s.2.2.2.1.val - 1) * 1024) ∧
      CvStackInv (wordsToList kw) chunks s.2.2.2.1.val s.2.1 s.2.2.1)
    (measure := fun s => s.2.2.2.2.2.2.2.2.1.val)
  · intro ⟨mp, stk, sl, cd, c, nx, m32, l3, rf, fp⟩ ⟨hsum, hmod, hfp, hmp, hstk⟩
    dsimp only at hsum hmod hfp hmp hstk
    unfold verified_path.hash_framed_multi_with_loop2.body
    by_cases hge : rf >= 1024#usize
    · simp only [hge, ↓reduceIte]; have hrf_ge : 1024 ≤ rf.val := hge
      have hinner :
          verified_path.hash_framed_multi_with_loop2_loop0 B kw msg chunk0 mp cd c nx m32 l3 fp 0#usize ⦃ q =>
            q.2.2.2.2.2 = false ∧
            q.1.val = first_msg_bytes.val + (cd.val + 1024 - 1) * 1024 ∧
            ∀ j (hj : j < 128),
              bytesToList (q.2.2.2.2.1.val[j]'(by have h : q.2.2.2.2.1.val.length = 128 := q.2.2.2.2.1.property; omega)) =
                subTreeCV (wordsToList kw) chunks (cd.val + j * 8) 8 false ⦄ := by
        unfold verified_path.hash_framed_multi_with_loop2_loop0
        apply loop.spec_decr_nat
          (inv := fun t => ∃ (hs : t.2.2.2.2.2.2.val ≤ 8),
            t.2.2.2.2.2.1 = decide (cd.val = 0 ∧ t.2.2.2.2.2.2.val = 0) ∧
            t.1.val = first_msg_bytes.val +
              (if cd.val + t.2.2.2.2.2.2.val * 128 = 0 then 0 else (cd.val + t.2.2.2.2.2.2.val * 128 - 1) * 1024) ∧
            ∀ j (hj : j < t.2.2.2.2.2.2.val * 16),
              bytesToList (t.2.2.2.2.1.val[j]'(by have h : t.2.2.2.2.1.val.length = 128 := t.2.2.2.2.1.property; omega)) =
                subTreeCV (wordsToList kw) chunks (cd.val + j * 8) 8 false)
          (measure := fun t => 8 - t.2.2.2.2.2.2.val)
        · intro ⟨mp', c', nx', m32', l3', fp', s⟩ ⟨hs8, hfp', hmp', hl3⟩
          dsimp only at hs8 hfp' hmp' hl3
          unfold verified_path.hash_framed_multi_with_loop2_loop0.body
          by_cases hslt : s < 8#usize
          · simp only [hslt, ↓reduceIte]; have hsv : s.val < 8 := hslt
            have hmsg_bd : first_msg_bytes.val + (cd.val + (s.val + 1) * 128 - 1) * 1024 ≤ msg.val.length := by
              omega
            have hbatch : (if fp' then do
                let i ← 127#usize * 1024#usize
                let i1 ← mp' + i
                let s1 ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := mp', «end» := i1 } msg
                let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut c')
                let s3 ← B.hash_chunks_with_first kw (some chunk0) s1 0#u64 blincs_verify_kernels.KEYED_HASH s2
                let msg_pos2 ← mp' + i
                let cvs2 := to_slice_mut_back s3
                ok (msg_pos2, cvs2, false)
              else do
                let i ← 128#usize * 1024#usize
                let i1 ← mp' + i
                let s1 ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := mp', «end» := i1 } msg
                let i2 ← s * 128#usize
                let i3 ← lift (UScalar.cast .U64 i2)
                let i4 ← cd + i3
                let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut c')
                let s3 ← B.hash_chunks_with_first kw none s1 i4 blincs_verify_kernels.KEYED_HASH s2
                let msg_pos2 ← mp' + i
                let cvs2 := to_slice_mut_back s3
                ok (msg_pos2, cvs2, fp')) ⦃ b =>
                  b.2.2 = false ∧
                  b.1.val = first_msg_bytes.val + (cd.val + (s.val + 1) * 128 - 1) * 1024 ∧
                  ∀ j (hj : j < 128),
                    bytesToList (b.2.1.val[j]'(by have h : b.2.1.val.length = 128 := b.2.1.property; omega)) =
                      subTreeCV (wordsToList kw) chunks (cd.val + s.val * 128 + j) 1 false ⦄ := by
              by_cases hfp_t : fp' = true
              · simp only [hfp_t, ↓reduceIte]
                have hcd0 : cd.val = 0 ∧ s.val = 0 := by rw [hfp_t] at hfp'; exact of_decide_eq_true hfp'.symm
                have hmp'_eq : mp'.val = first_msg_bytes.val := by rw [hmp']; simp [hcd0.1, hcd0.2]
                have hmax := usize_max_ge
                step as ⟨i, hi⟩
                step as ⟨i1, hi1⟩
                step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := mp', «end» := i1 } msg
                  (by show mp'.val ≤ i1.val; omega) (by show i1.val ≤ msg.val.length; omega) as ⟨s1, hs1, hs1_len⟩
                step as ⟨s2, bback, hs2, hbback⟩
                have hs2_len : s2.val.length = 128 := by rw [hs2]; exact c'.property
                have hs1_vlen : s1.val.length = 127 * 1024 := by change s1.length = 127 * 1024; omega
                step with batch_chunks_to_subtrees B hB kw ctx msg hctx htot_gt chunk0 hchunk0 0 128 (by decide) 0#u64 rfl
                  (some chunk0) (by simp) s1 s2 (by omega) (by simpa using hs1_vlen)
                  (fun idx hidx => by
                    have hg := slice_range_getElem msg mp' i1 s1 hs1 hs1_len (by omega) idx hidx
                    rw [hg]; congr 1; simp only [↓reduceIte, Nat.add_zero]; rw [hmp']; simp [hcd0.1, hcd0.2, hfmb])
                  hs2_len as ⟨s3, hs3_len, hs3_get⟩
                step as ⟨mp2, hmp2⟩
                refine ⟨by omega, ?_⟩
                intro j hj
                have hval : (bback s3).val = s3.val := by rw [hbback]; exact Array.from_slice_val c' s3 (by show s3.val.length = 128; omega)
                have hget : (bback s3).val[j]'(by have h : (bback s3).val.length = 128 := (bback s3).property; omega) = s3.val[j]'(by omega) := by
                  simp [hval]
                rw [hget, hs3_get j hj]; simp [hcd0.1, hcd0.2]; rfl
              · have hfp_f : fp' = false := Bool.eq_false_iff.mpr hfp_t
                simp only [hfp_f, Bool.false_eq_true, ↓reduceIte]
                have hnz : cd.val + s.val * 128 ≠ 0 := by
                  rw [hfp_f] at hfp'
                  have hnot : ¬ (cd.val = 0 ∧ s.val = 0) := of_decide_eq_false hfp'.symm
                  omega
                have hmp'_eq : mp'.val = first_msg_bytes.val + (cd.val + s.val * 128 - 1) * 1024 := by
                  rw [hmp']; simp only [hnz, ↓reduceIte]
                have hmax := usize_max_ge
                step as ⟨i, hi⟩
                step as ⟨i1, hi1⟩
                step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := mp', «end» := i1 } msg
                  (by show mp'.val ≤ i1.val; omega) (by show i1.val ≤ msg.val.length; omega) as ⟨s1, hs1, hs1_len⟩
                step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩
                have hi3_val : i3.val = s.val * 128 := by
                  rw [hi3]; change (BitVec.setWidth 64 i2.bv).toNat = s.val * 128
                  rw [BitVec.toNat_setWidth]; exact (Nat.mod_eq_of_lt (by change i2.val < 2 ^ 64; omega)).trans hi2
                step as ⟨i4, hi4⟩
                step as ⟨s2, bback, hs2, hbback⟩
                have hs2_len : s2.val.length = 128 := by rw [hs2]; exact c'.property
                have hs1_vlen : s1.val.length = 128 * 1024 := by change s1.length = 128 * 1024; omega
                step with batch_chunks_to_subtrees B hB kw ctx msg hctx htot_gt chunk0 hchunk0 (cd.val + s.val * 128) 128 (by decide) i4 (by omega)
                  none (by simp only [hnz, ↓reduceIte]) s1 s2 (by omega) (by simp only [hnz, ↓reduceIte, hs1_vlen])
                  (fun idx hidx => by
                    have hg := slice_range_getElem msg mp' i1 s1 hs1 hs1_len (by omega) idx hidx
                    rw [hg]; congr 1; simp only [hnz, ↓reduceIte]; rw [hmp'_eq, hfmb])
                  hs2_len as ⟨s3, hs3_len, hs3_get⟩
                step as ⟨mp2, hmp2⟩
                refine ⟨by omega, ?_⟩
                intro j hj
                have hval : (bback s3).val = s3.val := by rw [hbback]; exact Array.from_slice_val c' s3 (by show s3.val.length = 128; omega)
                have hget : (bback s3).val[j]'(by have h : (bback s3).val.length = 128 := (bback s3).property; omega) = s3.val[j]'(by omega) := by
                  simp [hval]
                rw [hget, hs3_get j hj]
            step with hbatch as ⟨mp1, c1, fp1, hfp1, hmp1, hc1⟩
            have hmax := usize_max_ge
            step as ⟨lo, hlo⟩; step as ⟨s1_idx, hs1_idx⟩; step as ⟨hi, hhi⟩
            step as ⟨sl_out, l3_back, hsl_out, hsl_out_len, hl3_back⟩
            have hsl_vlen : sl_out.val.length = 16 := by have : sl_out.val.length = hi.val - lo.val := hsl_out_len; omega
            step with rust_reduce_128_to_16_with_spec B hB kw chunks (cd.val + s.val * 128) (by omega) c1 nx' m32' sl_out
              hsl_vlen hc1 as ⟨nx1, m32_1, o16, ho16_len, ho16_get⟩
            let l3_1 := l3_back o16
            have hl3'_len : l3'.val.length = 128 := l3'.property
            have hnot_zero : ¬ (cd.val = 0 ∧ s1_idx.val = 0) := by omega
            refine ⟨⟨by omega, by rw [hfp1, decide_eq_false hnot_zero], ?_, ?_⟩, by omega⟩
            · simp only [show cd.val + s1_idx.val * 128 ≠ 0 by omega, ↓reduceIte]
              rw [hmp1]; omega
            · intro j hj
              have hbl := hl3_back o16
              by_cases hj_lo : j < s.val * 16
              · have hget := List.getElem_setSlice!_prefix l3'.val o16.val lo.val j (by omega)
                have hopt := congrArg (fun l => l[j]?) hbl
                rw [List.getElem?_eq_getElem (by have h : l3_1.val.length = 128 := l3_1.property; omega : j < l3_1.val.length),
                    List.getElem?_eq_getElem (by rw [List.length_setSlice!]; omega)] at hopt
                rw [Option.some.inj hopt, hget]; exact hl3 j hj_lo
              · have hget := List.getElem_setSlice!_middle l3'.val o16.val lo.val j (by omega)
                have hopt := congrArg (fun l => l[j]?) hbl
                rw [List.getElem?_eq_getElem (by have h : l3_1.val.length = 128 := l3_1.property; omega : j < l3_1.val.length),
                    List.getElem?_eq_getElem (by rw [List.length_setSlice!]; omega)] at hopt
                rw [Option.some.inj hopt, hget, ho16_get (j - lo.val) (by omega)]
                congr 1; omega
          · simp only [hslt, ↓reduceIte]; apply wp_ok; dsimp only
            have hs_eq8 : s.val = 8 := by have : ¬ (s.val < 8) := hslt; omega
            rw [hs_eq8] at hfp' hmp'
            exact ⟨by rw [hfp']; simp, by simpa using hmp', fun j hj => hl3 j (by omega)⟩
        · refine ⟨Nat.zero_le _, by rw [hfp]; simp, by simpa using hmp, fun j hj => absurd hj (by simp)⟩
      step with hinner as ⟨mp1, c1, nx1, m32_1, l3_1, fp1, hfp1, hmp1, hl3_1⟩
      step with rust_reduce_pow2_cvs_with_spec B hB kw chunks cd.val 7 3 (by decide) (by omega) l3_1 nx1 128#usize rfl hl3_1
        as ⟨sub, l3_2, nx2, hsub, _⟩
      step as ⟨cd1, hcd1⟩
      step as ⟨rf1, hrf1⟩
      step with u64_shr_val cd1 10#i32 (by decide) (by decide) as ⟨mc, hmc⟩
      have hstk_q : CvStackInv (wordsToList kw) chunks ((cd.val / 1024) * 2 ^ 10) stk sl := by
        rw [show (cd.val / 1024) * 2 ^ 10 = cd.val by omega]; exact hstk
      have hsub_q : bytesToList sub = subTreeCV (wordsToList kw) chunks ((cd.val / 1024) * 2 ^ 10) (2 ^ 10) false := by
        rw [show (cd.val / 1024) * 2 ^ 10 = cd.val by omega]; exact hsub
      step with rust_push_cv_merge_with_spec B hB kw chunks (cd.val / 1024) 10
        (by omega) (by omega) stk sl sub mc (by rw [hmc]; omega)
        hstk_q hsub_q as ⟨sl1, stk1, hstk1⟩
      have hcd1_nz : ¬ (cd1.val = 0) := by omega
      refine ⟨by omega, by omega, by rw [hfp1, decide_eq_false hcd1_nz], ?_, ?_, by omega⟩
      · simp only [show cd1.val ≠ 0 by omega, ↓reduceIte]; rw [hmp1]; omega
      · rw [show cd1.val = (cd.val / 1024 + 1) * 2 ^ 10 by omega]; exact hstk1
    · simp only [hge, ↓reduceIte]; apply wp_ok; dsimp only
      have hrf_lt : rf.val < 1024 := by have : ¬ (1024 ≤ rf.val) := hge; omega
      exact ⟨hsum, hmod, hrf_lt, hfp, hmp, hstk⟩
  · refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    exact ⟨by simp [bitsOf, bitsOfAux], by simp, fun k hk => absurd hk (by simp)⟩

private theorem multi_loop3_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (htot_gt : 1024 < 2 + ctx.val.length + msg.val.length)
    (htot_le : 2 + ctx.val.length + msg.val.length ≤ Usize.max)
    (chunk0 : Array Std.U8 1024#usize)
    (hchunk0 : bytesToList chunk0 = (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)).take 1024)
    (first_msg_bytes : Std.Usize) (hfmb : first_msg_bytes.val = 1024 - (2 + ctx.val.length))
    (full_chunks : Std.Usize)
    (hfc : full_chunks.val + 1 = (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))).length)
    (mp0 : Std.Usize) (stk0 : Array (Array Std.U8 32#usize) 54#usize) (sl0 : Std.Usize)
    (cd0 : Std.U64) (cvs0 : Array (Array Std.U8 32#usize) 128#usize)
    (next0 : Array (Array Std.U8 32#usize) 64#usize) (rf0 : Std.Usize) (fp0 : Bool)
    (hsum0 : cd0.val + rf0.val = full_chunks.val)
    (hmod0 : cd0.val % 128 = 0)
    (hfp0 : fp0 = decide (cd0.val = 0))
    (hmp0 : mp0.val = first_msg_bytes.val + (if cd0.val = 0 then 0 else (cd0.val - 1) * 1024))
    (hstk0 : CvStackInv (wordsToList kw)
      (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))) cd0.val stk0 sl0) :
    verified_path.hash_framed_multi_with_loop3 B kw msg chunk0 mp0 stk0 sl0 cd0 cvs0 next0 rf0 fp0 ⦃ r =>
      let chunks := BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))
      r.2.2.2.1.val + r.2.2.2.2.2.2.1.val = full_chunks.val ∧
      r.2.2.2.1.val % 128 = 0 ∧
      r.2.2.2.2.2.2.1.val < 128 ∧
      r.2.2.2.2.2.2.2 = decide (r.2.2.2.1.val = 0) ∧
      r.1.val = first_msg_bytes.val + (if r.2.2.2.1.val = 0 then 0 else (r.2.2.2.1.val - 1) * 1024) ∧
      CvStackInv (wordsToList kw) chunks r.2.2.2.1.val r.2.1 r.2.2.1 ⦄ := by
  let framed := BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)
  let chunks := BlincsSpec.splitChunks1024 framed
  have hflen : framed.length = 2 + ctx.val.length + msg.val.length := ctxFrame_length ctx msg
  have hsp := splitChunks1024_spec framed (by omega)
  have hchunks_len : chunks.length = (framed.length - 1) / 1024 + 1 := hsp.1
  have hfc_eq : full_chunks.val + 1 = chunks.length := hfc
  have hfc_lt54 : full_chunks.val < 2 ^ 54 := by have humax := usize_max_lt_2p64; omega
  unfold verified_path.hash_framed_multi_with_loop3
  apply loop.spec_decr_nat
    (inv := fun s =>
      s.2.2.2.1.val + s.2.2.2.2.2.2.1.val = full_chunks.val ∧
      s.2.2.2.1.val % 128 = 0 ∧
      s.2.2.2.2.2.2.2 = decide (s.2.2.2.1.val = 0) ∧
      s.1.val = first_msg_bytes.val + (if s.2.2.2.1.val = 0 then 0 else (s.2.2.2.1.val - 1) * 1024) ∧
      CvStackInv (wordsToList kw) chunks s.2.2.2.1.val s.2.1 s.2.2.1)
    (measure := fun s => s.2.2.2.2.2.2.1.val)
  · intro ⟨mp, stk, sl, cd, c, nx, rf, fp⟩ ⟨hsum, hmod, hfp, hmp, hstk⟩
    dsimp only at hsum hmod hfp hmp hstk
    unfold verified_path.hash_framed_multi_with_loop3.body
    by_cases hge : rf >= 128#usize
    · simp only [hge, ↓reduceIte]; have hrf_ge : 128 ≤ rf.val := hge
      have hmsg_bd : first_msg_bytes.val + (cd.val + 128 - 1) * 1024 ≤ msg.val.length := by omega
      have hbatch : (if fp then do
          let i ← 127#usize * 1024#usize
          let i1 ← mp + i
          let s ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := mp, «end» := i1 } msg
          let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut c)
          let s2 ← B.hash_chunks_with_first kw (some chunk0) s 0#u64 blincs_verify_kernels.KEYED_HASH s1
          let msg_pos2 ← mp + i
          let cvs2 := to_slice_mut_back s2
          ok (msg_pos2, cvs2, false)
        else do
          let i ← 128#usize * 1024#usize
          let i1 ← mp + i
          let s ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := mp, «end» := i1 } msg
          let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut c)
          let s2 ← B.hash_chunks_with_first kw none s cd blincs_verify_kernels.KEYED_HASH s1
          let msg_pos2 ← mp + i
          let cvs2 := to_slice_mut_back s2
          ok (msg_pos2, cvs2, fp)) ⦃ b =>
            b.2.2 = false ∧
            b.1.val = first_msg_bytes.val + (cd.val + 128 - 1) * 1024 ∧
            ∀ j (hj : j < 128),
              bytesToList (b.2.1.val[j]'(by have h : b.2.1.val.length = 128 := b.2.1.property; omega)) =
                subTreeCV (wordsToList kw) chunks (cd.val + j) 1 false ⦄ := by
        by_cases hfp_t : fp = true
        · simp only [hfp_t, ↓reduceIte]
          have hcd0 : cd.val = 0 := by rw [hfp_t] at hfp; exact of_decide_eq_true hfp.symm
          have hmp_eq : mp.val = first_msg_bytes.val := by rw [hmp]; simp [hcd0]
          have hmax := usize_max_ge
          step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
          step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := mp, «end» := i1 } msg
            (by show mp.val ≤ i1.val; omega) (by show i1.val ≤ msg.val.length; omega) as ⟨s, hs, hs_len⟩
          step as ⟨s1, bback, hs1, hbback⟩
          have hs1_len : s1.val.length = 128 := by rw [hs1]; exact c.property
          have hs_vlen : s.val.length = 127 * 1024 := by change s.length = 127 * 1024; omega
          step with batch_chunks_to_subtrees B hB kw ctx msg hctx htot_gt chunk0 hchunk0 0 128 (by decide) 0#u64 rfl
            (some chunk0) (by simp) s s1 (by omega) (by simpa using hs_vlen)
            (fun idx hidx => by
              have hg := slice_range_getElem msg mp i1 s hs hs_len (by omega) idx hidx
              rw [hg]; congr 1; simp only [↓reduceIte, Nat.add_zero]; rw [hmp_eq, hfmb])
            hs1_len as ⟨s2, hs2_len, hs2_get⟩
          step as ⟨mp2, hmp2⟩
          refine ⟨by omega, ?_⟩
          intro j hj
          have hval : (bback s2).val = s2.val := by rw [hbback]; exact Array.from_slice_val c s2 (by show s2.val.length = 128; omega)
          have hget : (bback s2).val[j]'(by have h : (bback s2).val.length = 128 := (bback s2).property; omega) = s2.val[j]'(by omega) := by
            simp [hval]
          rw [hget, hs2_get j hj]; simp [hcd0]; rfl
        · have hfp_f : fp = false := Bool.eq_false_iff.mpr hfp_t
          simp only [hfp_f, Bool.false_eq_true, ↓reduceIte]
          have hnz : cd.val ≠ 0 := by rw [hfp_f] at hfp; exact of_decide_eq_false hfp.symm
          have hmp_eq : mp.val = first_msg_bytes.val + (cd.val - 1) * 1024 := by rw [hmp]; simp only [hnz, ↓reduceIte]
          have hmax := usize_max_ge
          step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
          step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := mp, «end» := i1 } msg
            (by show mp.val ≤ i1.val; omega) (by show i1.val ≤ msg.val.length; omega) as ⟨s, hs, hs_len⟩
          step as ⟨s1, bback, hs1, hbback⟩
          have hs1_len : s1.val.length = 128 := by rw [hs1]; exact c.property
          have hs_vlen : s.val.length = 128 * 1024 := by change s.length = 128 * 1024; omega
          step with batch_chunks_to_subtrees B hB kw ctx msg hctx htot_gt chunk0 hchunk0 cd.val 128 (by decide) cd rfl
            none (by simp only [hnz, ↓reduceIte]) s s1 (by omega) (by simp only [hnz, ↓reduceIte, hs_vlen])
            (fun idx hidx => by
              have hg := slice_range_getElem msg mp i1 s hs hs_len (by omega) idx hidx
              rw [hg]; congr 1; simp only [hnz, ↓reduceIte]; rw [hmp_eq, hfmb])
            hs1_len as ⟨s2, hs2_len, hs2_get⟩
          step as ⟨mp2, hmp2⟩
          refine ⟨by omega, ?_⟩
          intro j hj
          have hval : (bback s2).val = s2.val := by rw [hbback]; exact Array.from_slice_val c s2 (by show s2.val.length = 128; omega)
          have hget : (bback s2).val[j]'(by have h : (bback s2).val.length = 128 := (bback s2).property; omega) = s2.val[j]'(by omega) := by
            simp [hval]
          rw [hget, hs2_get j hj]
      step with hbatch as ⟨mp1, c1, fp1, hfp1, hmp1, hc1⟩
      step with rust_reduce_pow2_cvs_with_spec B hB kw chunks cd.val 7 0 (by decide) (by omega) c1 nx 128#usize rfl
        (by intro j hj; simpa using hc1 j hj) as ⟨sub, c2, nx1, hsub, _⟩
      step as ⟨cd1, hcd1⟩; step as ⟨rf1, hrf1⟩
      step with u64_shr_val cd1 7#i32 (by decide) (by decide) as ⟨mc, hmc⟩
      have hstk_q : CvStackInv (wordsToList kw) chunks ((cd.val / 128) * 2 ^ 7) stk sl := by
        rw [show (cd.val / 128) * 2 ^ 7 = cd.val by omega]; exact hstk
      have hsub_q : bytesToList sub = subTreeCV (wordsToList kw) chunks ((cd.val / 128) * 2 ^ 7) (2 ^ 7) false := by
        rw [show (cd.val / 128) * 2 ^ 7 = cd.val by omega]; exact hsub
      step with rust_push_cv_merge_with_spec B hB kw chunks (cd.val / 128) 7
        (by omega) (by omega) stk sl sub mc (by rw [hmc]; omega)
        hstk_q hsub_q as ⟨sl1, stk1, hstk1⟩
      have hcd1_nz : ¬ (cd1.val = 0) := by omega
      refine ⟨by omega, by omega, by rw [hfp1, decide_eq_false hcd1_nz], ?_, ?_, by omega⟩
      · simp only [show cd1.val ≠ 0 by omega, ↓reduceIte]; rw [hmp1]; omega
      · rw [show cd1.val = (cd.val / 128 + 1) * 2 ^ 7 by omega]; exact hstk1
    · simp only [hge, ↓reduceIte]; apply wp_ok; dsimp only
      have hrf_lt : rf.val < 128 := by have : ¬ (128 ≤ rf.val) := hge; omega
      exact ⟨hsum, hmod, hrf_lt, hfp, hmp, hstk⟩
  · exact ⟨hsum0, hmod0, hfp0, hmp0, hstk0⟩

private theorem multi_loop4_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (chunks : List (List UInt8))
    (stk0 : Array (Array Std.U8 32#usize) 54#usize) (sl0 : Std.Usize) (cd0 : Std.U64)
    (cvs : Array (Array Std.U8 32#usize) 128#usize) (off left : Std.Usize)
    (hoff_le : off.val + left.val ≤ 128)
    (hbound : cd0.val + left.val < chunks.length)
    (hlt54 : cd0.val + left.val < 2 ^ 54)
    (hstk0 : CvStackInv (wordsToList kw) chunks cd0.val stk0 sl0)
    (hcvs : ∀ j (hj : j < left.val),
      bytesToList (cvs.val[off.val + j]'(by have h : cvs.val.length = 128 := cvs.property; omega)) =
        subTreeCV (wordsToList kw) chunks (cd0.val + j) 1 false) :
    verified_path.hash_framed_multi_with_loop4 B kw stk0 sl0 cd0 cvs off left 0#usize ⦃ r =>
      r.2.2.val = cd0.val + left.val ∧
      CvStackInv (wordsToList kw) chunks (cd0.val + left.val) r.1 r.2.1 ⦄ := by
  have hmax := usize_max_ge
  unfold verified_path.hash_framed_multi_with_loop4
  apply loop.spec_decr_nat
    (inv := fun s => s.2.2.2.val ≤ left.val ∧ s.2.2.1.val = cd0.val + s.2.2.2.val ∧
      CvStackInv (wordsToList kw) chunks (cd0.val + s.2.2.2.val) s.1 s.2.1)
    (measure := fun s => left.val - s.2.2.2.val)
  · intro ⟨stk, sl, cd, c⟩ ⟨hc_le, hcd_eq, hstk⟩
    dsimp only at hc_le hcd_eq hstk
    unfold verified_path.hash_framed_multi_with_loop4.body
    by_cases hlt : c < left
    · simp only [hlt, ↓reduceIte]; have hcv : c.val < left.val := hlt
      step as ⟨cd1, hcd1⟩; step as ⟨idx, hidx⟩; step as ⟨a, ha⟩
      have hstk_q : CvStackInv (wordsToList kw) chunks (cd.val * 2 ^ 0) stk sl := by simpa [hcd_eq] using hstk
      have ha_q : bytesToList a = subTreeCV (wordsToList kw) chunks (cd.val * 2 ^ 0) (2 ^ 0) false := by
        rw [ha]; simp only [Nat.pow_zero, Nat.mul_one, hcd_eq]
        have h1 := hcvs c.val hcv
        have heq : idx.val = off.val + c.val := hidx
        simpa only [heq] using h1
      step with rust_push_cv_merge_with_spec B hB kw chunks cd.val 0 (by omega) (by omega) stk sl a cd1
        (by omega) hstk_q ha_q as ⟨sl1, stk1, hstk1⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [show cd0.val + c1.val = (cd.val + 1) * 2 ^ 0 by omega]; exact hstk1
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hceq : c.val = left.val := by have : ¬ (c.val < left.val) := hlt; omega
      exact ⟨by omega, by rw [hceq] at hstk; exact hstk⟩
  · exact ⟨Nat.zero_le _, by simp, by simpa using hstk0⟩

theorem rust_hash_framed_multi_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (kw : Array Std.U32 8#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (htot_gt : 1024 < 2 + ctx.val.length + msg.val.length)
    (htot_le : 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    verified_path.hash_framed_multi_with B kw ctx msg ⦃ out =>
      bytesToList out = BlincsSpec.blake3TreeCV (wordsToList kw)
        (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)))
        0 BlincsSpec.flagKeyed true ⦄ := by
  unfold verified_path.hash_framed_multi_with
  have hmax := usize_max_ge
  have hclen : (Slice.len ctx).val = ctx.val.length := rfl
  have hmlen : (Slice.len msg).val = msg.val.length := rfl
  let framed := BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)
  let chunks := BlincsSpec.splitChunks1024 framed
  have hflen : framed.length = 2 + ctx.val.length + msg.val.length := ctxFrame_length ctx msg
  have hsp := splitChunks1024_spec framed (by omega)
  have hchunks_len : chunks.length = (framed.length - 1) / 1024 + 1 := hsp.1
  step as ⟨prefix_len, hplen⟩
  step as ⟨chunk01, hchunk01⟩; step as ⟨ctx_u8, hctx_u8⟩; step as ⟨a, ha⟩
  have hloop0 :
      verified_path.hash_framed_multi_with_loop0 ctx (Slice.len ctx) a 0#usize ⦃ chunk02 =>
        ∀ k (hk : k < 2 + ctx.val.length),
          u8ToUInt8 (chunk02.val[k]'(by have h : chunk02.val.length = 1024 := chunk02.property; omega)) =
            framed[k]'(by omega) ⦄ := by
    unfold verified_path.hash_framed_multi_with_loop0
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ ctx.val.length),
        ∀ k (hk : k < 2 + p.2.val),
          u8ToUInt8 (p.1.val[k]'(by have h : p.1.val.length = 1024 := p.1.property; omega)) = framed[k]'(by omega))
      (measure := fun p => ctx.val.length - p.2.val)
    · intro ⟨ch, i⟩ ⟨hi, hlo⟩; dsimp only at hi hlo
      unfold verified_path.hash_framed_multi_with_loop0.body
      by_cases hlt : i < Slice.len ctx
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < ctx.val.length := hlt
        step as ⟨b, hb⟩; step as ⟨idx, hidx⟩; step as ⟨ch', hch'⟩; step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hkeq : k = 2 + i.val
        · subst hkeq
          have hidx_eq : idx.val = 2 + i.val := by omega
          have hset := array_set_get_self ch idx b (by have h : (ch.set idx b).val.length = 1024 := (ch.set idx b).property; omega)
          rw [hch']; simp only [← hidx_eq]; rw [hset, hb]
          have hfg := ctxFrame_get ctx msg idx.val (by omega)
          change u8ToUInt8 (ctx.val[i.val]'(by omega)) = framed[idx.val]'(by omega)
          rw [hfg]; simp only [show idx.val ≠ 0 by omega, show idx.val ≠ 1 by omega,
            show idx.val < 2 + ctx.val.length by omega, ↓reduceDIte, show idx.val - 2 = i.val by omega]
        · rw [hch', array_set_get_ne _ _ _ _ _ (by omega)]; exact hlo k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hieq : i.val = ctx.val.length := by have : ¬ (i.val < ctx.val.length) := hlt; omega
        exact fun k hk => hlo k (by omega)
    · refine ⟨Nat.zero_le _, ?_⟩
      intro k hk; change k < 2 + 0 at hk
      have hfg := ctxFrame_get ctx msg k (by omega)
      by_cases hk0 : k = 0
      · subst hk0
        change u8ToUInt8 (a.val[0]'(by have h : a.val.length = 1024 := a.property; omega)) = framed[0]'(by omega)
        rw [ha, array_set_get_ne _ _ _ _ _ (by decide), hchunk01, array_set_get_0, hfg]; rfl
      · have hk1 : k = 1 := by omega
        subst hk1
        change u8ToUInt8 (a.val[1]'(by have h : a.val.length = 1024 := a.property; omega)) = framed[1]'(by omega)
        rw [ha, array_set_get_1, hctx_u8, u8_cast_usize_eq, hclen, hfg]; rfl
  step with hloop0 as ⟨chunk02, hchunk02⟩
  step as ⟨first_msg_bytes, hfmb⟩
  have hloop1 :
      verified_path.hash_framed_multi_with_loop1 msg prefix_len chunk02 first_msg_bytes 0#usize ⦃ chunk03 =>
        bytesToList chunk03 = framed.take 1024 ⦄ := by
    unfold verified_path.hash_framed_multi_with_loop1
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hj : p.2.val ≤ first_msg_bytes.val),
        ∀ k (hk : k < 2 + ctx.val.length + p.2.val),
          u8ToUInt8 (p.1.val[k]'(by have h : p.1.val.length = 1024 := p.1.property; omega)) = framed[k]'(by omega))
      (measure := fun p => first_msg_bytes.val - p.2.val)
    · intro ⟨ch, j⟩ ⟨hj, hlo⟩; dsimp only at hj hlo
      unfold verified_path.hash_framed_multi_with_loop1.body
      by_cases hlt : j < first_msg_bytes
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < first_msg_bytes.val := hlt
        step as ⟨b, hb⟩; step as ⟨idx, hidx⟩; step as ⟨ch', hch'⟩; step as ⟨j1, hj1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hkeq : k = 2 + ctx.val.length + j.val
        · subst hkeq
          have hidx_eq : idx.val = 2 + ctx.val.length + j.val := by omega
          have hset := array_set_get_self ch idx b (by have h : (ch.set idx b).val.length = 1024 := (ch.set idx b).property; omega)
          rw [hch']; simp only [← hidx_eq]; rw [hset, hb]
          have hfg := ctxFrame_get ctx msg idx.val (by omega)
          change u8ToUInt8 (msg.val[j.val]'(by omega)) = framed[idx.val]'(by omega)
          rw [hfg]; simp only [show idx.val ≠ 0 by omega, show idx.val ≠ 1 by omega,
            show ¬ (idx.val < 2 + ctx.val.length) by omega, ↓reduceDIte, show idx.val - (2 + ctx.val.length) = j.val by omega]
        · rw [hch', array_set_get_ne _ _ _ _ _ (by omega)]; exact hlo k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hjeq : j.val = first_msg_bytes.val := by have : ¬ (j.val < first_msg_bytes.val) := hlt; omega
        apply bytesToList_ext 1024 rfl (by simp; omega)
        intro k hk; rw [List.getElem_take]; exact hlo k (by omega)
    · exact ⟨Nat.zero_le _, fun k hk => hchunk02 k (by change k < 2 + ctx.val.length + 0 at hk; omega)⟩
  step with hloop1 as ⟨chunk03, hchunk03⟩
  step as ⟨rem_msg, hrm⟩
  step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨tail_len, htl⟩
  step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩; step as ⟨full_chunks, hfc_val⟩
  have hfc_eq : full_chunks.val + 1 = chunks.length := by omega
  have hfc_eq' : full_chunks.val + 1 = (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))).length := hfc_eq
  have hfc_lt54 : full_chunks.val < 2 ^ 54 := by have humax := usize_max_lt_2p64; omega
  have htail_pos : 1 ≤ tail_len.val ∧ tail_len.val ≤ 1024 := by omega
  have htail_sum : first_msg_bytes.val + (full_chunks.val - 1) * 1024 + tail_len.val = msg.val.length := by omega
  step with multi_loop2_spec B hB kw ctx msg hctx htot_gt htot_le chunk03 hchunk03 first_msg_bytes (by omega)
    _ _ _ _ _ full_chunks hfc_eq as ⟨mp, stk1, sl, cd, cvs1, next1, rf, fp, hsum2, hmod2, hrf2, hfp2, hmp2, hstk2⟩
  step with multi_loop3_spec B hB kw ctx msg hctx htot_gt htot_le chunk03 hchunk03 first_msg_bytes (by omega)
    full_chunks hfc_eq mp stk1 sl cd cvs1 next1 rf fp hsum2 (by omega) hfp2 hmp2 hstk2
    as ⟨mp1, stk2, sl1, cd1, cvs2, next2, rf1, fp1, hsum3, hmod3, hrf3, hfp3, hmp3, hstk3⟩
  have hfinish : ∀ (stkF : Array (Array Std.U8 32#usize) 54#usize) (slF : Std.Usize) (cdF : Std.U64) (mpF : Std.Usize),
      cdF.val = full_chunks.val →
      mpF.val = first_msg_bytes.val + (full_chunks.val - 1) * 1024 →
      CvStackInv (wordsToList kw) chunks full_chunks.val stkF slF →
      (do
        let cv ← verified_path.hash_chunk_slice_with B kw msg mpF tail_len cdF 0#u32
        verified_path.finalize_cv_stack_with B kw stkF slF cv) ⦃ out =>
          bytesToList out = BlincsSpec.blake3TreeCV (wordsToList kw) chunks 0 BlincsSpec.flagKeyed true ⦄ := by
    intro stkF slF cdF mpF hcdF hmpF hstkF
    step with rust_hash_chunk_slice_with_spec B hB kw msg mpF tail_len cdF 0#u32 (by omega) (by omega) (by omega) as ⟨cv, hcv⟩
    have hcv_sub : bytesToList cv = subTreeCV (wordsToList kw) chunks full_chunks.val 1 false := by
      rw [hcv, subTreeCV_one (wordsToList kw) chunks full_chunks.val (by omega) false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hctr : u64ToUInt64 cdF = UInt64.ofNat full_chunks.val := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change cdF.val = full_chunks.val % 2 ^ 64
        rw [hcdF, Nat.mod_eq_of_lt (by omega)]
      have hch_eq : ((sliceToList msg).drop mpF.val).take tail_len.val = chunks[full_chunks.val]'(by omega) := by
        rw [framed_chunk_eq_msg ctx msg hctx htot_gt full_chunks.val (by omega) (by omega)]
        rw [hmpF, show first_msg_bytes.val = 1024 - (2 + ctx.val.length) by omega]
        apply List.ext_getElem
        · simp [sliceToList]; omega
        · intro k h1 h2; simp [sliceToList]
      rw [hctr, hch_eq]; rfl
    step with rust_finalize_cv_stack_with_spec B hB kw chunks full_chunks.val (by omega) (by omega) stkF slF cv hstkF hcv_sub as ⟨out, hout⟩
    rw [hout]; unfold subTreeCV; rw [List.drop_zero, hfc_eq', List.take_length]
  by_cases hgt0 : rf1 > 0#usize
  · simp only [hgt0, ↓reduceIte]; have hrf_pos : 1 ≤ rf1.val := hgt0
    have hrc_step : (if fp1 then rf1 - 1#usize else ok rf1) ⦃ rc => rc.val = if cd1.val = 0 then rf1.val - 1 else rf1.val ⦄ := by
      by_cases hcd0 : cd1.val = 0
      · have hft : fp1 = true := by rw [hfp3, decide_eq_true hcd0]
        simp only [hft, hcd0, ↓reduceIte]; step as ⟨rc, hrc⟩; omega
      · have hff : fp1 = false := by rw [hfp3, decide_eq_false hcd0]
        simp only [hff, hcd0, Bool.false_eq_true, ↓reduceIte]; simp
    step with hrc_step as ⟨rc, hrc⟩
    have hfo_step : (if fp1 then ok (some chunk03) else ok none) ⦃ fo => fo = if cd1.val = 0 then some chunk03 else none ⦄ := by
      by_cases hcd0 : cd1.val = 0
      · have hft : fp1 = true := by rw [hfp3, decide_eq_true hcd0]
        simp [hft, hcd0]
      · have hff : fp1 = false := by rw [hfp3, decide_eq_false hcd0]
        simp [hff, hcd0]
    step with hfo_step as ⟨fo, hfo⟩
    have hmsg_bd : mp1.val + rc.val * 1024 = first_msg_bytes.val + (full_chunks.val - 1) * 1024 := by
      by_cases hcd0 : cd1.val = 0 <;> simp only [hcd0, ↓reduceIte] at hrc hmp3 <;> omega
    step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩
    step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := mp1, «end» := i6 } msg
      (by show mp1.val ≤ i6.val; omega) (by show i6.val ≤ msg.val.length; omega) as ⟨s, hs, hs_len⟩
    step as ⟨s1, cvs_back, hs1, hs1_len, hcvs_back⟩
    have hs1_vlen : s1.val.length = rf1.val := hs1_len
    have hs_vlen : s.val.length = (if cd1.val = 0 then rf1.val - 1 else rf1.val) * 1024 := by
      change s.length = _; omega
    step with batch_chunks_to_subtrees B hB kw ctx msg hctx htot_gt chunk03 hchunk03 cd1.val rf1.val hrf_pos cd1 rfl
      fo hfo s s1 (by omega) hs_vlen
      (fun idx hidx => by
        have hg := slice_range_getElem msg mp1 i6 s hs hs_len (by omega) idx hidx
        rw [hg]; congr 1; rw [hmp3, show first_msg_bytes.val = 1024 - (2 + ctx.val.length) by omega])
      hs1_vlen as ⟨s2, hs2_len, hs2_get⟩
    step as ⟨mp2, hmp2⟩
    let cvs4 := cvs_back s2
    have hcvs4_get : ∀ j (hj : j < rf1.val),
        bytesToList (cvs4.val[j]'(by have h : cvs4.val.length = 128 := cvs4.property; omega)) =
          subTreeCV (wordsToList kw) chunks (cd1.val + j) 1 false := by
      intro j hj
      have hbl := hcvs_back s2
      have hget := List.getElem_setSlice!_middle cvs2.val s2.val 0 j (by have h : cvs2.val.length = 128 := cvs2.property; omega)
      have hopt := congrArg (fun l => l[j]?) hbl
      rw [List.getElem?_eq_getElem (by have h : cvs4.val.length = 128 := cvs4.property; omega : j < cvs4.val.length),
          List.getElem?_eq_getElem (by rw [List.length_setSlice!]; have h : cvs2.val.length = 128 := cvs2.property; omega)] at hopt
      rw [Option.some.inj hopt, hget]; simpa using hs2_get j hj
    have htail_branch :
        (if rf1 >= 64#usize then do
            let (sub, cvs5, _) ← verified_path.reduce_pow2_cvs_with B kw cvs4 next2 64#usize
            let cd3 ← cd1 + 64#u64
            let i7 ← cd3 >>> 6#i32
            let (sl3, stk4) ← verified_path.push_cv_merge_with B kw stk2 sl1 sub i7
            let left1 ← rf1 - 64#usize
            ok (stk4, sl3, cd3, cvs5, 64#usize, left1)
          else ok (stk2, sl1, cd1, cvs4, 0#usize, rf1)) ⦃ b =>
            ∃ (_ : b.2.2.2.2.1.val + b.2.2.2.2.2.val ≤ 128),
              b.2.2.1.val + b.2.2.2.2.2.val = full_chunks.val ∧
              CvStackInv (wordsToList kw) chunks b.2.2.1.val b.1 b.2.1 ∧
              ∀ j (hj : j < b.2.2.2.2.2.val),
                bytesToList (b.2.2.2.1.val[b.2.2.2.2.1.val + j]'(by have h : b.2.2.2.1.val.length = 128 := b.2.2.2.1.property; omega)) =
                  subTreeCV (wordsToList kw) chunks (b.2.2.1.val + j) 1 false ⦄ := by
      by_cases hge64 : rf1 >= 64#usize
      · simp only [hge64, ↓reduceIte]; have hrf64 : 64 ≤ rf1.val := hge64
        step with rust_reduce_pow2_cvs_with_spec B hB kw chunks cd1.val 6 0 (by decide) (by omega) cvs4 next2 64#usize rfl
          (by intro j hj; simpa using hcvs4_get j (by omega)) as ⟨sub, cvs5, _, hsub, hcvs5_pres⟩
        step as ⟨cd3, hcd3⟩
        step with u64_shr_val cd3 6#i32 (by decide) (by decide) as ⟨i7, hi7⟩
        have hstk_q : CvStackInv (wordsToList kw) chunks ((cd1.val / 64) * 2 ^ 6) stk2 sl1 := by
          rw [show (cd1.val / 64) * 2 ^ 6 = cd1.val by omega]; exact hstk3
        have hsub_q : bytesToList sub = subTreeCV (wordsToList kw) chunks ((cd1.val / 64) * 2 ^ 6) (2 ^ 6) false := by
          rw [show (cd1.val / 64) * 2 ^ 6 = cd1.val by omega]; exact hsub
        step with rust_push_cv_merge_with_spec B hB kw chunks (cd1.val / 64) 6
          (by omega) (by omega) stk2 sl1 sub i7 (by rw [hi7]; omega) hstk_q hsub_q as ⟨sl3, stk4, hstk4⟩
        step as ⟨left1, hleft1⟩
        refine ⟨by show 64 + left1.val ≤ 128; omega, by omega, ?_, ?_⟩
        · rw [show cd3.val = (cd1.val / 64 + 1) * 2 ^ 6 by omega]; exact hstk4
        · intro j hj
          have hpres := hcvs5_pres (64 + j) (by show 64 ≤ 64 + j; omega) (by omega)
          change bytesToList (cvs5.val[64 + j]'_) = _
          rw [hpres, hcvs4_get (64 + j) (by omega)]; congr 1; omega
      · simp only [hge64, ↓reduceIte]; apply wp_ok; dsimp only
        refine ⟨by show 0 + rf1.val ≤ 128; omega, by omega, hstk3, ?_⟩
        intro j hj; change bytesToList (cvs4.val[0 + j]'_) = _; simpa using hcvs4_get j hj
    step with htail_branch as ⟨stk3, sl2, cd2, cvs3, off, left, hoff4, hsum4, hstk4, hcvs3⟩
    step with multi_loop4_spec B hB kw chunks stk3 sl2 cd2 cvs3 off left hoff4 (by omega) (by omega) hstk4 hcvs3
      as ⟨stk4, sl3, cd3, hcd3, hstk5⟩
    exact hfinish stk4 sl3 cd3 mp2 (by omega) (by omega) (by rw [← hsum4]; exact hstk5)
  · simp only [hgt0, ↓reduceIte]
    have hrf0 : rf1.val = 0 := by have : ¬ (0 < rf1.val) := hgt0; omega
    have hcd_eq : cd1.val = full_chunks.val := by omega
    have hmp_eq : mp1.val = first_msg_bytes.val + (full_chunks.val - 1) * 1024 := by
      rw [hmp3, hcd_eq]; simp only [show full_chunks.val ≠ 0 by omega, ↓reduceIte]
    exact hfinish stk2 sl1 cd1 mp1 hcd_eq hmp_eq (by rw [← hcd_eq]; exact hstk3)

/-- Top-level parametric theorem for flagship `verified_path.hash_d_msg_framed_with B`! -/
theorem rust_hash_d_msg_framed_with_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (k_msg : Array Std.U8 32#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (htot_le : 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    verified_path.hash_d_msg_framed_with B k_msg ctx msg ⦃ out =>
      bytesToList out = BlincsSpec.blake3Keyed (bytesToList k_msg)
        (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)) ⦄ := by
  unfold verified_path.hash_d_msg_framed_with
  have hmax := usize_max_ge
  have hclen : (Slice.len ctx).val = ctx.val.length := rfl
  have hmlen : (Slice.len msg).val = msg.val.length := rfl
  step with rust_key_bytes_to_words_spec k_msg as ⟨kw, hkw⟩
  step as ⟨prefix_len, hplen⟩
  have hkey_eq : ∀ out : Array Std.U8 32#usize,
      bytesToList out = BlincsSpec.blake3TreeCV (wordsToList kw)
        (BlincsSpec.splitChunks1024 (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)))
        0 BlincsSpec.flagKeyed true →
      bytesToList out = BlincsSpec.blake3Keyed (bytesToList k_msg)
        (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)) := by
    intro out hout; unfold BlincsSpec.blake3Keyed; rw [← hkw]; exact hout
  by_cases h64 : prefix_len <= 64#usize
  · simp only [h64, ↓reduceIte]; have hp64 : prefix_len.val ≤ 64 := h64
    step as ⟨r64, hr64⟩
    by_cases hm64 : Slice.len msg <= r64
    · simp only [hm64, ↓reduceIte]; have hle : msg.val.length ≤ r64.val := hm64
      step with rust_hash_framed_1blk_with_spec B hB kw ctx msg hctx (by omega) as ⟨out, hout⟩
      exact hkey_eq out hout
    · simp only [hm64, ↓reduceIte]; have hgt64 : r64.val < msg.val.length := by have : ¬ (msg.val.length ≤ r64.val) := hm64; omega
      have hp128 : prefix_len <= 128#usize := by show prefix_len.val ≤ 128; omega
      simp only [hp128, ↓reduceIte]
      step as ⟨r128, hr128⟩
      by_cases hm128 : Slice.len msg <= r128
      · simp only [hm128, ↓reduceIte]; have hle : msg.val.length ≤ r128.val := hm128
        step with rust_hash_framed_2blk_with_spec B hB kw ctx msg hctx (by omega) (by omega) as ⟨out, hout⟩
        exact hkey_eq out hout
      · simp only [hm128, ↓reduceIte]
        step as ⟨r1024, hr1024⟩
        by_cases hm1024 : Slice.len msg <= r1024
        · simp only [hm1024, ↓reduceIte]; have hle : msg.val.length ≤ r1024.val := hm1024
          step with rust_hash_framed_1chunk_with_spec B hB kw ctx msg hctx (by omega) as ⟨out, hout⟩
          exact hkey_eq out hout
        · simp only [hm1024, ↓reduceIte]; have hgt1024 : r1024.val < msg.val.length := by have : ¬ (msg.val.length ≤ r1024.val) := hm1024; omega
          step with rust_hash_framed_multi_with_spec B hB kw ctx msg hctx (by omega) htot_le as ⟨out, hout⟩
          exact hkey_eq out hout
  · simp only [h64, ↓reduceIte]; have hp_gt64 : 64 < prefix_len.val := by have : ¬ (prefix_len.val ≤ 64) := h64; omega
    by_cases h128 : prefix_len <= 128#usize
    · simp only [h128, ↓reduceIte]; have hp128 : prefix_len.val ≤ 128 := h128
      step as ⟨r128, hr128⟩
      by_cases hm128 : Slice.len msg <= r128
      · simp only [hm128, ↓reduceIte]; have hle : msg.val.length ≤ r128.val := hm128
        step with rust_hash_framed_2blk_with_spec B hB kw ctx msg hctx (by omega) (by omega) as ⟨out, hout⟩
        exact hkey_eq out hout
      · simp only [hm128, ↓reduceIte]
        step as ⟨r1024, hr1024⟩
        by_cases hm1024 : Slice.len msg <= r1024
        · simp only [hm1024, ↓reduceIte]; have hle : msg.val.length ≤ r1024.val := hm1024
          step with rust_hash_framed_1chunk_with_spec B hB kw ctx msg hctx (by omega) as ⟨out, hout⟩
          exact hkey_eq out hout
        · simp only [hm1024, ↓reduceIte]; have hgt1024 : r1024.val < msg.val.length := by have : ¬ (msg.val.length ≤ r1024.val) := hm1024; omega
          step with rust_hash_framed_multi_with_spec B hB kw ctx msg hctx (by omega) htot_le as ⟨out, hout⟩
          exact hkey_eq out hout
    · simp only [h128, ↓reduceIte]
      step as ⟨r1024, hr1024⟩
      by_cases hm1024 : Slice.len msg <= r1024
      · simp only [hm1024, ↓reduceIte]; have hle : msg.val.length ≤ r1024.val := hm1024
        step with rust_hash_framed_1chunk_with_spec B hB kw ctx msg hctx (by omega) as ⟨out, hout⟩
        exact hkey_eq out hout
      · simp only [hm1024, ↓reduceIte]; have hgt1024 : r1024.val < msg.val.length := by have : ¬ (msg.val.length ≤ r1024.val) := hm1024; omega
        step with rust_hash_framed_multi_with_spec B hB kw ctx msg hctx (by omega) htot_le as ⟨out, hout⟩
        exact hkey_eq out hout

end BlincsTreeHashProof
