/-
  PureBackendProof.lean — Unconditional Lean 4.36.0 proof of
    `pure_backend_sound : VerifyBackendSound PureBackend`
  down to 7-round stock `BLAKE3f` with ZERO axioms, ZERO sorryAx, ZERO ofReduceBool.
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSpec
import BackendContract

open Aeneas Aeneas.Std Result
open blincs_verify
open BlincsFlagshipProof

namespace BlincsPureBackendProof

private theorem u32_add_bridge (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_add x y) = u32ToUInt32 x + u32ToUInt32 y := by
  cases x; cases y; rfl

private theorem u32_of_bv_eq {x : Std.U32} {y : UInt32} (h : x.bv = y.toBitVec) :
    u32ToUInt32 x = y := by
  apply UInt32.eq_of_toBitVec_eq; exact h

private theorem wordsToList_make {n : Std.Usize} (l : List Std.U32) (hl : l.length = n.val) :
    wordsToList (Array.make n l hl) = l.map u32ToUInt32 := by
  unfold wordsToList; simp [Array.make]

private theorem slice_set_get_self {α : Type} (s : Slice α) (i : Std.Usize) (v : α)
    (hi : i.val < (s.set i v).val.length) :
    (s.set i v).val[i.val]'hi = v := by
  have hval : (s.set i v).val = s.val.set i.val v := by simp
  simp only [hval, List.getElem_set_self]

private theorem slice_set_get_ne {α : Type} (s : Slice α) (i : Std.Usize) (v : α)
    (k : Nat) (hk : k < (s.set i v).val.length) (hne : i.val ≠ k) :
    (s.set i v).val[k]'hk = s.val[k]'(by simpa [Slice.set_length] using hk) := by
  have hval : (s.set i v).val = s.val.set i.val v := by simp
  simp only [hval, List.getElem_set_ne hne]

private theorem wordsToBytes_length (ws : List UInt32) :
    (BlincsSpec.wordsToBytes ws).length = 4 * ws.length := by
  unfold BlincsSpec.wordsToBytes
  induction ws with
  | nil => simp
  | cons w tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    simp only [BlincsSpec.storeLE32, List.length_cons, List.length_nil]
    omega

private theorem wordsToBytes_getElem (ws : List UInt32) (idx : Nat) (h : idx < 4 * ws.length) :
    (BlincsSpec.wordsToBytes ws)[idx]'(by rw [wordsToBytes_length]; exact h) =
      (BlincsSpec.storeLE32 (ws.getD (idx / 4) 0))[idx % 4]'(by unfold BlincsSpec.storeLE32; simp; omega) := by
  induction ws generalizing idx with
  | nil => simp at h
  | cons w tl ih =>
    unfold BlincsSpec.wordsToBytes
    simp only [List.flatMap_cons]
    have h4 : (BlincsSpec.storeLE32 w).length = 4 := rfl
    by_cases hlt : idx < 4
    · rw [List.getElem_append_left (by omega)]
      have hq : idx / 4 = 0 := by omega
      have hr : idx % 4 = idx := by omega
      simp only [hq, hr, List.getD_cons_zero]
    · rw [List.getElem_append_right (by omega)]
      have hih := ih (idx - 4) (by simp at h; omega)
      have hq : idx / 4 = (idx - 4) / 4 + 1 := by omega
      have hr : idx % 4 = (idx - 4) % 4 := by omega
      simp only [h4, hq, hr, List.getD_cons_succ]
      exact hih

private theorem u32_from_le_bytes_bv_bridge (r : Std.U32) (b0 b1 b2 b3 : Std.U8)
    (h : r.bv = BitVec.cast (show 8 * (List.map UScalar.bv (Array.make 4#usize [b0, b1, b2, b3]).val).length = UScalarTy.U32.numBits by simp [Array.make])
          (BitVec.fromLEBytes (List.map UScalar.bv (Array.make 4#usize [b0, b1, b2, b3]).val))) :
    u32ToUInt32 r =
      (u8ToUInt8 b0).toUInt32 ||| ((u8ToUInt8 b1).toUInt32 <<< 8) |||
      ((u8ToUInt8 b2).toUInt32 <<< 16) ||| ((u8ToUInt8 b3).toUInt32 <<< 24) := by
  have heq : r = core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) := by
    apply UScalar.eq_of_val_eq
    exact congrArg BitVec.toNat h
  rw [heq]
  exact u32_from_le_bytes_bridge b0 b1 b2 b3

private theorem u32_to_le_bytes_val_bridge (b : Array Std.U8 4#usize) (w : Std.U32)
    (h : b.val = List.map (@UScalar.mk UScalarTy.U8) w.bv.toLEBytes) :
    bytesToList b = BlincsSpec.storeLE32 (u32ToUInt32 w) := by
  have heq : b = core.num.U32.to_le_bytes w := by
    apply Aeneas.Std.Array.ext
    rw [h]; simp [core.num.U32.to_le_bytes]
  rw [heq]
  exact u32_to_le_bytes_bridge w

-- ========================================================================== --
-- 1. Endian Codecs (`key_bytes_to_words`, `words_to_bytes16`, `words_to_bytes32`)
-- ========================================================================== --

@[step]
theorem rust_key_bytes_to_words_spec (key : Array Std.U8 32#usize) :
    blincs_verify_kernels.key_bytes_to_words key ⦃ out =>
      wordsToList out = BlincsSpec.bytesToWords (bytesToList key) 8 ⦄ := by
  unfold blincs_verify_kernels.key_bytes_to_words blincs_verify_kernels.key_bytes_to_words_loop
  have hkey32 : key.val.length = 32 := key.property
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 8),
      ∀ k (hk : k < p.2.val),
        u32ToUInt32 (p.1.val[k]'(by have hp : p.1.val.length = 8 := p.1.property; omega)) =
          BlincsSpec.loadLE32 (bytesToList key) (4 * k))
    (measure := fun p => 8 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold blincs_verify_kernels.key_bytes_to_words_loop.body
    by_cases hlt : i < 8#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 8 := hlt; step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        rw [a_post, array_set_get_self, u32_from_le_bytes_bv_bridge i8 i1 i3 i5 i7 i8_post]
        unfold BlincsSpec.loadLE32 bytesToList
        have hm : (key.val.map u8ToUInt8).length = 32 := by rw [List.length_map, hkey32]
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
            List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        simp only [List.getElem_map, i1_post, i3_post, i5_post, i7_post, o_post, i2_post, i4_post, i6_post]
      · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv k (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi8 : i.val = 8 := by have : ¬ (i.val < 8) := hlt; omega
      apply wordsToList_ext 8 rfl (by unfold BlincsSpec.bytesToWords; simp)
      intro k hk
      unfold BlincsSpec.bytesToWords; simp only [List.getElem_map, List.getElem_range]
      exact hinv k (by omega)
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_words_to_bytes16_spec (w : Array Std.U32 8#usize) :
    blincs_verify_kernels.words_to_bytes16 w ⦃ out =>
      bytesToList out = (BlincsSpec.wordsToBytes (wordsToList w)).take 16 ⦄ := by
  unfold blincs_verify_kernels.words_to_bytes16 blincs_verify_kernels.words_to_bytes16_loop
  have hw8 : w.val.length = 8 := w.property
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 4),
      ∀ k (hk : k < p.2.val),
        ∀ r (hr : r < 4),
          u8ToUInt8 (p.1.val[4 * k + r]'(by have hp : p.1.val.length = 16 := p.1.property; omega)) =
            (BlincsSpec.storeLE32 ((wordsToList w).getD k 0))[r]'(by unfold BlincsSpec.storeLE32; simp; omega))
    (measure := fun p => 4 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold blincs_verify_kernels.words_to_bytes16_loop.body
    by_cases hlt : i < 4#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 4 := hlt; step*
      have hb_eq : bytesToList b = BlincsSpec.storeLE32 ((wordsToList w).getD i.val 0) := by
        rw [u32_to_le_bytes_val_bridge b i1 b_post, i1_post, wordsToList_get]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk r hr
      by_cases hki : k = i.val
      · subst hki
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl
        · rw [a_post, out3_post, out2_post, out1_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega)]
          have hidx : 4 * i.val + 0 = o.val := by omega
          simp only [hidx]; rw [array_set_get_self, i2_post]
          have hget : u8ToUInt8 b.val[0] = (bytesToList b)[0]'(by rw [bytesToList_length]; decide) := by
            unfold bytesToList; simp
          rw [hget]; simp only [hb_eq]
        · rw [a_post, out3_post, out2_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
          have hidx : 4 * i.val + 1 = i4.val := by omega
          simp only [hidx]; rw [array_set_get_self, i3_post]
          have hget : u8ToUInt8 b.val[1] = (bytesToList b)[1]'(by rw [bytesToList_length]; decide) := by
            unfold bytesToList; simp
          rw [hget]; simp only [hb_eq]
        · rw [a_post, out3_post, array_set_get_ne _ _ _ _ _ (by omega)]
          have hidx : 4 * i.val + 2 = i6.val := by omega
          simp only [hidx]; rw [array_set_get_self, i5_post]
          have hget : u8ToUInt8 b.val[2] = (bytesToList b)[2]'(by rw [bytesToList_length]; decide) := by
            unfold bytesToList; simp
          rw [hget]; simp only [hb_eq]
        · rw [a_post]
          have hidx : 4 * i.val + 3 = i8.val := by omega
          simp only [hidx]; rw [array_set_get_self, i7_post]
          have hget : u8ToUInt8 b.val[3] = (bytesToList b)[3]'(by rw [bytesToList_length]; decide) := by
            unfold bytesToList; simp
          rw [hget]; simp only [hb_eq]
      · rw [a_post, out3_post, out2_post, out1_post,
            array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
            array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
        exact hinv k (by omega) r hr
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi4 : i.val = 4 := by have : ¬ (i.val < 4) := hlt; omega
      have hwl : (wordsToList w).length = 8 := wordsToList_length w
      apply bytesToList_ext 16 rfl (by rw [List.length_take, wordsToBytes_length, hwl]; decide)
      intro idx hidx16
      simp only [List.getElem_take]
      rw [wordsToBytes_getElem (wordsToList w) idx (by omega)]
      have hq := hinv (idx / 4) (by omega) (idx % 4) (by omega)
      have hdm : 4 * (idx / 4) + idx % 4 = idx := by omega
      simp only [hdm] at hq; exact hq
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_words_to_bytes32_spec (w : Array Std.U32 8#usize) :
    blincs_verify_kernels.words_to_bytes32 w ⦃ out =>
      bytesToList out = BlincsSpec.wordsToBytes (wordsToList w) ⦄ := by
  unfold blincs_verify_kernels.words_to_bytes32 blincs_verify_kernels.words_to_bytes32_loop
  have hw8 : w.val.length = 8 := w.property
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 8),
      ∀ k (hk : k < p.2.val),
        ∀ r (hr : r < 4),
          u8ToUInt8 (p.1.val[4 * k + r]'(by have hp : p.1.val.length = 32 := p.1.property; omega)) =
            (BlincsSpec.storeLE32 ((wordsToList w).getD k 0))[r]'(by unfold BlincsSpec.storeLE32; simp; omega))
    (measure := fun p => 8 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold blincs_verify_kernels.words_to_bytes32_loop.body
    by_cases hlt : i < 8#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 8 := hlt; step*
      have hb_eq : bytesToList b = BlincsSpec.storeLE32 ((wordsToList w).getD i.val 0) := by
        rw [u32_to_le_bytes_val_bridge b i1 b_post, i1_post, wordsToList_get]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk r hr
      by_cases hki : k = i.val
      · subst hki
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl
        · rw [a_post, out3_post, out2_post, out1_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega)]
          have hidx : 4 * i.val + 0 = o.val := by omega
          simp only [hidx]; rw [array_set_get_self, i2_post]
          have hget : u8ToUInt8 b.val[0] = (bytesToList b)[0]'(by rw [bytesToList_length]; decide) := by
            unfold bytesToList; simp
          rw [hget]; simp only [hb_eq]
        · rw [a_post, out3_post, out2_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
          have hidx : 4 * i.val + 1 = i4.val := by omega
          simp only [hidx]; rw [array_set_get_self, i3_post]
          have hget : u8ToUInt8 b.val[1] = (bytesToList b)[1]'(by rw [bytesToList_length]; decide) := by
            unfold bytesToList; simp
          rw [hget]; simp only [hb_eq]
        · rw [a_post, out3_post, array_set_get_ne _ _ _ _ _ (by omega)]
          have hidx : 4 * i.val + 2 = i6.val := by omega
          simp only [hidx]; rw [array_set_get_self, i5_post]
          have hget : u8ToUInt8 b.val[2] = (bytesToList b)[2]'(by rw [bytesToList_length]; decide) := by
            unfold bytesToList; simp
          rw [hget]; simp only [hb_eq]
        · rw [a_post]
          have hidx : 4 * i.val + 3 = i8.val := by omega
          simp only [hidx]; rw [array_set_get_self, i7_post]
          have hget : u8ToUInt8 b.val[3] = (bytesToList b)[3]'(by rw [bytesToList_length]; decide) := by
            unfold bytesToList; simp
          rw [hget]; simp only [hb_eq]
      · rw [a_post, out3_post, out2_post, out1_post,
            array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
            array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
        exact hinv k (by omega) r hr
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi8 : i.val = 8 := by have : ¬ (i.val < 8) := hlt; omega
      have hwl : (wordsToList w).length = 8 := wordsToList_length w
      apply bytesToList_ext 32 rfl (by rw [wordsToBytes_length, hwl])
      intro idx hidx32
      rw [wordsToBytes_getElem (wordsToList w) idx (by omega)]
      have hq := hinv (idx / 4) (by omega) (idx % 4) (by omega)
      have hdm : 4 * (idx / 4) + idx % 4 = idx := by omega
      simp only [hdm] at hq; exact hq
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

-- ========================================================================== --
-- 2. Pure-Rust 7-Round Stock BLAKE3 Compression ≡ BlincsSpec.blake3CompressCV
-- ========================================================================== --

@[step]
theorem rust_rotr32_spec (x n : Std.U32) (hn1 : 0 < n.val) (hn2 : n.val < 32) :
    blincs_verify_kernels.pure.rotr32 x n ⦃ out =>
      u32ToUInt32 out = BlincsSpec.rotr32 (u32ToUInt32 x) (u32ToUInt32 n) ⦄ := by
  unfold blincs_verify_kernels.pure.rotr32
  step as ⟨i, hi, hi1_bv⟩
  step as ⟨i1, hi1⟩
  have hi1_lt : i1.val < 32 := by omega
  step as ⟨i2, hi2, hi2_bv⟩
  apply UInt32.eq_of_toBitVec_eq
  unfold BlincsSpec.rotr32 u32ToUInt32
  apply BitVec.eq_of_getLsbD_eq
  intro idx hidx
  have hlt32 : idx < 32 := hidx
  change (i.bv ||| i2.bv).getLsbD idx = _
  have hi_bv' : i.bv.getLsbD idx = (x.bv >>> n.val).getLsbD idx := congrArg (fun v => v.getLsbD idx) hi1_bv
  have hi2_bv' : i2.bv.getLsbD idx = (x.bv <<< i1.val).getLsbD idx := congrArg (fun v => v.getLsbD idx) hi2_bv
  rw [BitVec.getLsbD_or, hi_bv', hi2_bv', hi1, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft, BitVec.getLsbD_or]
  have hmod1 : (n.bv % 32).toNat = n.val := by
    rw [BitVec.toNat_umod]; exact Nat.mod_eq_of_lt hn2
  have hmod2 : ((32 - UInt32.ofBitVec n.bv).toBitVec % 32).toNat = 32 - n.val := by
    rw [BitVec.toNat_umod]
    have hsub : (32 - UInt32.ofBitVec n.bv).toBitVec.toNat = 32 - n.val := by
      have h1 : (32 - UInt32.ofBitVec n.bv).toBitVec = (32#32 - n.bv) := rfl
      rw [h1, BitVec.toNat_sub, show (32#32).toNat = 32 by decide]
      have hnv : n.bv.toNat = n.val := rfl
      rw [hnv]
      have hlt : 2 ^ 32 - n.val + 32 = 2 ^ 32 + (32 - n.val) := by omega
      rw [hlt, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsub, show (32 : BitVec 32).toNat = 32 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have hr : ∀ (a s : BitVec 32), (a >>> s).getLsbD idx = a.getLsbD (s.toNat + idx) := by
    intro a s; change (a >>> s.toNat).getLsbD idx = _; rw [BitVec.getLsbD_ushiftRight]
  have hl : ∀ (a s : BitVec 32), (a <<< s).getLsbD idx = (decide (s.toNat ≤ idx) && a.getLsbD (idx - s.toNat)) := by
    intro a s; change (a <<< s.toNat).getLsbD idx = _; rw [BitVec.getLsbD_shiftLeft]
    by_cases hc : idx < s.toNat
    · have : ¬ (s.toNat ≤ idx) := by omega
      simp [hlt32, hc, this]
    · have : s.toNat ≤ idx := by omega
      simp [hlt32, hc, this]
  rw [hr, hl, hmod1, hmod2]
  by_cases hc : idx < 32 - n.val
  · have : ¬ (32 - n.val ≤ idx) := by omega
    simp [hlt32, hc, this]
  · have : 32 - n.val ≤ idx := by omega
    simp [hlt32, hc, this]

@[step]
theorem rust_g_spec (s : Array Std.U32 16#usize) (a b c d : Std.Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16)
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (had : a.val ≠ d.val)
    (hbc : b.val ≠ c.val) (hbd : b.val ≠ d.val) (hcd : c.val ≠ d.val)
    (mx my : Std.U32) :
    blincs_verify_kernels.pure.g s a b c d mx my ⦃ out =>
      wordsToList out =
        BlincsSpec.gAt (wordsToList s) a.val b.val c.val d.val
          (u32ToUInt32 mx) (u32ToUInt32 my) ⦄ := by
  unfold blincs_verify_kernels.pure.g
  step*
  have hu32_add : ∀ {r x y : Std.U32}, r = core.num.U32.wrapping_add x y →
      u32ToUInt32 r = u32ToUInt32 x + u32ToUInt32 y := fun h => h ▸ u32_add_bridge _ _
  have hu32_xor : ∀ {r x y : Std.U32}, r.bv = x.bv ^^^ y.bv →
      u32ToUInt32 r = u32ToUInt32 x ^^^ u32ToUInt32 y := fun h => u32_of_bv_eq h
  have hset : ∀ {xs ys : Array Std.U32 16#usize} {k : Std.Usize} {v : Std.U32},
      ys = xs.set k v →
      wordsToList ys = (wordsToList xs).set k.val (u32ToUInt32 v) := fun h => by
    subst h; unfold wordsToList; simp [List.map_set]
  have hlen : ∀ (xs : Array Std.U32 16#usize), xs.val.length = 16 := fun xs => xs.property
  have hset_get_self : ∀ {xs : Array Std.U32 16#usize} {k : Std.Usize} {v : Std.U32} (hk : k.val < 16),
      u32ToUInt32 ((xs.set k v).val[k.val]'(by rw [hlen]; exact hk)) = u32ToUInt32 v := fun hk => by
    rw [array_set_get_self]
  have hset_get_ne : ∀ {xs : Array Std.U32 16#usize} {k j : Std.Usize} {v : Std.U32} (hj : j.val < 16) (hne : k.val ≠ j.val),
      u32ToUInt32 ((xs.set k v).val[j.val]'(by rw [hlen]; exact hj)) =
      u32ToUInt32 (xs.val[j.val]'(by rw [hlen]; exact hj)) := fun hj hne => by
    rw [array_set_get_ne _ _ _ _ _ hne]
  have hi3 : u32ToUInt32 i3 = (wordsToList s).getD a.val 0 + (wordsToList s).getD b.val 0 + u32ToUInt32 mx := by
    rw [hu32_add i3_post, hu32_add i2_post, i_post, i1_post, wordsToList_get, wordsToList_get]
  have hi7 : u32ToUInt32 i7 = BlincsSpec.rotr32 ((wordsToList s).getD d.val 0 ^^^ u32ToUInt32 i3) 16 := by
    rw [i7_post, hu32_xor i6_post1, i4_post, i5_post, s1_post, hset_get_ne hd had, hset_get_self ha, wordsToList_get]; rfl
  have hi10 : u32ToUInt32 i10 = (wordsToList s).getD c.val 0 + u32ToUInt32 i7 := by
    rw [hu32_add i10_post, i8_post, i9_post, s2_post, hset_get_ne hc hcd.symm, hset_get_self hd, s1_post,
        hset_get_ne hc hac, wordsToList_get]
  have hi14 : u32ToUInt32 i14 = BlincsSpec.rotr32 ((wordsToList s).getD b.val 0 ^^^ u32ToUInt32 i10) 12 := by
    rw [i14_post, hu32_xor i13_post1, i11_post, i12_post, s3_post, hset_get_ne hb hbc.symm, hset_get_self hc,
        s2_post, hset_get_ne hb hbd.symm, s1_post, hset_get_ne hb hab, wordsToList_get]; rfl
  have hi18 : u32ToUInt32 i18 = u32ToUInt32 i3 + u32ToUInt32 i14 + u32ToUInt32 my := by
    rw [hu32_add i18_post, hu32_add i17_post, i15_post, i16_post, s4_post, hset_get_ne ha hab.symm, hset_get_self hb,
        s3_post, hset_get_ne ha hac.symm, s2_post, hset_get_ne ha had.symm, s1_post, hset_get_self ha]
  have hi22 : u32ToUInt32 i22 = BlincsSpec.rotr32 (u32ToUInt32 i7 ^^^ u32ToUInt32 i18) 8 := by
    rw [i22_post, hu32_xor i21_post1, i19_post, i20_post, s5_post, hset_get_ne hd had, hset_get_self ha,
        s4_post, hset_get_ne hd hbd, s3_post, hset_get_ne hd hcd, s2_post, hset_get_self hd]; rfl
  have hi25 : u32ToUInt32 i25 = u32ToUInt32 i10 + u32ToUInt32 i22 := by
    rw [hu32_add i25_post, i23_post, i24_post, s6_post, hset_get_ne hc hcd.symm, hset_get_self hd,
        s5_post, hset_get_ne hc hac, s4_post, hset_get_ne hc hbc, s3_post, hset_get_self hc]
  have hi29 : u32ToUInt32 i29 = BlincsSpec.rotr32 (u32ToUInt32 i14 ^^^ u32ToUInt32 i25) 7 := by
    rw [i29_post, hu32_xor i28_post1, i26_post, i27_post, s7_post, hset_get_ne hb hbc.symm, hset_get_self hc,
        s6_post, hset_get_ne hb hbd.symm, s5_post, hset_get_ne hb hab, s4_post, hset_get_self hb]; rfl
  have hset_eq : wordsToList out =
      ((((wordsToList s).set a.val (u32ToUInt32 i3)).set d.val (u32ToUInt32 i7)).set c.val (u32ToUInt32 i10)
        |>.set b.val (u32ToUInt32 i14) |>.set a.val (u32ToUInt32 i18) |>.set d.val (u32ToUInt32 i22)
        |>.set c.val (u32ToUInt32 i25) |>.set b.val (u32ToUInt32 i29)) := by
    rw [hset out_post, hset s7_post, hset s6_post, hset s5_post, hset s4_post, hset s3_post, hset s2_post, hset s1_post]
  rw [hset_eq]
  apply List.ext_getElem
  · unfold wordsToList BlincsSpec.gAt; simp
  · intro idx h1 h2
    have hidx16 : idx < 16 := by simp [wordsToList_length] at h1; exact h1
    unfold BlincsSpec.gAt
    by_cases h_a : idx = a.val
    · subst h_a
      simp [List.getElem_set_ne, List.getElem_set_self, hab.symm, hac.symm, had.symm, hi18, hi14, hi10, hi7, hi3]
    · by_cases h_b : idx = b.val
      · subst h_b
        simp [List.getElem_set_ne, List.getElem_set_self, hbc.symm, hbd.symm, hi29, hi25, hi22, hi18, hi14, hi10, hi7, hi3]
      · by_cases h_c : idx = c.val
        · subst h_c
          simp [List.getElem_set_ne, List.getElem_set_self, hbc, hcd.symm, hi25, hi22, hi18, hi14, hi10, hi7, hi3]
        · by_cases h_d : idx = d.val
          · subst h_d
            simp [List.getElem_set_ne, List.getElem_set_self, hbd, hcd, hi22, hi18, hi14, hi10, hi7, hi3]
          · simp [List.getElem_set_ne, Ne.symm h_a, Ne.symm h_b, Ne.symm h_c, Ne.symm h_d]

@[step]
theorem rust_round_spec (s m : Array Std.U32 16#usize) :
    blincs_verify_kernels.pure.round s m ⦃ out =>
      wordsToList out = BlincsSpec.blake3Round (wordsToList s) (wordsToList m) ⦄ := by
  unfold blincs_verify_kernels.pure.round
  step*
  unfold BlincsSpec.blake3Round
  rw [out_post, s7_post, s6_post, s5_post, s4_post, s3_post, s2_post, s1_post]
  simp only [i_post, i1_post, i2_post, i3_post, i4_post, i5_post, i6_post, i7_post,
    i8_post, i9_post, i10_post, i11_post, i12_post, i13_post, i14_post, i15_post,
    wordsToList_get]

@[step]
theorem rust_permute_spec (m : Array Std.U32 16#usize) :
    blincs_verify_kernels.pure.permute m ⦃ out =>
      wordsToList out = BlincsSpec.permuteWords (wordsToList m) ⦄ := by
  unfold blincs_verify_kernels.pure.permute blincs_verify_kernels.pure.permute_loop
  have hm16 : m.val.length = 16 := m.property
  have hmax := usize_max_ge
  have hperm_lt : ∀ (k : Nat) (hk : k < 16),
      (blincs_verify_kernels.pure.MSG_PERM.val[k]'(by have h : blincs_verify_kernels.pure.MSG_PERM.val.length = 16 := blincs_verify_kernels.pure.MSG_PERM.property; omega)).val < 16 := by
    intro k hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [blincs_verify_kernels.pure.MSG_PERM]
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 16),
      ∀ k (hk : k < p.2.val),
        u32ToUInt32 (p.1.val[k]'(by have hp : p.1.val.length = 16 := p.1.property; omega)) =
          (wordsToList m).getD
            (blincs_verify_kernels.pure.MSG_PERM.val[k]'(by have h : blincs_verify_kernels.pure.MSG_PERM.val.length = 16 := blincs_verify_kernels.pure.MSG_PERM.property; omega)).val 0)
    (measure := fun p => 16 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold blincs_verify_kernels.pure.permute_loop.body
    by_cases hlt : i < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 16 := hlt
      have hi1_lt := hperm_lt i.val hiv
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        rw [a_post, array_set_get_self, i2_post]
        have heq : i1.val = (blincs_verify_kernels.pure.MSG_PERM.val[i.val]'(by rw [blincs_verify_kernels.pure.MSG_PERM.property]; exact hiv)).val := by
          rw [i1_post]
        simp only [heq]
        exact wordsToList_get m _ (by omega)
      · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]
        exact hinv k (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi16 : i.val = 16 := by have : ¬ (i.val < 16) := hlt; omega
      apply wordsToList_ext 16 rfl (by unfold BlincsSpec.permuteWords BlincsSpec.msgPerm; rfl)
      intro k hk16
      rw [hinv k (by omega)]
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (unfold BlincsSpec.permuteWords BlincsSpec.msgPerm blincs_verify_kernels.pure.MSG_PERM; rfl)
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_blake3_compress_cv_spec
    (cv : Array Std.U32 8#usize) (block : Array Std.U8 64#usize)
    (block_len : Std.U32) (counter : Std.U64) (flags : Std.U32) :
    blincs_verify_kernels.pure.blake3_compress_cv cv block block_len counter flags ⦃ out =>
      wordsToList out =
        BlincsSpec.blake3CompressCV (wordsToList cv) (bytesToList block)
          (u32ToUInt32 block_len) (u64ToUInt64 counter) (u32ToUInt32 flags) ⦄ := by
  unfold blincs_verify_kernels.pure.blake3_compress_cv
  have hblk64 : block.val.length = 64 := block.property
  have hmax := usize_max_ge
  have hloop :
      blincs_verify_kernels.pure.blake3_compress_cv_loop block (Array.repeat 16#usize 0#u32) 0#usize ⦃ m1 =>
        wordsToList m1 = BlincsSpec.bytesToWords (bytesToList block) 16 ⦄ := by
    unfold blincs_verify_kernels.pure.blake3_compress_cv_loop
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ 16),
        ∀ k (hk : k < p.2.val),
          u32ToUInt32 (p.1.val[k]'(by have hp : p.1.val.length = 16 := p.1.property; omega)) =
            BlincsSpec.loadLE32 (bytesToList block) (4 * k))
      (measure := fun p => 16 - p.2.val)
    · intro ⟨m, i⟩ ⟨hi, hinv⟩
      dsimp only at hi hinv
      unfold blincs_verify_kernels.pure.blake3_compress_cv_loop.body
      by_cases hlt : i < 16#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 16 := hlt; step*
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hki : k = i.val
        · subst hki
          rw [a_post, array_set_get_self, u32_from_le_bytes_bv_bridge i8 i1 i3 i5 i7 i8_post]
          unfold BlincsSpec.loadLE32 bytesToList
          have hm : (block.val.map u8ToUInt8).length = 64 := by rw [List.length_map, hblk64]
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
              List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          simp only [List.getElem_map, i1_post, i3_post, i5_post, i7_post, o_post, i2_post, i4_post, i6_post]
        · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi16 : i.val = 16 := by have : ¬ (i.val < 16) := hlt; omega
        apply wordsToList_ext 16 rfl (by unfold BlincsSpec.bytesToWords; simp)
        intro k hk16
        unfold BlincsSpec.bytesToWords; simp only [List.getElem_map, List.getElem_range]
        exact hinv k (by omega)
    · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  step with hloop as ⟨m1, hm1⟩
  step*
  have hlo : u32ToUInt32 i12 = (u64ToUInt64 counter).toUInt32 := by
    rw [i12_post]; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UScalar.cast .U32 counter).val = counter.val % 2 ^ 32
    rw [UScalar.cast_val_eq]; rfl
  have hhi : u32ToUInt32 i14 = (u64ToUInt64 counter >>> 32).toUInt32 := by
    rw [i14_post]; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UScalar.cast .U32 i13).val = ((counter.bv >>> 32).toNat) % 2 ^ 32
    rw [UScalar.cast_val_eq]
    have h13 : i13.val = (counter.bv >>> 32).toNat := congrArg BitVec.toNat i13_post1
    rw [h13]; rfl
  have hiv0 : u32ToUInt32 i8 = BlincsSpec.IV.getD 0 0 := by rw [i8_post]; unfold blincs_verify_kernels.BLAKE3_IV BlincsSpec.IV; decide
  have hiv1 : u32ToUInt32 i9 = BlincsSpec.IV.getD 1 0 := by rw [i9_post]; unfold blincs_verify_kernels.BLAKE3_IV BlincsSpec.IV; decide
  have hiv2 : u32ToUInt32 i10 = BlincsSpec.IV.getD 2 0 := by rw [i10_post]; unfold blincs_verify_kernels.BLAKE3_IV BlincsSpec.IV; decide
  have hiv3 : u32ToUInt32 i11 = BlincsSpec.IV.getD 3 0 := by rw [i11_post]; unfold blincs_verify_kernels.BLAKE3_IV BlincsSpec.IV; decide
  have hinit : wordsToList (Array.make 16#usize [
      i, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i14, block_len, flags]) =
      (List.range 8).map (fun k => (wordsToList cv).getD k 0) ++
      [BlincsSpec.IV.getD 0 0, BlincsSpec.IV.getD 1 0, BlincsSpec.IV.getD 2 0, BlincsSpec.IV.getD 3 0,
       (u64ToUInt64 counter).toUInt32, (u64ToUInt64 counter >>> 32).toUInt32,
       u32ToUInt32 block_len, u32ToUInt32 flags] := by
    rw [wordsToList_make]
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    rw [hr8]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      hiv0, hiv1, hiv2, hiv3, hlo, hhi,
      i_post, i1_post, i2_post, i3_post, i4_post, i5_post, i6_post, i7_post, wordsToList_get]
  have hxor : ∀ {r x y : Std.U32}, r.bv = x.bv ^^^ y.bv →
      u32ToUInt32 r = u32ToUInt32 x ^^^ u32ToUInt32 y := fun h => u32_of_bv_eq h
  rw [wordsToList_make]
  unfold BlincsSpec.blake3CompressCV
  simp only [List.map_cons, List.map_nil,
    hxor i17_post1, hxor i20_post1, hxor i23_post1, hxor i26_post1,
    hxor i29_post1, hxor i32_post1, hxor i35_post1, hxor i38_post1,
    i15_post, i16_post, i18_post, i19_post, i21_post, i22_post, i24_post, i25_post,
    i27_post, i28_post, i30_post, i31_post, i33_post, i34_post, i36_post, i37_post,
    wordsToList_get, s6_post, s5_post, s4_post, s3_post, s2_post, s1_post,
    s_post, m7_post, m6_post, m5_post, m4_post, m3_post, m2_post, hm1, hinit]
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr8]
  simp only [List.map_cons, List.map_nil]

@[step]
theorem rust_thash16_padded_spec (key : Array Std.U8 32#usize) (block : Array Std.U8 64#usize)
    (block_len : Std.U32) (counter : Std.U64) :
    blincs_verify_kernels.pure.thash16_padded key block block_len counter ⦃ out =>
      bytesToList out =
        (BlincsSpec.wordsToBytes
          (BlincsSpec.blake3CompressCV
            (BlincsSpec.bytesToWords (bytesToList key) 8)
            (bytesToList block) (u32ToUInt32 block_len) (u64ToUInt64 counter) 27)).take 16 ⦄ := by
  unfold blincs_verify_kernels.pure.thash16_padded
  step as ⟨kw, hkw⟩; step as ⟨cv, hcv⟩; step as ⟨res, hres⟩
  have htf : u32ToUInt32 blincs_verify_kernels.pure.TWEAK_FLAGS = 27 := by
    unfold blincs_verify_kernels.pure.TWEAK_FLAGS; decide
  rw [hres, hcv, hkw, htf]

@[step]
theorem rust_thash32_padded_spec (key : Array Std.U8 32#usize) (block : Array Std.U8 64#usize)
    (block_len : Std.U32) (counter : Std.U64) :
    blincs_verify_kernels.pure.thash32_padded key block block_len counter ⦃ out =>
      bytesToList out =
        BlincsSpec.wordsToBytes
          (BlincsSpec.blake3CompressCV
            (BlincsSpec.bytesToWords (bytesToList key) 8)
            (bytesToList block) (u32ToUInt32 block_len) (u64ToUInt64 counter) 27) ⦄ := by
  unfold blincs_verify_kernels.pure.thash32_padded
  step as ⟨kw, hkw⟩; step as ⟨cv, hcv⟩; step as ⟨res, hres⟩
  have htf : u32ToUInt32 blincs_verify_kernels.pure.TWEAK_FLAGS = 27 := by
    unfold blincs_verify_kernels.pure.TWEAK_FLAGS; decide
  rw [hres, hcv, hkw, htf]

@[step]
theorem rust_pure_pack_quad16_spec (a b c d : Array Std.U8 16#usize) :
    blincs_verify_kernels.pure.pack_quad16 a b c d ⦃ out =>
      bytesToList out =
        bytesToList a ++ bytesToList b ++ bytesToList c ++ bytesToList d ⦄ := by
  unfold blincs_verify_kernels.pure.pack_quad16 blincs_verify_kernels.pure.pack_quad16_loop
  have ha16 : a.val.length = 16 := a.property
  have hb16 : b.val.length = 16 := b.property
  have hc16 : c.val.length = 16 := c.property
  have hd16 : d.val.length = 16 := d.property
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 16),
      ∀ k (hk : k < p.2.val),
        (p.1.val[k]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = a.val[k]'(by omega) ∧
        (p.1.val[16 + k]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = b.val[k]'(by omega) ∧
        (p.1.val[32 + k]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = c.val[k]'(by omega) ∧
        (p.1.val[48 + k]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = d.val[k]'(by omega))
    (measure := fun p => 16 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold blincs_verify_kernels.pure.pack_quad16_loop.body
    by_cases hlt : i < 16#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 16 := hlt; step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [a1_post, out3_post, out2_post, out1_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_self, i1_post]
        · rw [a1_post, out3_post, out2_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
          have h16 : 16 + i.val = i3.val := by omega
          simp only [h16]; rw [array_set_get_self, i2_post]
        · rw [a1_post, out3_post, array_set_get_ne _ _ _ _ _ (by omega)]
          have h32 : 32 + i.val = i5.val := by omega
          simp only [h32]; rw [array_set_get_self, i4_post]
        · rw [a1_post]
          have h48 : 48 + i.val = i7.val := by omega
          simp only [h48]; rw [array_set_get_self, i6_post]
      · have ⟨h0, h1, h2, h3⟩ := hinv k (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [a1_post, out3_post, out2_post, out1_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]; exact h0
        · rw [a1_post, out3_post, out2_post, out1_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]; exact h1
        · rw [a1_post, out3_post, out2_post, out1_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]; exact h2
        · rw [a1_post, out3_post, out2_post, out1_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]; exact h3
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi16 : i.val = 16 := by have : ¬ (i.val < 16) := hlt; omega
      apply bytesToList_ext 64 rfl (by simp [bytesToList_len16])
      intro k hk64
      by_cases h16 : k < 16
      · have ⟨heq, _, _, _⟩ := hinv k (by omega)
        rw [List.getElem_append_left (by simp [bytesToList_len16]; omega),
            List.getElem_append_left (by simp [bytesToList_len16]; omega),
            List.getElem_append_left (by simp [bytesToList_len16]; omega)]
        unfold bytesToList; simp only [List.getElem_map, heq]
      · by_cases h32 : k < 32
        · have ⟨_, heq, _, _⟩ := hinv (k - 16) (by omega)
          have hadd : 16 + (k - 16) = k := by omega
          rw [List.getElem_append_left (by simp [bytesToList_len16]; omega),
              List.getElem_append_left (by simp [bytesToList_len16]; omega),
              List.getElem_append_right (by simp [bytesToList_len16]; omega)]
          simp only [bytesToList_len16]
          have hmap : (bytesToList b)[k - 16]'(by rw [bytesToList_len16]; omega) = u8ToUInt8 (b.val[k - 16]'(by omega)) := by
            unfold bytesToList; exact List.getElem_map _
          rw [hmap, ← heq]; simp only [hadd]
        · by_cases h48 : k < 48
          · have ⟨_, _, heq, _⟩ := hinv (k - 32) (by omega)
            have hadd : 32 + (k - 32) = k := by omega
            rw [List.getElem_append_left (by simp [bytesToList_len16]; omega),
                List.getElem_append_right (by simp [bytesToList_len16]; omega)]
            simp only [List.length_append, bytesToList_len16]
            have hmap : (bytesToList c)[k - 32]'(by rw [bytesToList_len16]; omega) = u8ToUInt8 (c.val[k - 32]'(by omega)) := by
              unfold bytesToList; exact List.getElem_map _
            rw [hmap, ← heq]; simp only [hadd]
          · have ⟨_, _, _, heq⟩ := hinv (k - 48) (by omega)
            have hadd : 48 + (k - 48) = k := by omega
            rw [List.getElem_append_right (by simp [bytesToList_len16]; omega)]
            simp only [List.length_append, bytesToList_len16]
            have hmap : (bytesToList d)[k - 48]'(by rw [bytesToList_len16]; omega) = u8ToUInt8 (d.val[k - 48]'(by omega)) := by
              unfold bytesToList; exact List.getElem_map _
            rw [hmap, ← heq]; simp only [hadd]
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

private def chunk16Loop (chunk : List UInt8) (ctr : UInt64) (baseFlags : UInt32) :
    Nat → List UInt32 → List UInt32
  | 0, cv => cv
  | rem + 1, cv =>
    let b := 16 - (rem + 1)
    let blk := (chunk.drop (64 * b)).take 64
    let f := baseFlags ||| (if b == 0 then BlincsSpec.flagChunkStart else 0)
                       ||| (if b == 15 then BlincsSpec.flagChunkEnd else 0)
    chunk16Loop chunk ctr baseFlags rem (BlincsSpec.blake3CompressCV cv blk 64 ctr f)

private theorem chunk16Loop_eq_blake3ChunkBlocks (chunk : List UInt8) (ctr : UInt64) (baseFlags : UInt32)
    (h1024 : chunk.length = 1024) (rem : Nat) (hrem : 1 ≤ rem) (hrem16 : rem ≤ 16) (cv : List UInt32) :
    chunk16Loop chunk ctr baseFlags rem cv =
      BlincsSpec.blake3ChunkBlocks cv (chunk.drop (64 * (16 - rem))) ctr baseFlags 0 (rem == 16) := by
  induction rem generalizing cv with
  | zero => omega
  | succ m ih =>
    unfold chunk16Loop BlincsSpec.blake3ChunkBlocks
    have hlen : (chunk.drop (64 * (16 - (m + 1)))).length = 64 * (m + 1) := by
      rw [List.length_drop, h1024]; omega
    by_cases hm : m = 0
    · subst hm
      have hpad : BlincsSpec.padBlock64 (chunk.drop (64 * 15)) = (chunk.drop (64 * 15)).take 64 := by
        unfold BlincsSpec.padBlock64
        have ht : ((chunk.drop (64 * 15)).take 64).length = 64 := by rw [List.length_take, List.length_drop, h1024]; decide
        simp [ht]
      simp only [hlen, ↓reduceIte, hpad, show ((16 - 1 : Nat) == 0) = false by decide,
        show ((16 - 1 : Nat) == 15) = true by decide, show ((1 : Nat) == 16) = false by decide,
        Bool.false_eq_true, UInt32.or_zero]
      rfl
    · have hgt : ¬ ((chunk.drop (64 * (16 - (m + 1)))).length ≤ 64) := by omega
      have hne15 : ((16 - (m + 1) : Nat) == 15) = false := by simp; omega
      have hfirst : ((16 - (m + 1) : Nat) == 0) = (m + 1 == 16) := by
        by_cases h15 : m = 15
        · simp [h15]
        · simp [h15]; omega
      have hdrop : (chunk.drop (64 * (16 - (m + 1)))).drop 64 = chunk.drop (64 * (16 - m)) := by
        rw [List.drop_drop]; congr 1; omega
      have hnot16 : (m == 16) = false := by simp; omega
      simp only [hgt, ↓reduceIte, hne15, hfirst, Bool.false_eq_true, UInt32.or_zero, hdrop]
      rw [ih (by omega) (by omega)]
      simp only [hnot16]

@[step]
theorem rust_hash_one_chunk_1024_spec (kw : Array Std.U32 8#usize) (chunk : Slice Std.U8)
    (ctr : Std.U64) (flags : Std.U32) (hchunk : chunk.val.length = 1024) :
    blincs_verify_kernels.pure.hash_one_chunk_1024 kw chunk ctr flags ⦃ out =>
      bytesToList out =
        BlincsSpec.blake3ChunkCV (wordsToList kw) (sliceToList chunk)
          (u64ToUInt64 ctr) (u32ToUInt32 flags) 0 ⦄ := by
  unfold blincs_verify_kernels.pure.hash_one_chunk_1024
  have hmax := usize_max_ge
  have hloop :
      blincs_verify_kernels.pure.hash_one_chunk_1024_loop0 chunk ctr flags kw 0#usize ⦃ cv =>
        wordsToList cv = chunk16Loop (sliceToList chunk) (u64ToUInt64 ctr) (u32ToUInt32 flags) 16 (wordsToList kw) ⦄ := by
    unfold blincs_verify_kernels.pure.hash_one_chunk_1024_loop0
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hb : p.2.val ≤ 16),
        chunk16Loop (sliceToList chunk) (u64ToUInt64 ctr) (u32ToUInt32 flags) (16 - p.2.val) (wordsToList p.1) =
        chunk16Loop (sliceToList chunk) (u64ToUInt64 ctr) (u32ToUInt32 flags) 16 (wordsToList kw))
      (measure := fun p => 16 - p.2.val)
    · intro ⟨cv, b⟩ ⟨hb, hinv⟩
      dsimp only at hb hinv
      unfold blincs_verify_kernels.pure.hash_one_chunk_1024_loop0.body
      by_cases hlt : b < 16#usize
      · simp only [hlt, ↓reduceIte]; have hbv : b.val < 16 := hlt
        step as ⟨base, hbase⟩
        have hcopy :
            blincs_verify_kernels.pure.hash_one_chunk_1024_loop0_loop0
              chunk (Array.repeat 64#usize 0#u8) base 0#usize ⦃ blk1 =>
                bytesToList blk1 = ((sliceToList chunk).drop (64 * b.val)).take 64 ⦄ := by
          unfold blincs_verify_kernels.pure.hash_one_chunk_1024_loop0_loop0
          apply loop.spec_decr_nat
            (inv := fun q => ∃ (hj : q.2.val ≤ 64),
              ∀ k (hk : k < q.2.val),
                (q.1.val[k]'(by have hp : q.1.val.length = 64 := q.1.property; omega)) = chunk.val[64 * b.val + k]'(by omega))
            (measure := fun q => 64 - q.2.val)
          · intro ⟨blk, j⟩ ⟨hj, hjinv⟩
            dsimp only at hj hjinv
            unfold blincs_verify_kernels.pure.hash_one_chunk_1024_loop0_loop0.body
            by_cases hltj : j < 64#usize
            · simp only [hltj, ↓reduceIte]; have hjv : j.val < 64 := hltj; step*
              refine ⟨⟨by omega, ?_⟩, by omega⟩
              intro k hk
              by_cases hkj : k = j.val
              · subst hkj; rw [a_post, array_set_get_self, i1_post]; congr 1; omega
              · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hjinv k (by omega)
            · simp only [hltj, ↓reduceIte]; apply wp_ok
              have hj64 : j.val = 64 := by have : ¬ (j.val < 64) := hltj; omega
              apply bytesToList_ext 64 rfl (by rw [List.length_take, List.length_drop, sliceToList_length, hchunk]; omega)
              intro k hk64
              rw [List.getElem_take, List.getElem_drop]
              have hmap : (sliceToList chunk)[64 * b.val + k]'(by rw [sliceToList_length, hchunk]; omega) =
                  u8ToUInt8 (chunk.val[64 * b.val + k]'(by omega)) := by
                unfold sliceToList; exact List.getElem_map _
              rw [hmap, hjinv k (by omega)]
          · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
        step with hcopy as ⟨blk1, hblk1⟩
        have hif0 : (if b = 0#usize then ok blincs_verify_kernels.CHUNK_START else ok 0#u32) ⦃ i =>
            u32ToUInt32 i = (if b.val == 0 then BlincsSpec.flagChunkStart else 0) ⦄ := by
          by_cases hb0 : b = 0#usize
          · rw [ite_eq_left_iff.mpr (fun h => absurd hb0 h)]; apply wp_ok; have h0 : b.val = 0 := by rw [hb0]; rfl
            simp only [h0, beq_self_eq_true, ↓reduceIte]; unfold blincs_verify_kernels.CHUNK_START BlincsSpec.flagChunkStart; rfl
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hb0)]; apply wp_ok; have hne : b.val ≠ 0 := fun h => hb0 (UScalar.eq_of_val_eq h)
            simp only [beq_iff_eq, hne, ↓reduceIte]; rfl
        step with hif0 as ⟨i, hi_eq⟩
        step as ⟨i1, _, hi1_bv⟩
        have hif15 : (if b = 15#usize then ok blincs_verify_kernels.CHUNK_END else ok 0#u32) ⦃ i2 =>
            u32ToUInt32 i2 = (if b.val == 15 then BlincsSpec.flagChunkEnd else 0) ⦄ := by
          by_cases hb15 : b = 15#usize
          · rw [ite_eq_left_iff.mpr (fun h => absurd hb15 h)]; apply wp_ok; have h15 : b.val = 15 := by rw [hb15]; rfl
            simp only [h15, beq_self_eq_true, ↓reduceIte]; unfold blincs_verify_kernels.CHUNK_END BlincsSpec.flagChunkEnd; rfl
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hb15)]; apply wp_ok; have hne : b.val ≠ 15 := fun h => hb15 (UScalar.eq_of_val_eq h)
            simp only [beq_iff_eq, hne, ↓reduceIte]; rfl
        step with hif15 as ⟨i2, hi2_eq⟩
        step as ⟨bf, _, hbf_bv⟩
        step as ⟨cv1, hcv1⟩
        step as ⟨b1, hb1⟩
        have hbf : u32ToUInt32 bf =
            u32ToUInt32 flags ||| (if b.val == 0 then BlincsSpec.flagChunkStart else 0)
                              ||| (if b.val == 15 then BlincsSpec.flagChunkEnd else 0) := by
          apply UInt32.eq_of_toBitVec_eq
          have h1 : bf.bv = (flags.bv ||| i.bv) ||| i2.bv := by
            have := hbf_bv; rw [hi1_bv] at this; exact this
          have h2 : i.bv = (if b.val == 0 then BlincsSpec.flagChunkStart else 0).toBitVec := congrArg UInt32.toBitVec hi_eq
          have h3 : i2.bv = (if b.val == 15 then BlincsSpec.flagChunkEnd else 0).toBitVec := congrArg UInt32.toBitVec hi2_eq
          exact h1.trans (by rw [h2, h3]; rfl)
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [← hinv, hb1]
        have hsub : 16 - b.val = (16 - (b.val + 1)) + 1 := by omega
        have hb_eq : 16 - (16 - (b.val + 1) + 1) = b.val := by omega
        have h64 : u32ToUInt32 64#u32 = 64 := rfl
        conv_rhs => rw [hsub]; unfold chunk16Loop
        simp only [hb_eq, hcv1, hblk1, hbf, h64]
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hb16 : b.val = 16 := by have : ¬ (b.val < 16) := hlt; omega
        rw [← hinv, hb16]; rfl
    · exact ⟨Nat.zero_le _, rfl⟩
  step with hloop as ⟨cv, hcv⟩
  step*
  rw [out_post, hcv]
  have h1024 : (sliceToList chunk).length = 1024 := by rw [sliceToList_length, hchunk]
  have hstep := chunk16Loop_eq_blake3ChunkBlocks (sliceToList chunk) (u64ToUInt64 ctr) (u32ToUInt32 flags) h1024 16 (by decide) (by decide) (wordsToList kw)
  simpa [BlincsSpec.blake3ChunkCV] using congrArg BlincsSpec.wordsToBytes hstep

-- ========================================================================== --
-- 3. Single-Shot PureBackend Methods + `vk_commit_24` + `ct_eq_24`           --
-- ========================================================================== --

private theorem padBlock64_of_len_le {bs : List UInt8} (h : bs.length ≤ 64) :
    BlincsSpec.padBlock64 bs = bs ++ List.replicate (64 - bs.length) 0 := by
  unfold BlincsSpec.padBlock64
  rw [List.take_of_length_le h]

private theorem pure_thash16_in16_spec (k : Array Std.U8 32#usize) (inp : Array Std.U8 16#usize) (ctr : Std.U64) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 16 (u64ToUInt64 ctr) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16
  have hinp16 : inp.val.length = 16 := inp.property
  have hmax := usize_max_ge
  have hcopy :
      blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_loop
        inp (Array.repeat 64#usize 0#u8) 0#usize ⦃ blk =>
          bytesToList blk = BlincsSpec.padBlock64 (bytesToList inp) ⦄ := by
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_loop
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ 16),
        (∀ j (hj : j < p.2.val), (p.1.val[j]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = inp.val[j]'(by omega)) ∧
        (∀ j (hj1 : p.2.val ≤ j) (hj2 : j < 64), (p.1.val[j]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = 0#u8))
      (measure := fun p => 16 - p.2.val)
    · intro ⟨blk, i⟩ ⟨hi, hcopy, hzero⟩
      dsimp only at hi hcopy hzero
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_loop.body
      by_cases hlt : i < 16#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 16 := hlt; step*
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro j hj
          by_cases hji : j = i.val
          · subst hji; rw [a_post, array_set_get_self, i1_post]
          · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hcopy j (by omega)
        · intro j hj1 hj2
          rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hzero j (by omega) hj2
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi16 : i.val = 16 := by have : ¬ (i.val < 16) := hlt; omega
        rw [padBlock64_of_len_le (by rw [bytesToList_len16]; decide)]
        apply bytesToList_ext 64 rfl (by simp [bytesToList_len16])
        intro j hj64
        by_cases hj16 : j < 16
        · rw [List.getElem_append_left (by rw [bytesToList_len16]; exact hj16)]
          unfold bytesToList; simp only [List.getElem_map, hcopy j (by omega)]
        · rw [List.getElem_append_right (by rw [bytesToList_len16]; omega), hzero j (by omega) hj64, List.getElem_replicate]; rfl
    · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j),
             fun j _ hj2 => by
               have hrep : (Array.repeat 64#usize 0#u8).val = List.replicate 64 0#u8 := Array.repeat_val _ _
               simp only [hrep, List.getElem_replicate]⟩
  step with hcopy as ⟨blk, hblk⟩
  step*
  rw [out_post, hblk]; rfl

private theorem pure_thash16_in32_spec (k : Array Std.U8 32#usize) (inp : Array Std.U8 32#usize) (ctr : Std.U64) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 32 (u64ToUInt64 ctr) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32
  have hinp32 : inp.val.length = 32 := inp.property
  have hmax := usize_max_ge
  have hcopy :
      blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32_loop
        inp (Array.repeat 64#usize 0#u8) 0#usize ⦃ blk =>
          bytesToList blk = BlincsSpec.padBlock64 (bytesToList inp) ⦄ := by
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32_loop
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ 32),
        (∀ j (hj : j < p.2.val), (p.1.val[j]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = inp.val[j]'(by omega)) ∧
        (∀ j (hj1 : p.2.val ≤ j) (hj2 : j < 64), (p.1.val[j]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = 0#u8))
      (measure := fun p => 32 - p.2.val)
    · intro ⟨blk, i⟩ ⟨hi, hcopy, hzero⟩
      dsimp only at hi hcopy hzero
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32_loop.body
      by_cases hlt : i < 32#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := hlt; step*
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro j hj
          by_cases hji : j = i.val
          · subst hji; rw [a_post, array_set_get_self, i1_post]
          · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hcopy j (by omega)
        · intro j hj1 hj2
          rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hzero j (by omega) hj2
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi32 : i.val = 32 := by have : ¬ (i.val < 32) := hlt; omega
        rw [padBlock64_of_len_le (by rw [bytesToList_len32]; decide)]
        apply bytesToList_ext 64 rfl (by simp [bytesToList_len32])
        intro j hj64
        by_cases hj32 : j < 32
        · rw [List.getElem_append_left (by rw [bytesToList_len32]; exact hj32)]
          unfold bytesToList; simp only [List.getElem_map, hcopy j (by omega)]
        · rw [List.getElem_append_right (by rw [bytesToList_len32]; omega), hzero j (by omega) hj64, List.getElem_replicate]; rfl
    · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j),
             fun j _ hj2 => by
               have hrep : (Array.repeat 64#usize 0#u8).val = List.replicate 64 0#u8 := Array.repeat_val _ _
               simp only [hrep, List.getElem_replicate]⟩
  step with hcopy as ⟨blk, hblk⟩
  step*
  rw [out_post, hblk]; rfl

private theorem pure_thash16_in48_spec (k : Array Std.U8 32#usize) (inp : Array Std.U8 48#usize) (ctr : Std.U64) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in48 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 48 (u64ToUInt64 ctr) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in48
  have hinp48 : inp.val.length = 48 := inp.property
  have hmax := usize_max_ge
  have hcopy :
      blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in48_loop
        inp (Array.repeat 64#usize 0#u8) 0#usize ⦃ blk =>
          bytesToList blk = BlincsSpec.padBlock64 (bytesToList inp) ⦄ := by
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in48_loop
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ 48),
        (∀ j (hj : j < p.2.val), (p.1.val[j]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = inp.val[j]'(by omega)) ∧
        (∀ j (hj1 : p.2.val ≤ j) (hj2 : j < 64), (p.1.val[j]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = 0#u8))
      (measure := fun p => 48 - p.2.val)
    · intro ⟨blk, i⟩ ⟨hi, hcopy, hzero⟩
      dsimp only at hi hcopy hzero
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in48_loop.body
      by_cases hlt : i < 48#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 48 := hlt; step*
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro j hj
          by_cases hji : j = i.val
          · subst hji; rw [a_post, array_set_get_self, i1_post]
          · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hcopy j (by omega)
        · intro j hj1 hj2
          rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hzero j (by omega) hj2
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi48 : i.val = 48 := by have : ¬ (i.val < 48) := hlt; omega
        rw [padBlock64_of_len_le (by rw [bytesToList_len48]; decide)]
        apply bytesToList_ext 64 rfl (by simp [bytesToList_len48])
        intro j hj64
        by_cases hj48 : j < 48
        · rw [List.getElem_append_left (by rw [bytesToList_len48]; exact hj48)]
          unfold bytesToList; simp only [List.getElem_map, hcopy j (by omega)]
        · rw [List.getElem_append_right (by rw [bytesToList_len48]; omega), hzero j (by omega) hj64, List.getElem_replicate]; rfl
    · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j),
             fun j _ hj2 => by
               have hrep : (Array.repeat 64#usize 0#u8).val = List.replicate 64 0#u8 := Array.repeat_val _ _
               simp only [hrep, List.getElem_replicate]⟩
  step with hcopy as ⟨blk, hblk⟩
  step*
  rw [out_post, hblk]; rfl

private theorem pure_thash16_in64_spec (k : Array Std.U8 32#usize) (inp : Array Std.U8 64#usize) (ctr : Std.U64) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in64 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 64 (u64ToUInt64 ctr) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in64
  step*
  rw [out_post]
  have hpad : BlincsSpec.padBlock64 (bytesToList inp) = bytesToList inp := by
    rw [padBlock64_of_len_le (by rw [bytesToList_length]; decide), bytesToList_length]; simp
  unfold BlincsSpec.thash16 BlincsSpec.thash32; rw [hpad]; rfl

private theorem pure_thash32_in60_spec (k : Array Std.U8 32#usize) (inp : Array Std.U8 60#usize) (ctr : Std.U64) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash32_in60 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList k) (bytesToList inp) 60 (u64ToUInt64 ctr) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash32_in60
  have hinp60 : inp.val.length = 60 := inp.property
  have hmax := usize_max_ge
  have hcopy :
      blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash32_in60_loop
        inp (Array.repeat 64#usize 0#u8) 0#usize ⦃ blk =>
          bytesToList blk = BlincsSpec.padBlock64 (bytesToList inp) ⦄ := by
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash32_in60_loop
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ 60),
        (∀ j (hj : j < p.2.val), (p.1.val[j]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = inp.val[j]'(by omega)) ∧
        (∀ j (hj1 : p.2.val ≤ j) (hj2 : j < 64), (p.1.val[j]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = 0#u8))
      (measure := fun p => 60 - p.2.val)
    · intro ⟨blk, i⟩ ⟨hi, hcopy, hzero⟩
      dsimp only at hi hcopy hzero
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash32_in60_loop.body
      by_cases hlt : i < 60#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 60 := hlt; step*
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro j hj
          by_cases hji : j = i.val
          · subst hji; rw [a_post, array_set_get_self, i1_post]
          · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hcopy j (by omega)
        · intro j hj1 hj2
          rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hzero j (by omega) hj2
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi60 : i.val = 60 := by have : ¬ (i.val < 60) := hlt; omega
        rw [padBlock64_of_len_le (by rw [bytesToList_len60]; decide)]
        apply bytesToList_ext 64 rfl (by simp [bytesToList_len60])
        intro j hj64
        by_cases hj60 : j < 60
        · rw [List.getElem_append_left (by rw [bytesToList_len60]; exact hj60)]
          unfold bytesToList; simp only [List.getElem_map, hcopy j (by omega)]
        · rw [List.getElem_append_right (by rw [bytesToList_len60]; omega), hzero j (by omega) hj64, List.getElem_replicate]; rfl
    · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j),
             fun j _ hj2 => by
               have hrep : (Array.repeat 64#usize 0#u8).val = List.replicate 64 0#u8 := Array.repeat_val _ _
               simp only [hrep, List.getElem_replicate]⟩
  step with hcopy as ⟨blk, hblk⟩
  step*
  rw [out_post, hblk]; rfl

private theorem pure_thash32_in64_spec (k : Array Std.U8 32#usize) (inp : Array Std.U8 64#usize) (ctr : Std.U64) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash32_in64 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList k) (bytesToList inp) 64 (u64ToUInt64 ctr) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash32_in64
  step*
  rw [out_post]
  have hpad : BlincsSpec.padBlock64 (bytesToList inp) = bytesToList inp := by
    rw [padBlock64_of_len_le (by rw [bytesToList_length]; decide), bytesToList_length]; simp
  unfold BlincsSpec.thash32; rw [hpad]; rfl

private theorem pure_vk_commit_24_spec (p : Array Std.U8 32#usize) (root : Array Std.U8 16#usize)
    (shape4 : Array Std.U8 4#usize) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24 p root shape4 ⦃ out =>
      bytesToList out = BlincsSpec.vkCommit24 (bytesToList p) (bytesToList root) (bytesToList shape4) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24
  have hp32 : p.val.length = 32 := p.property
  have hr16 : root.val.length = 16 := root.property
  have hs4 : shape4.val.length = 4 := shape4.property
  have hmax := usize_max_ge
  have hdom12 : blincs_verify_kernels.pure.VK_DOMAIN.val.length = 12 := blincs_verify_kernels.pure.VK_DOMAIN.property
  have hloop0 :
      blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop0
        (Array.repeat 64#usize 0#u8) 0#usize ⦃ blk1 =>
          ∀ k (hk : k < 12), (blk1.val[k]'(by have hp : blk1.val.length = 64 := blk1.property; omega)) =
            blincs_verify_kernels.pure.VK_DOMAIN.val[k]'(by omega) ⦄ := by
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop0
    apply loop.spec_decr_nat
      (inv := fun q => ∃ (hi : q.2.val ≤ 12),
        ∀ k (hk : k < q.2.val), (q.1.val[k]'(by have hp : q.1.val.length = 64 := q.1.property; omega)) =
          blincs_verify_kernels.pure.VK_DOMAIN.val[k]'(by omega))
      (measure := fun q => 12 - q.2.val)
    · intro ⟨blk, i⟩ ⟨hi, hinv⟩
      dsimp only at hi hinv
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop0.body
      by_cases hlt : i < 12#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 12 := hlt; step*
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hki : k = i.val
        · subst hki; rw [a_post, array_set_get_self, i1_post]
        · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi12 : i.val = 12 := by have : ¬ (i.val < 12) := hlt; omega
        intro k hk; exact hinv k (by omega)
    · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  step with hloop0 as ⟨blk1, hblk1⟩
  have hloop1 :
      blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop1
        p blk1 0#usize ⦃ blk2 =>
          (∀ k (hk : k < 12), (blk2.val[k]'(by have hp : blk2.val.length = 64 := blk2.property; omega)) =
            blincs_verify_kernels.pure.VK_DOMAIN.val[k]'(by omega)) ∧
          (∀ k (hk : k < 32), (blk2.val[12 + k]'(by have hp : blk2.val.length = 64 := blk2.property; omega)) =
            p.val[k]'(by omega)) ⦄ := by
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop1
    apply loop.spec_decr_nat
      (inv := fun q => ∃ (hj : q.2.val ≤ 32),
        (∀ k (hk : k < 12), (q.1.val[k]'(by have hp : q.1.val.length = 64 := q.1.property; omega)) =
          blincs_verify_kernels.pure.VK_DOMAIN.val[k]'(by omega)) ∧
        (∀ k (hk : k < q.2.val), (q.1.val[12 + k]'(by have hp : q.1.val.length = 64 := q.1.property; omega)) =
          p.val[k]'(by omega)))
      (measure := fun q => 32 - q.2.val)
    · intro ⟨blk, j⟩ ⟨hj, hdom, hp_inv⟩
      dsimp only at hj hdom hp_inv
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop1.body
      by_cases hlt : j < 32#usize
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < 32 := hlt; step*
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro k hk; rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hdom k hk
        · intro k hk
          by_cases hkj : k = j.val
          · subst hkj; have hidx : 12 + j.val = i1.val := by omega
            simp only [hidx]; rw [a_post, array_set_get_self, i_post]
          · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hp_inv k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hj32 : j.val = 32 := by have : ¬ (j.val < 32) := hlt; omega
        exact ⟨hdom, fun k hk => hp_inv k (by omega)⟩
    · exact ⟨Nat.zero_le _, hblk1, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  step with hloop1 as ⟨blk2, hblk2_dom, hblk2_p⟩
  have hloop2 :
      blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop2
        root blk2 0#usize ⦃ blk3 =>
          (∀ k (hk : k < 12), (blk3.val[k]'(by have hp : blk3.val.length = 64 := blk3.property; omega)) =
            blincs_verify_kernels.pure.VK_DOMAIN.val[k]'(by omega)) ∧
          (∀ k (hk : k < 32), (blk3.val[12 + k]'(by have hp : blk3.val.length = 64 := blk3.property; omega)) =
            p.val[k]'(by omega)) ∧
          (∀ k (hk : k < 16), (blk3.val[44 + k]'(by have hp : blk3.val.length = 64 := blk3.property; omega)) =
            root.val[k]'(by omega)) ⦄ := by
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop2
    apply loop.spec_decr_nat
      (inv := fun q => ∃ (hk0 : q.2.val ≤ 16),
        (∀ k (hk : k < 12), (q.1.val[k]'(by have hp : q.1.val.length = 64 := q.1.property; omega)) =
          blincs_verify_kernels.pure.VK_DOMAIN.val[k]'(by omega)) ∧
        (∀ k (hk : k < 32), (q.1.val[12 + k]'(by have hp : q.1.val.length = 64 := q.1.property; omega)) =
          p.val[k]'(by omega)) ∧
        (∀ k (hk : k < q.2.val), (q.1.val[44 + k]'(by have hp : q.1.val.length = 64 := q.1.property; omega)) =
          root.val[k]'(by omega)))
      (measure := fun q => 16 - q.2.val)
    · intro ⟨blk, k0⟩ ⟨hk0, hdom, hp_inv, hr_inv⟩
      dsimp only at hk0 hdom hp_inv hr_inv
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop2.body
      by_cases hlt : k0 < 16#usize
      · simp only [hlt, ↓reduceIte]; have hkv : k0.val < 16 := hlt; step*
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · intro k hk; rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hdom k hk
        · intro k hk; rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hp_inv k hk
        · intro k hk
          by_cases hkk : k = k0.val
          · subst hkk; have hidx : 44 + k0.val = i1.val := by omega
            simp only [hidx]; rw [a_post, array_set_get_self, i_post]
          · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hr_inv k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hk16 : k0.val = 16 := by have : ¬ (k0.val < 16) := hlt; omega
        exact ⟨hdom, hp_inv, fun k hk => hr_inv k (by omega)⟩
    · exact ⟨Nat.zero_le _, hblk2_dom, hblk2_p, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  step with hloop2 as ⟨blk3, hblk3_dom, hblk3_p, hblk3_r⟩
  step*
  have hloop3 :
      blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop3
        full (Array.repeat 24#usize 0#u8) 0#usize ⦃ out =>
          bytesToList out = (bytesToList full).take 24 ⦄ := by
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop3
    apply loop.spec_decr_nat
      (inv := fun q => ∃ (hm : q.2.val ≤ 24),
        ∀ k (hk : k < q.2.val),
          (q.1.val[k]'(by have hp : q.1.val.length = 24 := q.1.property; omega)) = full.val[k]'(by have hf : full.val.length = 32 := full.property; omega))
      (measure := fun q => 24 - q.2.val)
    · intro ⟨out, m⟩ ⟨hm, hinv⟩
      dsimp only at hm hinv
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24_loop3.body
      by_cases hlt : m < 24#usize
      · simp only [hlt, ↓reduceIte]; have hmv : m.val < 24 := hlt; step as ⟨x, hx⟩; step*
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hkm : k = m.val
        · subst hkm; rw [a_post, array_set_get_self, hx]
        · rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hm24 : m.val = 24 := by have : ¬ (m.val < 24) := hlt; omega
        apply bytesToList_ext 24 rfl (by rw [List.length_take, bytesToList_length]; decide)
        intro k hk24
        rw [List.getElem_take]
        unfold bytesToList; simp only [List.getElem_map, hinv k (by omega)]
    · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  step with hloop3 as ⟨out, hout⟩
  have hdom_eq : bytesToList blincs_verify_kernels.pure.VK_DOMAIN = BlincsSpec.vkDomainBytes := by
    unfold bytesToList blincs_verify_kernels.pure.VK_DOMAIN BlincsSpec.vkDomainBytes; rfl
  have hiv_eq : wordsToList blincs_verify_kernels.BLAKE3_IV = BlincsSpec.IV := by
    unfold wordsToList blincs_verify_kernels.BLAKE3_IV BlincsSpec.IV; rfl
  have hblk7_eq : bytesToList blk7 =
      BlincsSpec.vkDomainBytes ++ (bytesToList p).take 32 ++ (bytesToList root).take 16 ++ (bytesToList shape4).take 4 := by
    rw [List.take_of_length_le (by rw [bytesToList_length]; decide),
        List.take_of_length_le (by rw [bytesToList_length]; decide),
        List.take_of_length_le (by rw [bytesToList_length]; decide), ← hdom_eq]
    apply bytesToList_ext 64 rfl (by simp [bytesToList_len12, bytesToList_len32, bytesToList_len16, bytesToList_len4])
    intro k hk64
    have h60v : (60#usize).val = 60 := rfl
    have h61v : (61#usize).val = 61 := rfl
    have h62v : (62#usize).val = 62 := rfl
    have h63v : (63#usize).val = 63 := rfl
    by_cases h12 : k < 12
    · rw [List.getElem_append_left (by simp [bytesToList_len12, bytesToList_len32, bytesToList_len16]; omega),
          List.getElem_append_left (by simp [bytesToList_len12, bytesToList_len32]; omega),
          List.getElem_append_left (by simp [bytesToList_len12]; omega)]
      have hmap : (bytesToList blincs_verify_kernels.pure.VK_DOMAIN)[k]'(by rw [bytesToList_len12]; omega) =
          u8ToUInt8 (blincs_verify_kernels.pure.VK_DOMAIN.val[k]'(by omega)) := by
        unfold bytesToList; exact List.getElem_map _
      rw [hmap, blk7_post, blk6_post, blk5_post, blk4_post,
          array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
          array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega), hblk3_dom k h12]
    · by_cases h44 : k < 44
      · rw [List.getElem_append_left (by simp [bytesToList_len12, bytesToList_len32, bytesToList_len16]; omega),
            List.getElem_append_left (by simp [bytesToList_len12, bytesToList_len32]; omega),
            List.getElem_append_right (by simp [bytesToList_len12]; omega)]
        simp only [bytesToList_len12]
        have hadd : 12 + (k - 12) = k := by omega
        have hmap : (bytesToList p)[k - 12]'(by rw [bytesToList_len32]; omega) =
            u8ToUInt8 (p.val[k - 12]'(by omega)) := by
          unfold bytesToList; exact List.getElem_map _
        rw [hmap, blk7_post, blk6_post, blk5_post, blk4_post,
            array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
            array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
            ← hblk3_p (k - 12) (by omega)]; simp only [hadd]
      · by_cases h60 : k < 60
        · rw [List.getElem_append_left (by simp [bytesToList_len12, bytesToList_len32, bytesToList_len16]; omega),
              List.getElem_append_right (by simp [bytesToList_len12, bytesToList_len32]; omega)]
          simp only [List.length_append, bytesToList_len12, bytesToList_len32]
          have hadd : 44 + (k - 44) = k := by omega
          have hmap : (bytesToList root)[k - 44]'(by rw [bytesToList_len16]; omega) =
              u8ToUInt8 (root.val[k - 44]'(by omega)) := by
            unfold bytesToList; exact List.getElem_map _
          rw [hmap, blk7_post, blk6_post, blk5_post, blk4_post,
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              ← hblk3_r (k - 44) (by omega)]; simp only [hadd]
        · rw [List.getElem_append_right (by simp [bytesToList_len12, bytesToList_len32, bytesToList_len16]; omega)]
          simp only [List.length_append, bytesToList_len12, bytesToList_len32, bytesToList_len16]
          have hk_cases : k = 60 ∨ k = 61 ∨ k = 62 ∨ k = 63 := by omega
          have hmap : (bytesToList shape4)[k - 60]'(by rw [bytesToList_len4]; omega) =
              u8ToUInt8 (shape4.val[k - 60]'(by omega)) := by
            unfold bytesToList; exact List.getElem_map _
          rw [hmap]
          rcases hk_cases with rfl | rfl | rfl | rfl
          · rw [blk7_post, blk6_post, blk5_post, blk4_post,
                array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
                array_set_get_ne _ _ _ _ _ (by omega)]
            change u8ToUInt8 ((blk3.set 60#usize i).val[(60#usize).val]'_) = _
            rw [array_set_get_self, i_post]
          · rw [blk7_post, blk6_post, blk5_post,
                array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
            change u8ToUInt8 ((blk4.set 61#usize i1).val[(61#usize).val]'_) = _
            rw [array_set_get_self, i1_post]
          · rw [blk7_post, blk6_post, array_set_get_ne _ _ _ _ _ (by omega)]
            change u8ToUInt8 ((blk5.set 62#usize i2).val[(62#usize).val]'_) = _
            rw [array_set_get_self, i2_post]
          · rw [blk7_post]
            change u8ToUInt8 ((blk6.set 63#usize i3).val[(63#usize).val]'_) = _
            rw [array_set_get_self, i3_post]
  rw [hout, full_post, cv_post, hiv_eq, hblk7_eq]; rfl

private theorem pure_ct_eq_24_spec (a b : Array Std.U8 24#usize) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.ct_eq_24 a b ⦃ eq =>
      eq = (bytesToList a == bytesToList b) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.ct_eq_24
  have ha24 : a.val.length = 24 := a.property
  have hb24 : b.val.length = 24 := b.property
  have hmax := usize_max_ge
  have hloop :
      blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.ct_eq_24_loop
        a b 0#u8 0#usize ⦃ diff =>
          diff = 0#u8 ↔ ∀ k (hk : k < 24), a.val[k]'(by omega) = b.val[k]'(by omega) ⦄ := by
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.ct_eq_24_loop
    apply loop.spec_decr_nat
      (inv := fun q => ∃ (hi : q.2.val ≤ 24),
        q.1 = 0#u8 ↔ ∀ k (hk : k < q.2.val), a.val[k]'(by omega) = b.val[k]'(by omega))
      (measure := fun q => 24 - q.2.val)
    · intro ⟨diff, i⟩ ⟨hi, hinv⟩
      dsimp only at hi hinv
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.ct_eq_24_loop.body
      by_cases hlt : i < 24#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 24 := hlt; step*
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        have hor_zero : diff1 = 0#u8 ↔ diff = 0#u8 ∧ i3 = 0#u8 := by
          constructor
          · intro h0
            have hbv : (diff.bv ||| i3.bv) = 0#8 := by rw [← diff1_post1, h0]; rfl
            constructor
            · apply UScalar.eq_of_val_eq
              have : diff.bv = 0#8 := by
                apply BitVec.eq_of_getLsbD_eq; intro idx hidx
                have h := congrArg (fun x => x.getLsbD idx) hbv
                simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at h
                cases hd : diff.bv.getLsbD idx <;> simp [hd] at h ⊢
              exact congrArg BitVec.toNat this
            · apply UScalar.eq_of_val_eq
              have : i3.bv = 0#8 := by
                apply BitVec.eq_of_getLsbD_eq; intro idx hidx
                have h := congrArg (fun x => x.getLsbD idx) hbv
                simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at h
                cases hd : i3.bv.getLsbD idx <;> simp [hd] at h ⊢
              exact congrArg BitVec.toNat this
          · rintro ⟨hd, hi3⟩
            apply UScalar.eq_of_val_eq
            have hbv : diff1.bv = diff.bv ||| i3.bv := diff1_post1
            have hnat : diff1.bv.toNat = (diff.bv ||| i3.bv).toNat := congrArg BitVec.toNat hbv
            change diff1.bv.toNat = 0
            rw [hnat, hd, hi3]; rfl
        have hxor_zero : i3 = 0#u8 ↔ i1 = i2 := by
          constructor
          · intro h0
            apply UScalar.eq_of_val_eq
            have hbv : i1.bv = i2.bv := by
              apply BitVec.eq_of_getLsbD_eq; intro idx hidx
              have h := congrArg (fun x => x.getLsbD idx) (show i1.bv ^^^ i2.bv = 0#8 by rw [← i3_post1, h0]; rfl)
              simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h
              cases h1 : i1.bv.getLsbD idx <;> cases h2 : i2.bv.getLsbD idx <;> simp [h1, h2] at h ⊢
            exact congrArg BitVec.toNat hbv
          · intro heq
            apply UScalar.eq_of_val_eq
            have hbv : i3.bv = i1.bv ^^^ i2.bv := i3_post1
            have hnat : i3.bv.toNat = (i1.bv ^^^ i2.bv).toNat := congrArg BitVec.toNat hbv
            change i3.bv.toNat = 0
            rw [hnat, heq, BitVec.xor_self]; rfl
        rw [hor_zero, hinv, hxor_zero, i1_post, i2_post]
        constructor
        · rintro ⟨hprev, hcur⟩ k hk
          by_cases hki : k = i.val
          · subst hki; exact hcur
          · exact hprev k (by omega)
        · intro hall; exact ⟨fun k hk => hall k (by omega), hall i.val (by omega)⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi24 : i.val = 24 := by have : ¬ (i.val < 24) := hlt; omega
        simpa [hi24] using hinv
    · exact ⟨Nat.zero_le _, by simp⟩
  step with hloop as ⟨diff, hdiff⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq, hdiff]
  constructor
  · intro hall
    apply bytesToList_ext 24 rfl (by rw [bytesToList_length]; rfl)
    intro k hk24
    unfold bytesToList; simp only [List.getElem_map, hall k hk24]
  · intro heq k hk
    have hget : (bytesToList a)[k]'(by unfold bytesToList; simp [ha24]; omega) =
                (bytesToList b)[k]'(by unfold bytesToList; simp [hb24]; omega) := by simp [heq]
    unfold bytesToList at hget; simp only [List.getElem_map] at hget
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat (congrArg UInt8.toBitVec hget))

-- ========================================================================== --
-- 4. Batch PureBackend Methods                                               --
-- ========================================================================== --

private theorem pure_thash16_in16_x11_spec (k : Array Std.U8 32#usize)
    (inps : Array (Array Std.U8 16#usize) 11#usize) (ctrs : Array Std.U64 11#usize) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x11 k inps ctrs ⦃ out =>
      ∀ i (hi : i < 11),
        bytesToList (out.val[i]'(by have h : out.val.length = 11 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[i]'(by have h : inps.val.length = 11 := inps.property; omega)))
            16 (u64ToUInt64 (ctrs.val[i]'(by have h : ctrs.val.length = 11 := ctrs.property; omega))) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x11
         blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x11_loop
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 11),
      ∀ j (hj : j < p.2.val),
        bytesToList (p.1.val[j]'(by have hp : p.1.val.length = 11 := p.1.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[j]'(by have hp : inps.val.length = 11 := inps.property; omega)))
            16 (u64ToUInt64 (ctrs.val[j]'(by have hp : ctrs.val.length = 11 := ctrs.property; omega))))
    (measure := fun p => 11 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x11_loop.body
    by_cases hlt : i < 11#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 11 := hlt
      step as ⟨a, ha⟩; step as ⟨i1, hi1⟩
      step with pure_thash16_in16_spec as ⟨a1, ha1⟩
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      by_cases hji : j = i.val
      · subst hji; rw [a2_post, array_set_get_self, ha1, ha, hi1]
      · rw [a2_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi11 : i.val = 11 := by have : ¬ (i.val < 11) := hlt; omega
      intro j hj; exact hinv j (by omega)
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

private theorem pure_thash16_in32_x11_spec (k : Array Std.U8 32#usize)
    (inps : Array (Array Std.U8 32#usize) 11#usize) (ctrs : Array Std.U64 11#usize) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32_x11 k inps ctrs ⦃ out =>
      ∀ i (hi : i < 11),
        bytesToList (out.val[i]'(by have h : out.val.length = 11 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[i]'(by have h : inps.val.length = 11 := inps.property; omega)))
            32 (u64ToUInt64 (ctrs.val[i]'(by have h : ctrs.val.length = 11 := ctrs.property; omega))) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32_x11
         blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32_x11_loop
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 11),
      ∀ j (hj : j < p.2.val),
        bytesToList (p.1.val[j]'(by have hp : p.1.val.length = 11 := p.1.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[j]'(by have hp : inps.val.length = 11 := inps.property; omega)))
            32 (u64ToUInt64 (ctrs.val[j]'(by have hp : ctrs.val.length = 11 := ctrs.property; omega))))
    (measure := fun p => 11 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in32_x11_loop.body
    by_cases hlt : i < 11#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 11 := hlt
      step as ⟨a, ha⟩; step as ⟨i1, hi1⟩
      step with pure_thash16_in32_spec as ⟨a1, ha1⟩
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      by_cases hji : j = i.val
      · subst hji; rw [a2_post, array_set_get_self, ha1, ha, hi1]
      · rw [a2_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi11 : i.val = 11 := by have : ¬ (i.val < 11) := hlt; omega
      intro j hj; exact hinv j (by omega)
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

private theorem pure_thash16_in16_x22_spec (k : Array Std.U8 32#usize)
    (inps : Array (Array Std.U8 16#usize) 22#usize) (ctrs : Array Std.U64 22#usize) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x22 k inps ctrs ⦃ out =>
      ∀ i (hi : i < 22),
        bytesToList (out.val[i]'(by have h : out.val.length = 22 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[i]'(by have h : inps.val.length = 22 := inps.property; omega)))
            16 (u64ToUInt64 (ctrs.val[i]'(by have h : ctrs.val.length = 22 := ctrs.property; omega))) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x22
         blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x22_loop
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 22),
      ∀ j (hj : j < p.2.val),
        bytesToList (p.1.val[j]'(by have hp : p.1.val.length = 22 := p.1.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[j]'(by have hp : inps.val.length = 22 := inps.property; omega)))
            16 (u64ToUInt64 (ctrs.val[j]'(by have hp : ctrs.val.length = 22 := ctrs.property; omega))))
    (measure := fun p => 22 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_in16_x22_loop.body
    by_cases hlt : i < 22#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 22 := hlt
      step as ⟨a, ha⟩; step as ⟨i1, hi1⟩
      step with pure_thash16_in16_spec as ⟨a1, ha1⟩
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      by_cases hji : j = i.val
      · subst hji; rw [a2_post, array_set_get_self, ha1, ha, hi1]
      · rw [a2_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi22 : i.val = 22 := by have : ¬ (i.val < 22) := hlt; omega
      intro j hj; exact hinv j (by omega)
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

private theorem pure_thash16_quad64_x11_spec (k : Array Std.U8 32#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (ctrs : Array Std.U64 11#usize) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad64_x11 k ends ctrs ⦃ out =>
      ∀ q (hq : q < 11),
        bytesToList (out.val[q]'(by have h : out.val.length = 11 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (ends.val[4 * q]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * q + 1]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * q + 2]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * q + 3]'(by have h : ends.val.length = 64 := ends.property; omega)))
            64 (u64ToUInt64 (ctrs.val[q]'(by have h : ctrs.val.length = 11 := ctrs.property; omega))) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad64_x11
         blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad64_x11_loop
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hq : p.2.val ≤ 11),
      ∀ j (hj : j < p.2.val),
        bytesToList (p.1.val[j]'(by have hp : p.1.val.length = 11 := p.1.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (ends.val[4 * j]'(by have hp : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * j + 1]'(by have hp : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * j + 2]'(by have hp : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * j + 3]'(by have hp : ends.val.length = 64 := ends.property; omega)))
            64 (u64ToUInt64 (ctrs.val[j]'(by have hp : ctrs.val.length = 11 := ctrs.property; omega))))
    (measure := fun p => 11 - p.2.val)
  · intro ⟨out, q⟩ ⟨hq, hinv⟩
    dsimp only at hq hinv
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad64_x11_loop.body
    by_cases hlt : q < 11#usize
    · simp only [hlt, ↓reduceIte]; have hqv : q.val < 11 := hlt
      step as ⟨i, hi⟩; step as ⟨a, ha⟩; step as ⟨i1, hi1⟩; step as ⟨a1, ha1⟩
      step as ⟨i2, hi2⟩; step as ⟨a2, ha2⟩; step as ⟨i3, hi3⟩; step as ⟨a3, ha3⟩
      step as ⟨b, hb⟩; step as ⟨i4, hi4⟩
      step with pure_thash16_in64_spec as ⟨a4, ha4⟩
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      by_cases hji : j = q.val
      · subst hji; rw [a5_post, array_set_get_self, ha4, hb, hi4]
        simp only [ha, ha1, ha2, ha3, hi, hi1, hi2, hi3]
      · rw [a5_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hq11 : q.val = 11 := by have : ¬ (q.val < 11) := hlt; omega
      intro j hj; exact hinv j (by omega)
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

private theorem pure_thash16_quad64_x5_spec (k : Array Std.U8 32#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (ctrs : Array Std.U64 5#usize) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad64_x5 k ends ctrs ⦃ out =>
      ∀ r (hr : r < 5),
        bytesToList (out.val[r]'(by have h : out.val.length = 5 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (ends.val[4 * (11 + r)]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * (11 + r) + 1]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * (11 + r) + 2]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * (11 + r) + 3]'(by have h : ends.val.length = 64 := ends.property; omega)))
            64 (u64ToUInt64 (ctrs.val[r]'(by have h : ctrs.val.length = 5 := ctrs.property; omega))) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad64_x5
         blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad64_x5_loop
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hr : p.2.val ≤ 5),
      ∀ j (hj : j < p.2.val),
        bytesToList (p.1.val[j]'(by have hp : p.1.val.length = 5 := p.1.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (ends.val[4 * (11 + j)]'(by have hp : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * (11 + j) + 1]'(by have hp : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * (11 + j) + 2]'(by have hp : ends.val.length = 64 := ends.property; omega)) ++
             bytesToList (ends.val[4 * (11 + j) + 3]'(by have hp : ends.val.length = 64 := ends.property; omega)))
            64 (u64ToUInt64 (ctrs.val[j]'(by have hp : ctrs.val.length = 5 := ctrs.property; omega))))
    (measure := fun p => 5 - p.2.val)
  · intro ⟨out, r⟩ ⟨hr, hinv⟩
    dsimp only at hr hinv
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad64_x5_loop.body
    by_cases hlt : r < 5#usize
    · simp only [hlt, ↓reduceIte]; have hrv : r.val < 5 := hlt
      step as ⟨q, hq⟩; step as ⟨i, hi⟩; step as ⟨a, ha⟩; step as ⟨i1, hi1⟩; step as ⟨a1, ha1⟩
      step as ⟨i2, hi2⟩; step as ⟨a2, ha2⟩; step as ⟨i3, hi3⟩; step as ⟨a3, ha3⟩
      step as ⟨b, hb⟩; step as ⟨i4, hi4⟩
      step with pure_thash16_in64_spec as ⟨a4, ha4⟩
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      by_cases hji : j = r.val
      · subst hji; rw [a5_post, array_set_get_self, ha4, hb, hi4]
        simp only [ha, ha1, ha2, ha3, hi, hi1, hi2, hi3, hq]
      · rw [a5_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hr5 : r.val = 5 := by have : ¬ (r.val < 5) := hlt; omega
      intro j hj; exact hinv j (by omega)
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

private theorem pure_thash16_quad16_x4_spec (k : Array Std.U8 32#usize)
    (mid16 : Array (Array Std.U8 16#usize) 16#usize) (ctrs : Array Std.U64 4#usize) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad16_x4 k mid16 ctrs ⦃ out =>
      ∀ r (hr : r < 4),
        bytesToList (out.val[r]'(by have h : out.val.length = 4 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (mid16.val[4 * r]'(by have h : mid16.val.length = 16 := mid16.property; omega)) ++
             bytesToList (mid16.val[4 * r + 1]'(by have h : mid16.val.length = 16 := mid16.property; omega)) ++
             bytesToList (mid16.val[4 * r + 2]'(by have h : mid16.val.length = 16 := mid16.property; omega)) ++
             bytesToList (mid16.val[4 * r + 3]'(by have h : mid16.val.length = 16 := mid16.property; omega)))
            64 (u64ToUInt64 (ctrs.val[r]'(by have h : ctrs.val.length = 4 := ctrs.property; omega))) ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad16_x4
         blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad16_x4_loop
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hr : p.2.val ≤ 4),
      ∀ j (hj : j < p.2.val),
        bytesToList (p.1.val[j]'(by have hp : p.1.val.length = 4 := p.1.property; omega)) =
          BlincsSpec.thash16 (bytesToList k)
            (bytesToList (mid16.val[4 * j]'(by have hp : mid16.val.length = 16 := mid16.property; omega)) ++
             bytesToList (mid16.val[4 * j + 1]'(by have hp : mid16.val.length = 16 := mid16.property; omega)) ++
             bytesToList (mid16.val[4 * j + 2]'(by have hp : mid16.val.length = 16 := mid16.property; omega)) ++
             bytesToList (mid16.val[4 * j + 3]'(by have hp : mid16.val.length = 16 := mid16.property; omega)))
            64 (u64ToUInt64 (ctrs.val[j]'(by have hp : ctrs.val.length = 4 := ctrs.property; omega))))
    (measure := fun p => 4 - p.2.val)
  · intro ⟨out, r⟩ ⟨hr, hinv⟩
    dsimp only at hr hinv
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.thash16_quad16_x4_loop.body
    by_cases hlt : r < 4#usize
    · simp only [hlt, ↓reduceIte]; have hrv : r.val < 4 := hlt
      step as ⟨i, hi⟩; step as ⟨a, ha⟩; step as ⟨i1, hi1⟩; step as ⟨a1, ha1⟩
      step as ⟨i2, hi2⟩; step as ⟨a2, ha2⟩; step as ⟨i3, hi3⟩; step as ⟨a3, ha3⟩
      step as ⟨b, hb⟩; step as ⟨i4, hi4⟩
      step with pure_thash16_in64_spec as ⟨a4, ha4⟩
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      by_cases hji : j = r.val
      · subst hji; rw [a5_post, array_set_get_self, ha4, hb, hi4]
        simp only [ha, ha1, ha2, ha3, hi, hi1, hi2, hi3]
      · rw [a5_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hr4 : r.val = 4 := by have : ¬ (r.val < 4) := hlt; omega
      intro j hj; exact hinv j (by omega)
  · exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

private theorem pure_hash_chunks_with_first_spec
    (kw : Array Std.U32 8#usize) (first : Option (Array Std.U8 1024#usize))
    (rest : Slice Std.U8) (startCtr : Std.U64) (flags : Std.U32)
    (out : Slice (Array Std.U8 32#usize)) :
    startCtr.val + out.val.length < 2 ^ 64 →
    (match first with
     | some _ => rest.val.length ≥ (out.val.length - 1) * 1024
     | none => rest.val.length ≥ out.val.length * 1024) →
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_chunks_with_first
      kw first rest startCtr flags out ⦃ res =>
        res.val.length = out.val.length ∧
        ∀ i (hi : i < res.val.length),
          let chunkBytes := match first with
            | some c0 => if i == 0 then bytesToList c0 else ((sliceToList rest).drop ((i - 1) * 1024)).take 1024
            | none => ((sliceToList rest).drop (i * 1024)).take 1024
          bytesToList (res.val[i]'hi) =
            BlincsSpec.blake3ChunkCV (wordsToList kw) chunkBytes (UInt64.ofNat (startCtr.val + i)) (u32ToUInt32 flags) 0 ⦄ := by
  intro hctr hrest
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_chunks_with_first
  have hmax := usize_max_ge
  have hout_le_max : out.val.length ≤ Usize.max := out.property
  have hrest_le_max : rest.val.length ≤ Usize.max := rest.property
  have hlen_val : (Slice.len out).val = out.val.length := Slice.len_val out
  have hloop :
      ∀ (out1 : Slice (Array Std.U8 32#usize)) (i0 : Std.Usize)
        (hlen1 : out1.val.length = out.val.length),
        (i0.val = 0 ∧ first = none ∨ i0.val = 0 ∧ out.val.length = 0 ∨
         ∃ (c0 : Array Std.U8 1024#usize) (hpos : 0 < out.val.length),
           first = some c0 ∧ i0.val = 1 ∧
           bytesToList (out1.val[0]'(by omega)) =
             BlincsSpec.blake3ChunkCV (wordsToList kw) (bytesToList c0)
               (UInt64.ofNat startCtr.val) (u32ToUInt32 flags) 0) →
        blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_chunks_with_first_loop
          kw rest startCtr flags out1 (Slice.len out) i0 0#usize ⦃ res =>
            res.val.length = out.val.length ∧
            ∀ j (hj : j < res.val.length),
              let chunkBytes := match first with
                | some c0 => if j == 0 then bytesToList c0 else ((sliceToList rest).drop ((j - 1) * 1024)).take 1024
                | none => ((sliceToList rest).drop (j * 1024)).take 1024
              bytesToList (res.val[j]'hj) =
                BlincsSpec.blake3ChunkCV (wordsToList kw) chunkBytes
                  (UInt64.ofNat (startCtr.val + j)) (u32ToUInt32 flags) 0 ⦄ := by
    intro out1 i0 hlen1 hinit
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_chunks_with_first_loop
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hlen : p.1.val.length = out.val.length) (hi : p.2.1.val ≤ out.val.length)
          (hri : p.2.1.val = i0.val + p.2.2.val),
        ∀ j (hj : j < p.2.1.val),
          let chunkBytes := match first with
            | some c0 => if j == 0 then bytesToList c0 else ((sliceToList rest).drop ((j - 1) * 1024)).take 1024
            | none => ((sliceToList rest).drop (j * 1024)).take 1024
          bytesToList (p.1.val[j]'(by omega)) =
            BlincsSpec.blake3ChunkCV (wordsToList kw) chunkBytes
              (UInt64.ofNat (startCtr.val + j)) (u32ToUInt32 flags) 0)
      (measure := fun p => out.val.length - p.2.1.val)
    · intro ⟨cur, i, ridx⟩ ⟨hlen, hi, hri, hinv⟩
      dsimp only at hlen hi hri hinv
      unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_chunks_with_first_loop.body
      by_cases hlt : i < Slice.len out
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < out.val.length := by have : i.val < (Slice.len out).val := hlt; omega
        have hr_bound : (ridx.val + 1) * 1024 ≤ rest.val.length := by
          rcases hinit with ⟨hi0, hf⟩ | ⟨hi0, hz⟩ | ⟨c0, hpos, hf, hi0, _⟩
          · rw [hf] at hrest
            have h1 : ridx.val + 1 ≤ out.val.length := by omega
            exact Nat.le_trans (Nat.mul_le_mul_right 1024 h1) hrest
          · omega
          · rw [hf] at hrest
            have h1 : ridx.val + 1 ≤ out.val.length - 1 := by omega
            exact Nat.le_trans (Nat.mul_le_mul_right 1024 h1) hrest
        have hi4_le : i.val < 2 ^ 64 := by omega
        have hstart_add : startCtr.val + i.val ≤ U64.max := by rw [u64_max_eq]; omega
        step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩
        step as ⟨s, hs⟩
        step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩
        have hs1024 : s.val.length = 1024 := by
          rw [hs]; unfold List.slice; rw [List.length_take, List.length_drop, hi1, hi3, hi2]; omega
        step with rust_hash_one_chunk_1024_spec kw s i5 flags hs1024 as ⟨a, ha⟩
        step as ⟨s1, hs1⟩; step as ⟨i6, hi6⟩
        have hs_eq : sliceToList s = ((sliceToList rest).drop (ridx.val * 1024)).take 1024 := by
          unfold sliceToList; rw [hs]
          have hsub : List.slice i1.val i3.val rest.val = (rest.val.drop (ridx.val * 1024)).take 1024 := by
            unfold List.slice; rw [hi1, hi3, hi2]
            have hdiff : (ridx.val + 1) * 1024 - ridx.val * 1024 = 1024 := by omega
            rw [hdiff]
          rw [hsub, List.map_take, List.map_drop]
        have hi5_eq : u64ToUInt64 i5 = UInt64.ofNat (startCtr.val + i.val) := by
          apply u64_ofNat_eq
          have hcast : i4.val = i.val := cast_u64_val i hi4_le |>.symm ▸ hi4 ▸ rfl
          omega
        refine ⟨⟨by rw [hs1]; simp [hlen], by omega, by omega, ?_⟩, by omega⟩
        intro j hj
        subst hs1
        by_cases hji : j = i.val
        · subst hji; rw [slice_set_get_self, ha, hs_eq, hi5_eq]
          rcases hinit with ⟨hi0, hf⟩ | ⟨hi0, hz⟩ | ⟨c0, hpos, hf, hi0, _⟩
          · subst hf; have : ridx.val = i.val := by omega
            simp only [this]
          · omega
          · subst hf; have hne0 : (i.val == 0) = false := by simp [show i.val ≠ 0 by omega]
            have hri' : ridx.val = i.val - 1 := by omega
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, hri']
        · rw [slice_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hieq : i.val = out.val.length := by have : ¬ (i.val < (Slice.len out).val) := hlt; omega
        exact ⟨hlen, fun j hj => hinv j (by omega)⟩
    · dsimp only
      refine ⟨hlen1, ?_, ?_, ?_⟩
      · rcases hinit with ⟨hi0, _⟩ | ⟨hi0, _⟩ | ⟨_, hpos, _, hi0, _⟩ <;> omega
      · rcases hinit with ⟨hi0, _⟩ | ⟨hi0, _⟩ | ⟨_, _, _, hi0, _⟩ <;> simp [hi0]
      · intro j hj
        rcases hinit with ⟨hi0, _⟩ | ⟨hi0, _⟩ | ⟨c0, hpos, hf, hi0, hc0⟩
        · omega
        · omega
        · have hj0 : j = 0 := by omega
          subst hj0; subst hf; simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, hc0]
  cases first with
  | none =>
    step with hloop out 0#usize rfl (Or.inl ⟨rfl, rfl⟩) as ⟨res, hres1, hres2⟩
    exact ⟨hres1, hres2⟩
  | some c0 =>
    dsimp only
    by_cases hpos : Slice.len out > 0#usize
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpos h)]
      have hposv : 0 < out.val.length := by have : (Slice.len out).val > 0 := hpos; omega
      step as ⟨s, hs⟩
      have hs1024 : s.val.length = 1024 := by
        have hc0 : c0.to_slice.val.length = 1024 := by simp [Array.to_slice, c0.property]
        rw [hs]; exact hc0
      step with rust_hash_one_chunk_1024_spec kw s startCtr flags hs1024 as ⟨a, ha⟩
      step as ⟨s1, hs1⟩
      have hs1_len : s1.val.length = out.val.length := by rw [hs1]; simp
      have hs1_0 : bytesToList (s1.val[0]'(by omega)) =
          BlincsSpec.blake3ChunkCV (wordsToList kw) (bytesToList c0)
            (UInt64.ofNat startCtr.val) (u32ToUInt32 flags) 0 := by
        subst hs1
        change bytesToList ((out.set 0#usize a).val[(0#usize).val]'_) = _
        rw [slice_set_get_self, ha, u64_ofNat_eq rfl]
        have hs_eq : sliceToList s = bytesToList c0 := by rw [hs]; unfold sliceToList bytesToList; simp
        rw [hs_eq]
      exact hloop s1 1#usize hs1_len (Or.inr (Or.inr ⟨c0, hposv, rfl, rfl, hs1_0⟩))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpos)]
      have hz : out.val.length = 0 := by have : ¬ ((Slice.len out).val > 0) := hpos; omega
      step with hloop out 0#usize rfl (Or.inr (Or.inl ⟨rfl, hz⟩)) as ⟨res, hres1, hres2⟩
      exact ⟨hres1, hres2⟩

private theorem pure_hash_adjacent_parents_spec
    (kw : Array Std.U32 8#usize) (children : Slice (Array Std.U8 32#usize))
    (flags : Std.U32) (out : Slice (Array Std.U8 32#usize))
    (hch : children.val.length ≥ 2 * out.val.length) :
    blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_adjacent_parents
      kw children flags out ⦃ res =>
        ∃ (hlen : res.val.length = out.val.length),
        ∀ i (hi : i < res.val.length),
          bytesToList (res.val[i]'hi) =
            BlincsSpec.blake3ParentCV (wordsToList kw)
              (bytesToList (children.val[2 * i]'(by omega)))
              (bytesToList (children.val[2 * i + 1]'(by omega)))
              (u32ToUInt32 flags) 0 ⦄ := by
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_adjacent_parents
  have hmax := usize_max_ge
  have hch_le : children.val.length ≤ Usize.max := children.property
  have hlen_val : (Slice.len out).val = out.val.length := Slice.len_val out
  step as ⟨pf, hpf1, hpf2⟩
  unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_adjacent_parents_loop0
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hlen : p.1.val.length = out.val.length) (hi : p.2.val ≤ out.val.length),
      ∀ j (hj : j < p.2.val),
        bytesToList (p.1.val[j]'(by omega)) =
          BlincsSpec.blake3ParentCV (wordsToList kw)
            (bytesToList (children.val[2 * j]'(by omega)))
            (bytesToList (children.val[2 * j + 1]'(by omega)))
            (u32ToUInt32 flags) 0)
    (measure := fun p => out.val.length - p.2.val)
  · intro ⟨cur, i⟩ ⟨hlen, hi, hinv⟩
    dsimp only at hlen hi hinv
    unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_adjacent_parents_loop0.body
    by_cases hlt : i < Slice.len out
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < out.val.length := by have : i.val < (Slice.len out).val := hlt; omega
      step as ⟨i1, hi1⟩; step as ⟨left, hleft⟩; step as ⟨i2, hi2⟩; step as ⟨right, hright⟩
      have hpair :
          blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_adjacent_parents_loop0_loop0
            left right (Array.repeat 64#usize 0#u8) 0#usize ⦃ pair1 =>
              bytesToList pair1 = bytesToList left ++ bytesToList right ⦄ := by
        unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_adjacent_parents_loop0_loop0
        have hl32 : left.val.length = 32 := left.property
        have hr32 : right.val.length = 32 := right.property
        apply loop.spec_decr_nat
          (inv := fun q => ∃ (hj : q.2.val ≤ 32),
            ∀ k (hk : k < q.2.val),
              (q.1.val[k]'(by have hp : q.1.val.length = 64 := q.1.property; omega)) = left.val[k]'(by omega) ∧
              (q.1.val[32 + k]'(by have hp : q.1.val.length = 64 := q.1.property; omega)) = right.val[k]'(by omega))
          (measure := fun q => 32 - q.2.val)
        · intro ⟨pair, j⟩ ⟨hj, hjinv⟩
          dsimp only at hj hjinv
          unfold blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_adjacent_parents_loop0_loop0.body
          by_cases hltj : j < 32#usize
          · simp only [hltj, ↓reduceIte]; have hjv : j.val < 32 := hltj
            step as ⟨v0, hv0⟩; step as ⟨pair1, hpair1⟩; step as ⟨v1, hv1⟩; step as ⟨off1, hoff1⟩
            step as ⟨a, ha⟩; step as ⟨j1, hj1⟩
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro k hk
            by_cases hkj : k = j.val
            · subst hkj
              refine ⟨?_, ?_⟩
              · rw [ha, hpair1, array_set_get_ne _ _ _ _ _ (by omega), array_set_get_self, hv0]
              · have h32 : 32 + j.val = off1.val := by omega
                simp only [h32]; rw [ha, array_set_get_self, hv1]
            · have ⟨h0, h1⟩ := hjinv k (by omega)
              refine ⟨?_, ?_⟩
              · rw [ha, hpair1, array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]; exact h0
              · rw [ha, hpair1, array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]; exact h1
          · simp only [hltj, ↓reduceIte]; apply wp_ok
            have hj32 : j.val = 32 := by have : ¬ (j.val < 32) := hltj; omega
            apply bytesToList_ext 64 rfl (by simp [bytesToList_len32])
            intro k hk64
            by_cases hk32 : k < 32
            · have ⟨heq, _⟩ := hjinv k (by omega)
              rw [List.getElem_append_left (by rw [bytesToList_len32]; exact hk32)]
              have hmap : (bytesToList left)[k]'(by rw [bytesToList_len32]; omega) = u8ToUInt8 (left.val[k]'(by omega)) := by
                unfold bytesToList; exact List.getElem_map _
              rw [hmap, heq]
            · have ⟨_, heq⟩ := hjinv (k - 32) (by omega)
              have hadd : 32 + (k - 32) = k := by omega
              rw [List.getElem_append_right (by rw [bytesToList_len32]; omega)]
              simp only [bytesToList_len32]
              have hmap : (bytesToList right)[k - 32]'(by rw [bytesToList_len32]; omega) = u8ToUInt8 (right.val[k - 32]'(by omega)) := by
                unfold bytesToList; exact List.getElem_map _
              rw [hmap, ← heq]; simp only [hadd]
        · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      step with hpair as ⟨pair1, hpair1⟩
      step*
      have hpf_eq : u32ToUInt32 pf = u32ToUInt32 flags ||| BlincsSpec.flagParent ||| 0 := by
        apply UInt32.eq_of_toBitVec_eq
        have h1 : pf.bv = flags.bv ||| blincs_verify_kernels.PARENT.bv := hpf2
        exact h1.trans (by simp only [UInt32.or_zero]; unfold blincs_verify_kernels.PARENT BlincsSpec.flagParent; rfl)
      refine ⟨⟨by rw [s_post]; simp [hlen], by omega, ?_⟩, by omega⟩
      intro j hj
      subst s_post
      by_cases hji : j = i.val
      · subst hji
        rw [slice_set_get_self, a_post, cv_post, hpair1, hpf_eq]
        unfold BlincsSpec.blake3ParentCV
        rw [List.take_of_length_le (by rw [bytesToList_len32]),
            List.take_of_length_le (by rw [bytesToList_len32])]
        simp only [hleft, hright, hi1, hi2]; rfl
      · rw [slice_set_get_ne _ _ _ _ _ (by omega)]; exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hieq : i.val = out.val.length := by have : ¬ (i.val < (Slice.len out).val) := hlt; omega
      exact ⟨hlen, fun j hj => hinv j (by omega)⟩
  · exact ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

-- ========================================================================== --
-- 5. Unconditional Discharge of `VerifyBackendSound PureBackend`             --
-- ========================================================================== --

theorem pure_backend_sound :
    VerifyBackendSound blincs_verify_kernels.pure.PureBackend.Insts.Blincs_verify_kernelsVerifyBackend where
  compress_block_spec cv blk blen ctr flags :=
    rust_blake3_compress_cv_spec cv blk blen ctr flags
  thash16_in16_spec := pure_thash16_in16_spec
  thash16_in32_spec := pure_thash16_in32_spec
  thash16_in48_spec := pure_thash16_in48_spec
  thash16_in64_spec := pure_thash16_in64_spec
  thash32_in60_spec := pure_thash32_in60_spec
  thash32_in64_spec := pure_thash32_in64_spec
  vk_commit_24_spec := pure_vk_commit_24_spec
  ct_eq_24_spec := pure_ct_eq_24_spec
  thash16_in16_x11_spec := pure_thash16_in16_x11_spec
  thash16_in32_x11_spec := pure_thash16_in32_x11_spec
  thash16_in16_x22_spec := pure_thash16_in16_x22_spec
  thash16_quad64_x11_spec := pure_thash16_quad64_x11_spec
  thash16_quad64_x5_spec := pure_thash16_quad64_x5_spec
  thash16_quad16_x4_spec := pure_thash16_quad16_x4_spec
  hash_chunks_with_first_spec := pure_hash_chunks_with_first_spec
  hash_adjacent_parents_spec := pure_hash_adjacent_parents_spec

end BlincsPureBackendProof
