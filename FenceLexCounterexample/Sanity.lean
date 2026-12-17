/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Solution
import Mathlib.Tactic

/-!
Non-vacuity witnesses and affirmative/negative definition tests for the
`FenceLexCounterexample` `Challenge.lean` specification.

* Every compared theorem with binders gets a concrete `*_nonvacuous` witness
  satisfying every hypothesis simultaneously without `sorry` or `native_decide`.
* Core definitions (`IsComposition`, `fenceEdgeDirs`, `fenceEdgeUp`, `fenceLeBool`,
  `fenceLe`, `fenceCoverEdge`, `Covers`, `HasSymmetricRanks`, `IsLinearExtension`,
  `listLexLT`, `lexIncLT`, `lexWordLT`, `lexKey`, `modeKey`, `kTheorem12Goal`,
  `kComps`, `IsSCD`, `IsBCD`, `IsNCD`) get affirmative and negative/mutant tests.
-/

@[expose] public section

namespace FenceLexCounterexample

open MaxLeanKernel

/-! ## Witness Data -/

def sanityEmptyIdeal {V : Type*} (P : FinPoset V) : OrderIdeal P where
  carrier := ∅
  isLower := fun _ _ hy _ => absurd hy (Finset.notMem_empty _)

def sanitySingZeroF111 : OrderIdeal f111Fence where
  carrier := {0}
  isLower := by
    intro x y hy hxy
    simp only [Finset.mem_singleton] at hy ⊢
    subst hy
    have hb := (fenceLe_iff_fenceLeBool f111Alpha x 0).mp hxy
    fin_cases x <;> first | rfl | (exfalso; revert hb; decide)

private def m2f01Ext : Fin 8 ≃ Fin 8 :=
  mkEquivFromLists [(0 : Fin 8), 3, 2, 1, 6, 5, 4, 7] [(0 : Fin 8), 3, 2, 1, 6, 5, 4, 7] rfl rfl

private def m2f02Ext : Fin 9 ≃ Fin 9 :=
  mkEquivFromLists [(0 : Fin 9), 3, 2, 1, 7, 6, 5, 4, 8] [(0 : Fin 9), 3, 2, 1, 7, 6, 5, 4, 8] rfl rfl

private def m2f03Ext : Fin 9 ≃ Fin 9 :=
  mkEquivFromLists [(0 : Fin 9), 4, 3, 2, 1, 7, 6, 5, 8] [(0 : Fin 9), 4, 3, 2, 1, 7, 6, 5, 8] rfl rfl

private def m2f04Ext : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists [(0 : Fin 10), 3, 2, 1, 8, 7, 6, 5, 4, 9] [(0 : Fin 10), 3, 2, 1, 8, 7, 6, 5, 4, 9] rfl rfl

private def m2f05Ext : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists [(0 : Fin 10), 5, 4, 3, 2, 1, 8, 7, 6, 9] [(0 : Fin 10), 5, 4, 3, 2, 1, 8, 7, 6, 9] rfl rfl

private def m2f06Ext : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists [(0 : Fin 10), 4, 3, 2, 1, 8, 7, 6, 5, 9] [(0 : Fin 10), 4, 3, 2, 1, 8, 7, 6, 5, 9] rfl rfl

private def m2f07Ext : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists [(0 : Fin 10), 3, 2, 1, 4, 5, 8, 7, 6, 9] [(0 : Fin 10), 3, 2, 1, 4, 5, 8, 7, 6, 9] rfl rfl

private def m2f08Ext : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists [(0 : Fin 10), 1, 4, 3, 2, 7, 6, 5, 8, 9] [(0 : Fin 10), 1, 4, 3, 2, 7, 6, 5, 8, 9] rfl rfl

private def m2f09Ext : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists [(0 : Fin 10), 2, 1, 6, 5, 4, 3, 8, 7, 9] [(0 : Fin 10), 2, 1, 6, 5, 4, 3, 8, 7, 9] rfl rfl

private def m2f10Ext : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists [(0 : Fin 10), 2, 1, 5, 4, 3, 8, 7, 6, 9] [(0 : Fin 10), 2, 1, 5, 4, 3, 8, 7, 6, 9] rfl rfl

private def m2f11Ext : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists [(0 : Fin 10), 3, 2, 1, 6, 5, 4, 8, 7, 9] [(0 : Fin 10), 3, 2, 1, 6, 5, 4, 8, 7, 9] rfl rfl

private def m2f12Ext : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists [(0 : Fin 10), 3, 2, 1, 5, 4, 8, 7, 6, 9] [(0 : Fin 10), 3, 2, 1, 5, 4, 8, 7, 6, 9] rfl rfl

private def f311113Ext : Fin 11 ≃ Fin 11 :=
  mkEquivFromLists [(0 : Fin 11), 1, 2, 4, 3, 6, 5, 10, 9, 8, 7]
    [(0 : Fin 11), 1, 2, 4, 3, 6, 5, 10, 9, 8, 7] rfl rfl

/-! ## Affirmative and Negative / Mutant Definition Tests -/

theorem sanity_isComposition_pos : IsComposition [2, 1, 3] := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> omega

theorem sanity_isComposition_neg : ¬ IsComposition [2, 0, 1] := by
  intro h
  have h0 : 1 ≤ (0 : ℕ) := h 0 (by simp)
  omega

theorem sanity_fenceEdgeDirs_f111 : fenceEdgeDirs [1, 1, 1] = [true, false, true] := rfl

theorem sanity_fenceEdgeDirs_f111_ne : fenceEdgeDirs [1, 1, 1] ≠ [false, true, false] := by decide

theorem sanity_fenceEdgeUp_pos : fenceEdgeUp [2, 1] 0 = true := rfl

theorem sanity_fenceEdgeUp_neg : fenceEdgeUp [2, 1] 2 ≠ true := by decide

theorem sanity_fenceLeBool_pos : fenceLeBool [1, 1, 1] 0 1 = true := rfl

theorem sanity_fenceLeBool_neg : fenceLeBool [1, 1, 1] 1 0 ≠ true := by decide

theorem sanity_fenceLe_pos : fenceLe [1, 1, 1] 0 1 :=
  (fenceLe_iff_fenceLeBool [1, 1, 1] 0 1).mpr rfl

theorem sanity_fenceLe_neg : ¬ fenceLe [1, 1, 1] 1 0 := by
  intro h
  have hb := (fenceLe_iff_fenceLeBool [1, 1, 1] 1 0).mp h
  revert hb; decide

theorem sanity_fenceCoverEdge_pos : fenceCoverEdge [1, 1, 1] 0 1 :=
  Or.inl ⟨rfl, rfl⟩

theorem sanity_fenceCoverEdge_neg : ¬ fenceCoverEdge [1, 1, 1] 1 0 := by
  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
  · revert h1; decide
  · revert h2; decide

theorem sanity_covers_pos : Covers f111Fence (sanityEmptyIdeal f111Fence) sanitySingZeroF111 :=
  ⟨Finset.empty_subset _, rfl⟩

theorem sanity_covers_neg : ¬ Covers f111Fence sanitySingZeroF111 (sanityEmptyIdeal f111Fence) := by
  intro ⟨_, hrank⟩
  change (0 : ℕ) = 1 + 1 at hrank
  omega

theorem sanity_hasSymmetricRanks_pos : HasSymmetricRanks f111Fence :=
  hasSymmetricRanks_f111

theorem sanity_hasSymmetricRanks_neg : ¬ HasSymmetricRanks f3223Fence := by
  intro h
  have h1 := h 1 (by simp)
  have h1a : rankCount f3223Fence 1 = 3 := rankCount_f3223 1 (by omega)
  have h10a : rankCount f3223Fence 10 = 2 := rankCount_f3223 10 (by omega)
  have hcard : Fintype.card (Fin 11) - 1 = 10 := by simp
  rw [hcard, h1a, h10a] at h1
  omega

theorem sanity_isLinearExtension_pos : IsLinearExtension headFence headFirstExt :=
  headFirstExt_isLinearExtension

theorem sanity_isLinearExtension_neg : ¬ IsLinearExtension headFence headWitnessLabeling :=
  headWitness_not_linearExtension

theorem sanity_listLexLT_pos : listLexLT ([0, 2] : List ℕ) [1, 0] :=
  Or.inl (by omega)

theorem sanity_listLexLT_neg : ¬ listLexLT ([1, 0] : List ℕ) [0, 2] := by
  rintro (h | ⟨h, _⟩) <;> omega

theorem sanity_lexKey_pos : lexKey (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) = 4 := by decide

theorem sanity_lexKey_neg : lexKey (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) ≠ 1 := by decide

theorem sanity_modeKey_mode1_pos :
    modeKey .mode1 (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) = 3 := by decide

theorem sanity_modeKey_mode1_ne_mode2 :
    modeKey .mode1 (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) ≠
    modeKey .mode2 (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) := by decide

theorem sanity_lexIncLT_pos : lexIncLT (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) {1} := by
  rw [lexIncLT_iff_lexKey_gt_of_card_eq (Equiv.refl (Fin 3)) (by decide)]
  decide

theorem sanity_lexIncLT_neg : ¬ lexIncLT (Equiv.refl (Fin 3)) ({1} : Finset (Fin 3)) {0} := by
  rw [lexIncLT_iff_lexKey_gt_of_card_eq (Equiv.refl (Fin 3)) (by decide)]
  decide

theorem sanity_lexWordLT_pos : lexWordLT (Equiv.refl (Fin 3)) ({1} : Finset (Fin 3)) {0} := by
  rw [lexWordLT_iff_lexKey_lt]
  decide

theorem sanity_lexWordLT_neg : ¬ lexWordLT (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) {1} := by
  rw [lexWordLT_iff_lexKey_lt]
  decide

theorem sanity_kTheorem12Goal_scd : kTheorem12Goal [2, 1, 1, 1, 1, 1, 2] = .scd := rfl

theorem sanity_kTheorem12Goal_bcd_ne_scd : kTheorem12Goal [3, 2, 2, 3] ≠ .scd := by decide

theorem sanity_kComps_two : kComps 2 = [[1, 1], [2]] := rfl

theorem sanity_kComps_two_ne_empty : kComps 2 ≠ [] := by decide

theorem sanity_isSCD_headWitness_pos :
    IsSCD (lcd .mode1 headFence headWitnessLabeling) :=
  headWitness_mode1_scd_ncd.1

theorem sanity_isSCD_headFirstExt_neg :
    ¬ IsSCD (lcd .mode1 headFence headFirstExt) :=
  (headFence_refutation_mode1 headFirstExt headFirstExt_isLinearExtension).1

theorem sanity_isBCD_f3223Mode2_pos :
    IsBCD (lcd .mode2 f3223Fence f3223Mode2Labeling) :=
  f3223Mode2_bcd_ncd.1

theorem sanity_isBCD_f3223Mode1_neg :
    ¬ IsBCD (lcd .mode1 f3223Fence f3223Mode2Labeling) :=
  f3223_refutation_mode1 f3223Mode2Labeling f3223Mode2_isLinearExtension

theorem sanity_isNCD_headWitness_pos :
    IsNCD (lcd .mode1 headFence headWitnessLabeling) :=
  headWitness_mode1_scd_ncd.2.1

theorem sanity_isNCD_headFirstExt_neg :
    ¬ IsNCD (lcd .mode1 headFence headFirstExt) :=
  (headFence_refutation_mode1 headFirstExt headFirstExt_isLinearExtension).2.2.2

/-! ## Non-Vacuity Witnesses for Every Quantified Theorem in `Challenge.lean` -/

theorem orderIdeal_ext_nonvacuous :
    ∃ (V : Type) (P : FinPoset V) (I : OrderIdeal P) (J : OrderIdeal P)
      (_ : I.carrier = J.carrier), True :=
  ⟨Fin 4, f111Fence, sanityEmptyIdeal f111Fence, sanityEmptyIdeal f111Fence, rfl, trivial⟩

theorem fenceLe_iff_fenceLeBool_nonvacuous :
    ∃ (α : List ℕ) (_ : Fin (α.sum + 1)) (_ : Fin (α.sum + 1)), True :=
  ⟨[1, 1, 1], 0, 1, trivial⟩

theorem fenceLe_refl_nonvacuous :
    ∃ (α : List ℕ) (_ : Fin (α.sum + 1)), True :=
  ⟨[1, 1, 1], 0, trivial⟩

theorem fenceLe_antisymm_nonvacuous :
    ∃ (α : List ℕ) (u : Fin (α.sum + 1)) (v : Fin (α.sum + 1))
      (_ : fenceLe α u v) (_ : fenceLe α v u), True :=
  ⟨[1, 1, 1], 0, 0, fenceLe_refl [1, 1, 1] 0, fenceLe_refl [1, 1, 1] 0, trivial⟩

theorem fenceLe_trans_nonvacuous :
    ∃ (α : List ℕ) (u : Fin (α.sum + 1)) (v : Fin (α.sum + 1)) (w : Fin (α.sum + 1))
      (_ : fenceLe α u v) (_ : fenceLe α v w), True :=
  ⟨[1, 1, 1], 0, 0, 1, fenceLe_refl [1, 1, 1] 0, sanity_fenceLe_pos, trivial⟩

theorem pickLexMin_mem_nonvacuous :
    ∃ (n : ℕ) (P : FinPoset (Fin n)) (_ : LexMode) (_ : Fin n ≃ Fin n)
      (S : Finset (OrderIdeal P)) (_ : S.Nonempty), True :=
  ⟨4, f111Fence, .mode1, Equiv.refl (Fin 4), {sanityEmptyIdeal f111Fence},
    Finset.singleton_nonempty _, trivial⟩

theorem extendChain_spec_nonvacuous :
    ∃ (n : ℕ) (_ : LexMode) (P : FinPoset (Fin n)) (_ : Fin n ≃ Fin n)
      (cur : OrderIdeal P) (left : Finset (OrderIdeal P)) (_ : cur ∉ left), True :=
  ⟨4, .mode1, f111Fence, Equiv.refl (Fin 4), sanityEmptyIdeal f111Fence, ∅,
    Finset.notMem_empty _, trivial⟩

theorem exists_mem_minRank_nonvacuous :
    ∃ (V : Type) (P : FinPoset V) (left : Finset (OrderIdeal P)) (_ : left.Nonempty), True :=
  ⟨Fin 4, f111Fence, {sanityEmptyIdeal f111Fence}, Finset.singleton_nonempty _, trivial⟩

theorem lcdAux_spec_nonvacuous :
    ∃ (n : ℕ) (_ : LexMode) (P : FinPoset (Fin n)) (_ : Fin n ≃ Fin n)
      (_ : Finset (OrderIdeal P)), True :=
  ⟨4, .mode1, f111Fence, Equiv.refl (Fin 4), ∅, trivial⟩

theorem headFence_refutation_mode1_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension headFence L), True :=
  ⟨headFirstExt, headFirstExt_isLinearExtension, trivial⟩

theorem headFence_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension headFence L), True :=
  ⟨headBestExt, headBestExt_isLinearExtension, trivial⟩

theorem exists_bcd_and_ncd_F_a22d_nonvacuous :
    ∃ (a : ℕ) (d : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d), True :=
  ⟨1, 1, le_rfl, le_rfl, trivial⟩

theorem exists_bcd_and_ncd_F_k22k_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem exists_bcd_F_a22d_ge2_nonvacuous :
    ∃ (a : ℕ) (d : ℕ) (_ : 2 ≤ a) (_ : 2 ≤ d), True :=
  ⟨2, 2, le_rfl, le_rfl, trivial⟩

theorem exists_bcd_F_a221_nonvacuous :
    ∃ (a : ℕ) (_ : 2 ≤ a), True :=
  ⟨2, le_rfl, trivial⟩

theorem card_orderIdeal_F_a22d_nonvacuous :
    ∃ (_ : ℕ) (_ : ℕ), True :=
  ⟨1, 1, trivial⟩

theorem card_orderIdeal_F_k22k_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨1, trivial⟩

theorem lexIncLT_iff_lexWordLT_rev_of_card_eq_nonvacuous :
    ∃ (n : ℕ) (_ : Fin n ≃ Fin n) (s : Finset (Fin n)) (t : Finset (Fin n))
      (_ : s.card = t.card), True :=
  ⟨3, Equiv.refl (Fin 3), {0}, {1}, rfl, trivial⟩

theorem isBCD_iff_isSCD_of_symmetric_ranks_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V)
      (_ : HasSymmetricRanks P) (_ : ChainDecomp P), True :=
  ⟨Fin 10, inferInstance, inferInstance, headFence, hasSymmetricRanks_headFence,
    lcd .mode1 headFence headFirstExt, trivial⟩

theorem isTCD_iff_isSCD_of_symmetric_ranks_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V)
      (_ : HasSymmetricRanks P) (_ : ChainDecomp P), True :=
  ⟨Fin 10, inferInstance, inferInstance, headFence, hasSymmetricRanks_headFence,
    lcd .mode1 headFence headFirstExt, trivial⟩

theorem isNCD_iff_isSCD_of_symmetric_peak_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V)
      (_ : HasSymmetricRanks P) (m : ℕ) (_ : 2 * m = Fintype.card V)
      (_ : ∀ r ≤ Fintype.card V, r ≠ m → rankCount P r < rankCount P m)
      (_ : ChainDecomp P), True :=
  ⟨Fin 10, inferInstance, inferInstance, headFence, hasSymmetricRanks_headFence,
    5, by simp,
    fun r hr hne => headFence_unique_peak r (by simpa using hr) hne,
    lcd .mode1 headFence headFirstExt, trivial⟩

theorem f3223_refutation_mode1_nonvacuous :
    ∃ (L : Fin 11 ≃ Fin 11) (_ : IsLinearExtension f3223Fence L), True :=
  ⟨f3223Mode2Labeling, f3223Mode2_isLinearExtension, trivial⟩

theorem f3223Mode2_isLinearExtension_nonvacuous :
    ∃ (x : Fin 11) (y : Fin 11) (_ : f3223Fence.le x y), True :=
  ⟨0, 0, fenceLe_refl f3223Alpha 0, trivial⟩

theorem rankCount_f3223_nonvacuous :
    ∃ (r : ℕ) (_ : r ≤ 11), True :=
  ⟨5, by omega, trivial⟩

theorem census_mode1_n2_10_nonvacuous :
    ∃ (α : List ℕ) (_ : ∀ a ∈ α, 1 ≤ a) (_ : 1 ≤ α.sum) (_ : α.sum ≤ 9), True :=
  ⟨[1, 1, 1], by decide, by decide, by decide, trivial⟩

theorem census_mode2_n2_10_nonvacuous :
    ∃ (α : List ℕ) (_ : ∀ a ∈ α, 1 ≤ a) (_ : 1 ≤ α.sum) (_ : α.sum ≤ 9), True :=
  ⟨[1, 1, 1], by decide, by decide, by decide, trivial⟩

theorem m2f01_refutation_mode2_nonvacuous :
    ∃ (L : Fin 8 ≃ Fin 8) (_ : IsLinearExtension (fencePoset [1, 2, 1, 2, 1]) L), True :=
  ⟨m2f01Ext, (isLinearExtension_fence_iff [1, 2, 1, 2, 1] m2f01Ext).mpr (by
    intro i hi; change i < 7 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f02_refutation_mode2_nonvacuous :
    ∃ (L : Fin 9 ≃ Fin 9) (_ : IsLinearExtension (fencePoset [1, 2, 1, 3, 1]) L), True :=
  ⟨m2f02Ext, (isLinearExtension_fence_iff [1, 2, 1, 3, 1] m2f02Ext).mpr (by
    intro i hi; change i < 8 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f03_refutation_mode2_nonvacuous :
    ∃ (L : Fin 9 ≃ Fin 9) (_ : IsLinearExtension (fencePoset [1, 3, 1, 2, 1]) L), True :=
  ⟨m2f03Ext, (isLinearExtension_fence_iff [1, 3, 1, 2, 1] m2f03Ext).mpr (by
    intro i hi; change i < 8 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f04_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension (fencePoset [1, 2, 1, 4, 1]) L), True :=
  ⟨m2f04Ext, (isLinearExtension_fence_iff [1, 2, 1, 4, 1] m2f04Ext).mpr (by
    intro i hi; change i < 9 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f05_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension (fencePoset [1, 4, 1, 2, 1]) L), True :=
  ⟨m2f05Ext, (isLinearExtension_fence_iff [1, 4, 1, 2, 1] m2f05Ext).mpr (by
    intro i hi; change i < 9 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f06_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension (fencePoset [1, 3, 1, 3, 1]) L), True :=
  ⟨m2f06Ext, (isLinearExtension_fence_iff [1, 3, 1, 3, 1] m2f06Ext).mpr (by
    intro i hi; change i < 9 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f07_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension (fencePoset [1, 2, 3, 2, 1]) L), True :=
  ⟨m2f07Ext, (isLinearExtension_fence_iff [1, 2, 3, 2, 1] m2f07Ext).mpr (by
    intro i hi; change i < 9 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f08_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension (fencePoset [2, 2, 1, 2, 2]) L), True :=
  ⟨m2f08Ext, (isLinearExtension_fence_iff [2, 2, 1, 2, 2] m2f08Ext).mpr (by
    intro i hi; change i < 9 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f09_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension (fencePoset [1, 1, 1, 3, 1, 1, 1]) L), True :=
  ⟨m2f09Ext, (isLinearExtension_fence_iff [1, 1, 1, 3, 1, 1, 1] m2f09Ext).mpr (by
    intro i hi; change i < 9 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f10_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension (fencePoset [1, 1, 1, 2, 1, 2, 1]) L), True :=
  ⟨m2f10Ext, (isLinearExtension_fence_iff [1, 1, 1, 2, 1, 2, 1] m2f10Ext).mpr (by
    intro i hi; change i < 9 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f11_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension (fencePoset [1, 2, 1, 2, 1, 1, 1]) L), True :=
  ⟨m2f11Ext, (isLinearExtension_fence_iff [1, 2, 1, 2, 1, 1, 1] m2f11Ext).mpr (by
    intro i hi; change i < 9 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem m2f12_refutation_mode2_nonvacuous :
    ∃ (L : Fin 10 ≃ Fin 10) (_ : IsLinearExtension (fencePoset [1, 2, 1, 1, 1, 2, 1]) L), True :=
  ⟨m2f12Ext, (isLinearExtension_fence_iff [1, 2, 1, 1, 1, 2, 1] m2f12Ext).mpr (by
    intro i hi; change i < 9 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem census_mode1_n11_passing_nonvacuous :
    ∃ (α : List ℕ) (_ : ∀ a ∈ α, 1 ≤ a) (_ : α.sum = 10) (_ : α ∉ mode1FailsN11), True :=
  ⟨[10], by decide, rfl, by decide, trivial⟩

theorem census_mode2_n11_passing_nonvacuous :
    ∃ (α : List ℕ) (_ : ∀ a ∈ α, 1 ≤ a) (_ : α.sum = 10) (_ : α ∉ mode2FailsN11), True :=
  ⟨[10], by decide, rfl, by decide, trivial⟩

theorem f311113_refutation_mode1_nonvacuous :
    ∃ (L : Fin 11 ≃ Fin 11) (_ : IsLinearExtension f311113Fence L), True :=
  ⟨f311113Ext, (isLinearExtension_fence_iff f311113Alpha f311113Ext).mpr (by
    intro i hi; change i < 10 at hi; interval_cases i <;> decide +revert), trivial⟩

theorem rankCount_headFence_nonvacuous :
    ∃ (r : ℕ) (_ : r ≤ 10), True :=
  ⟨5, by omega, trivial⟩

theorem hasSymmetricRanks_headFence_nonvacuous :
    ∃ (r : ℕ) (_ : r ≤ Fintype.card (Fin 10)), True :=
  ⟨5, by simp, trivial⟩

theorem headFence_unique_peak_nonvacuous :
    ∃ (r : ℕ) (_ : r ≤ 10) (_ : r ≠ 5), True :=
  ⟨4, by omega, by omega, trivial⟩

theorem headFence_equiv_cd_classes_nonvacuous :
    ∃ (_ : ChainDecomp headFence), True :=
  ⟨lcd .mode1 headFence headFirstExt, trivial⟩

theorem rankCount_f111_nonvacuous :
    ∃ (r : ℕ) (_ : r ≤ 4), True :=
  ⟨2, by omega, trivial⟩

theorem hasSymmetricRanks_f111_nonvacuous :
    ∃ (r : ℕ) (_ : r ≤ Fintype.card (Fin 4)), True :=
  ⟨2, by simp, trivial⟩

theorem esExt241_isLinearExtension_nonvacuous :
    ∃ (x : Fin 8) (y : Fin 8) (_ : f241Fence.le x y), True :=
  ⟨0, 0, fenceLe_refl f241Alpha 0, trivial⟩

theorem headFirstExt_isLinearExtension_nonvacuous :
    ∃ (x : Fin 10) (y : Fin 10) (_ : headFence.le x y), True :=
  ⟨0, 0, fenceLe_refl headAlpha 0, trivial⟩

theorem headBestExt_isLinearExtension_nonvacuous :
    ∃ (x : Fin 10) (y : Fin 10) (_ : headFence.le x y), True :=
  ⟨0, 0, fenceLe_refl headAlpha 0, trivial⟩

theorem theorem12_interlacing_n2_11_nonvacuous :
    ∃ (α : List ℕ) (_ : ∀ a ∈ α, 1 ≤ a) (_ : 1 ≤ α.sum) (_ : α.sum ≤ 10), True :=
  ⟨[1, 1, 1], by decide, by decide, by decide, trivial⟩

theorem fenceLe_iff_reflTransGen_nonvacuous :
    ∃ (α : List ℕ) (_ : Fin (α.sum + 1)) (_ : Fin (α.sum + 1)), True :=
  ⟨[1, 1, 1], 0, 1, trivial⟩

theorem fence_isLower_iff_coverEdges_nonvacuous :
    ∃ (α : List ℕ) (_ : Finset (Fin (α.sum + 1))), True :=
  ⟨[1, 1, 1], {0}, trivial⟩

theorem fence_isLower_iff_adj_nonvacuous :
    ∃ (α : List ℕ) (_ : Finset (Fin (α.sum + 1))), True :=
  ⟨[1, 1, 1], {0}, trivial⟩

theorem covers_iff_exists_insert_nonvacuous :
    ∃ (V : Type) (_ : DecidableEq V) (P : FinPoset V)
      (_ : OrderIdeal P) (_ : OrderIdeal P), True :=
  ⟨Fin 4, inferInstance, f111Fence, sanityEmptyIdeal f111Fence, sanitySingZeroF111, trivial⟩

theorem lexWordLT_iff_lexKey_lt_nonvacuous :
    ∃ (n : ℕ) (_ : Fin n ≃ Fin n) (_ : Finset (Fin n)) (_ : Finset (Fin n)), True :=
  ⟨3, Equiv.refl (Fin 3), {1}, {0}, trivial⟩

theorem lexIncLT_iff_lexKey_gt_of_card_eq_nonvacuous :
    ∃ (n : ℕ) (_ : Fin n ≃ Fin n) (s : Finset (Fin n)) (t : Finset (Fin n))
      (_ : s.card = t.card), True :=
  ⟨3, Equiv.refl (Fin 3), {0}, {1}, rfl, trivial⟩

theorem lexIncLT_insert_iff_nonvacuous :
    ∃ (n : ℕ) (_ : Fin n ≃ Fin n) (s : Finset (Fin n))
      (x₁ : Fin n) (x₂ : Fin n) (_ : x₁ ∉ s) (_ : x₂ ∉ s), True :=
  ⟨3, Equiv.refl (Fin 3), ∅, 0, 1, Finset.notMem_empty _, Finset.notMem_empty _, trivial⟩

theorem lexWordLT_insert_iff_nonvacuous :
    ∃ (n : ℕ) (_ : Fin n ≃ Fin n) (s : Finset (Fin n))
      (x₁ : Fin n) (x₂ : Fin n) (_ : x₁ ∉ s) (_ : x₂ ∉ s), True :=
  ⟨3, Equiv.refl (Fin 3), ∅, 0, 1, Finset.notMem_empty _, Finset.notMem_empty _, trivial⟩

theorem lexLT_iff_modeKey_lt_nonvacuous :
    ∃ (n : ℕ) (P : FinPoset (Fin n)) (_ : LexMode) (_ : Fin n ≃ Fin n)
      (I : OrderIdeal P) (J : OrderIdeal P) (_ : I.rank = J.rank), True :=
  ⟨4, f111Fence, .mode1, Equiv.refl (Fin 4),
    sanityEmptyIdeal f111Fence, sanityEmptyIdeal f111Fence, rfl, trivial⟩

theorem isLinearExtension_iff_lt_nonvacuous :
    ∃ (n : ℕ) (_ : FinPoset (Fin n)) (_ : Fin n ≃ Fin n), True :=
  ⟨4, f111Fence, Equiv.refl (Fin 4), trivial⟩

theorem isLinearExtension_fence_iff_nonvacuous :
    ∃ (α : List ℕ) (_ : Fin (α.sum + 1) ≃ Fin (α.sum + 1)), True :=
  ⟨[1, 1, 1], Equiv.refl (Fin 4), trivial⟩

/-! ## Complete Affirmative and Negative Definition Calibration Tests -/

def sanityChainF111 : SaturatedChain f111Fence where
  elems := [sanityEmptyIdeal f111Fence, sanitySingZeroF111]
  nonempty := by decide
  isChain := ⟨sanity_covers_pos, trivial⟩

def sanityChainF111Single : SaturatedChain f111Fence where
  elems := [sanityEmptyIdeal f111Fence]
  nonempty := by decide
  isChain := trivial

def sanityChainF111Top : SaturatedChain f111Fence where
  elems := [sanitySingZeroF111]
  nonempty := by decide
  isChain := trivial

def sanityVPartialOrder : PartialOrder (Fin 3) where
  le := fun x y => x = y ∨ x = 0
  lt := fun x y => (x = y ∨ x = 0) ∧ ¬(y = x ∨ y = 0)
  le_refl := fun _ => Or.inl rfl
  le_trans := fun _ _ _ h1 h2 => by
    rcases h1 with rfl | rfl
    · exact h2
    · exact Or.inr rfl
  le_antisymm := fun _ _ h1 h2 => by
    rcases h1 with rfl | rfl
    · rfl
    · rcases h2 with rfl | h0
      · rfl
      · exact h0.symm
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

def sanityVPoset : FinPoset (Fin 3) where
  order := sanityVPartialOrder
  decLe := fun x y => if h : x = y ∨ x = 0 then isTrue h else isFalse h
  decLt := fun x y => if h : (x = y ∨ x = 0) ∧ ¬(y = x ∨ y = 0) then isTrue h else isFalse h

def sanityVIdeal0 : OrderIdeal sanityVPoset where
  carrier := {0}
  isLower := by
    intro x y hy hxy
    rcases hxy with rfl | rfl
    · exact hy
    · simp

def sanityVIdeal01 : OrderIdeal sanityVPoset where
  carrier := {0, 1}
  isLower := by
    intro x y hy hxy
    rcases hxy with rfl | rfl
    · exact hy
    · simp

def sanityVIdeal02 : OrderIdeal sanityVPoset where
  carrier := {0, 2}
  isLower := by
    intro x y hy hxy
    rcases hxy with rfl | rfl
    · exact hy
    · simp

theorem sanity_neg_finPoset :
    (fencePoset [1, 1, 1] : FinPoset (Fin 4)) ≠ fencePoset [2, 1] := by
  intro h
  have h1 : (fencePoset [2, 1]).le 1 2 := (fenceLe_iff_fenceLeBool [2, 1] 1 2).mpr rfl
  rw [← h] at h1
  have h2 := (fenceLe_iff_fenceLeBool [1, 1, 1] 1 2).mp h1
  revert h2; decide

theorem sanity_pos_fencePartialOrder :
    (fencePartialOrder [1, 1, 1]).le 0 1 :=
  sanity_fenceLe_pos

theorem sanity_neg_fencePartialOrder :
    ¬(fencePartialOrder [1, 1, 1]).le 1 0 :=
  sanity_fenceLe_neg

theorem sanity_neg_finPoset_le :
    ¬FinPoset.le f111Fence 1 0 :=
  sanity_fenceLe_neg

theorem sanity_pos_finPoset_lt :
    FinPoset.lt f111Fence 0 1 :=
  ⟨sanity_fenceLe_pos, sanity_fenceLe_neg⟩

theorem sanity_neg_finPoset_lt :
    ¬FinPoset.lt f111Fence 1 0 :=
  fun h => sanity_fenceLe_neg h.1

theorem sanity_pos_fenceEdgeDirsAux :
    fenceEdgeDirsAux [1, 1] true = [true, false] := rfl

theorem sanity_neg_fenceEdgeDirsAux :
    fenceEdgeDirsAux [1, 1] true ≠ [false, true] := by decide

theorem sanity_neg_orderIdeal_ne :
    (sanityEmptyIdeal f111Fence : OrderIdeal f111Fence) ≠ sanitySingZeroF111 := by
  intro h
  have hc := congrArg OrderIdeal.carrier h
  revert hc; decide

theorem sanity_neg_orderIdeal_rank :
    OrderIdeal.rank (sanityEmptyIdeal f111Fence) ≠ 1 := by decide

theorem sanity_neg_rankCount :
    rankCount f111Fence 0 ≠ 2 := by
  rw [rankCount_f111 0 (by omega)]
  decide

theorem sanity_pos_isAdjacentRel :
    IsAdjacentRel (· < · : ℕ → ℕ → Prop) [0, 1, 2] :=
  ⟨by omega, by omega, trivial⟩

theorem sanity_neg_isAdjacentRel :
    ¬IsAdjacentRel (· < · : ℕ → ℕ → Prop) [1, 0] :=
  fun h => by have := h.1; omega

theorem sanity_pos_saturatedChain :
    (sanityChainF111 : SaturatedChain f111Fence).elems.length = 2 := rfl

theorem sanity_neg_saturatedChain :
    (sanityChainF111 : SaturatedChain f111Fence) ≠ sanityChainF111Single := by
  intro h
  have hl := congrArg (fun c => c.elems.length) h
  revert hl; decide

theorem sanity_pos_saturatedChain_bot :
    SaturatedChain.bot sanityChainF111 = sanityEmptyIdeal f111Fence := rfl

theorem sanity_neg_saturatedChain_bot :
    SaturatedChain.bot sanityChainF111 ≠ sanitySingZeroF111 :=
  sanity_neg_orderIdeal_ne

theorem sanity_pos_saturatedChain_top :
    SaturatedChain.top sanityChainF111 = sanitySingZeroF111 := rfl

theorem sanity_neg_saturatedChain_top :
    SaturatedChain.top sanityChainF111 ≠ sanityEmptyIdeal f111Fence :=
  sanity_neg_orderIdeal_ne.symm

theorem sanity_pos_saturatedChain_botRank :
    SaturatedChain.botRank sanityChainF111 = 0 := rfl

theorem sanity_neg_saturatedChain_botRank :
    SaturatedChain.botRank sanityChainF111 ≠ 1 := by decide

theorem sanity_pos_saturatedChain_topRank :
    SaturatedChain.topRank sanityChainF111 = 1 := rfl

theorem sanity_neg_saturatedChain_topRank :
    SaturatedChain.topRank sanityChainF111 ≠ 0 := by decide

theorem sanity_neg_chainDecomp :
    (lcd .mode1 headFence headWitnessLabeling : ChainDecomp headFence) ≠
      lcd .mode1 headFence headFirstExt := by
  intro h
  exact sanity_isSCD_headFirstExt_neg (h ▸ sanity_isSCD_headWitness_pos)

theorem sanity_pos_isTCD :
    IsTCD (lcd .mode1 headFence headWitnessLabeling) :=
  (headFence_equiv_cd_classes _).2.1.mpr sanity_isSCD_headWitness_pos

theorem sanity_neg_isTCD :
    ¬IsTCD (lcd .mode1 headFence headFirstExt) :=
  (headFence_refutation_mode1 headFirstExt headFirstExt_isLinearExtension).2.2.1

theorem sanity_pos_isNestedPair :
    IsNestedPair sanityChainF111 sanityChainF111Single :=
  Or.inl ⟨le_rfl, by decide⟩

theorem sanity_neg_isNestedPair :
    ¬IsNestedPair sanityChainF111Single sanityChainF111Top := by
  unfold IsNestedPair
  decide

theorem sanity_pos_incLabelSeq :
    incLabelSeq (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) = [0] := by
  simp [incLabelSeq]

theorem sanity_neg_incLabelSeq :
    incLabelSeq (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) ≠ [1] := by
  simp [incLabelSeq]

theorem sanity_pos_zeroOneWord :
    zeroOneWord (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) = [true, false, false] := by decide

theorem sanity_neg_zeroOneWord :
    zeroOneWord (Equiv.refl (Fin 3)) ({0} : Finset (Fin 3)) ≠ [false, false, false] := by decide

theorem sanity_pos_lexLT :
    lexLT .mode2 (Equiv.refl (Fin 4)) (sanityEmptyIdeal f111Fence) sanitySingZeroF111 := by
  unfold lexLT
  rw [lexWordLT_iff_lexKey_lt]
  decide

theorem sanity_neg_lexLT :
    ¬lexLT .mode2 (Equiv.refl (Fin 4)) sanitySingZeroF111 (sanityEmptyIdeal f111Fence) := by
  unfold lexLT
  rw [lexWordLT_iff_lexKey_lt]
  decide

theorem sanity_pos_pickLexMin :
    pickLexMin .mode1 (Equiv.refl (Fin 4)) {sanityEmptyIdeal f111Fence}
      (Finset.singleton_nonempty _) = sanityEmptyIdeal f111Fence :=
  Finset.mem_singleton.mp
    (pickLexMin_mem .mode1 (Equiv.refl (Fin 4)) {sanityEmptyIdeal f111Fence}
      (Finset.singleton_nonempty _))

theorem sanity_neg_pickLexMin :
    pickLexMin .mode1 (Equiv.refl (Fin 4)) {sanityEmptyIdeal f111Fence}
      (Finset.singleton_nonempty _) ≠ sanitySingZeroF111 := by
  rw [sanity_pos_pickLexMin]
  exact sanity_neg_orderIdeal_ne

theorem sanity_pos_extendChainFuel :
    extendChainFuel .mode1 f111Fence (Equiv.refl (Fin 4)) 0 (sanityEmptyIdeal f111Fence) ∅ =
      ([sanityEmptyIdeal f111Fence], ∅) := rfl

theorem sanity_neg_extendChainFuel :
    extendChainFuel .mode1 f111Fence (Equiv.refl (Fin 4)) 0 (sanityEmptyIdeal f111Fence) ∅ ≠
      ([], ∅) := by
  intro h
  have h1 := congrArg Prod.fst h
  simp [extendChainFuel] at h1

theorem sanity_pos_extendChain :
    (extendChain .mode1 f111Fence (Equiv.refl (Fin 4)) (sanityEmptyIdeal f111Fence) ∅).1.head? =
      some (sanityEmptyIdeal f111Fence) :=
  (extendChain_spec .mode1 f111Fence (Equiv.refl (Fin 4)) (sanityEmptyIdeal f111Fence) ∅
    (Finset.notMem_empty _)).2.1

theorem sanity_neg_extendChain :
    (extendChain .mode1 f111Fence (Equiv.refl (Fin 4)) (sanityEmptyIdeal f111Fence) ∅).1 ≠ [] :=
  (extendChain_spec .mode1 f111Fence (Equiv.refl (Fin 4)) (sanityEmptyIdeal f111Fence) ∅
    (Finset.notMem_empty _)).1

theorem sanity_pos_minRank :
    minRank ({sanityEmptyIdeal f111Fence} : Finset (OrderIdeal f111Fence))
      (Finset.singleton_nonempty _) = 0 := by
  simp [minRank, OrderIdeal.rank, sanityEmptyIdeal]

theorem sanity_neg_minRank :
    minRank ({sanityEmptyIdeal f111Fence} : Finset (OrderIdeal f111Fence))
      (Finset.singleton_nonempty _) ≠ 1 := by
  rw [sanity_pos_minRank]
  decide

theorem sanity_pos_lcdAuxFuel :
    lcdAuxFuel .mode1 f111Fence (Equiv.refl (Fin 4)) 0 ∅ = [] := rfl

theorem sanity_neg_lcdAuxFuel :
    (lcdAuxFuel .mode1 f111Fence (Equiv.refl (Fin 4)) 0 ∅).length ≠ 1 := by decide

theorem sanity_pos_lcdAux :
    lcdAux .mode1 f111Fence (Equiv.refl (Fin 4)) ∅ = [] := by
  have h := (lcdAux_spec .mode1 f111Fence (Equiv.refl (Fin 4)) ∅).2
  cases hcs : lcdAux .mode1 f111Fence (Equiv.refl (Fin 4)) ∅ with
  | nil => rfl
  | cons c cs =>
    exfalso
    have hmem := (h c.bot).mpr ⟨c, by simp [hcs], List.head_mem c.nonempty⟩
    exact Finset.notMem_empty _ hmem

theorem sanity_neg_lcdAux :
    lcdAux .mode1 f111Fence (Equiv.refl (Fin 4)) {sanityEmptyIdeal f111Fence} ≠ [] := by
  intro h
  have hmem := ((lcdAux_spec .mode1 f111Fence (Equiv.refl (Fin 4))
    {sanityEmptyIdeal f111Fence}).2 (sanityEmptyIdeal f111Fence)).mp (Finset.mem_singleton_self _)
  rw [h] at hmem
  rcases hmem with ⟨_, hnil, _⟩
  cases hnil

theorem sanity_pos_flipBT : flipBT .bcd = .tcd := rfl
theorem sanity_neg_flipBT : flipBT .bcd ≠ .bcd := by decide

theorem sanity_pos_kTheorem12GoalAux : kTheorem12GoalAux 1 [1] = .scd := rfl
theorem sanity_neg_kTheorem12GoalAux : kTheorem12GoalAux 1 [1] ≠ .bcd := by decide

theorem sanity_pos_kCompsAux : kCompsAux 2 2 = [[1, 1], [2]] := rfl
theorem sanity_neg_kCompsAux : kCompsAux 2 2 ≠ [] := by decide

theorem sanity_pos_satisfiesGoal :
    SatisfiesGoal .scd (lcd .mode1 headFence headWitnessLabeling) :=
  sanity_isSCD_headWitness_pos

theorem sanity_neg_satisfiesGoal :
    ¬SatisfiesGoal .scd (lcd .mode1 headFence headFirstExt) :=
  sanity_isSCD_headFirstExt_neg

theorem sanity_pos_hasGoalInterlacing :
    HasGoalInterlacing (fencePoset [1, 1, 1]) (kTheorem12Goal [1, 1, 1]) :=
  theorem12_interlacing_n2_11 [1, 1, 1] (by decide) (by decide) (by decide)

theorem sanity_neg_hasGoalInterlacing :
    ¬HasGoalInterlacing f3223Fence .scd :=
  sanity_hasSymmetricRanks_neg

theorem sanity_pos_hasBottomInterlacingRanks :
    HasBottomInterlacingRanks f3223Fence :=
  theorem12_interlacing_n2_11 [3, 2, 2, 3] (by decide) (by decide) (by decide)

theorem sanity_neg_hasBottomInterlacingRanks :
    ¬HasBottomInterlacingRanks sanityVPoset := by
  intro h
  have h1 : rankCount sanityVPoset 2 ≤ rankCount sanityVPoset 1 := by
    simpa using h.1 1 (by simp)
  have hne : sanityVIdeal01 ≠ sanityVIdeal02 := by
    intro heq
    have hmem : (1 : Fin 3) ∈ sanityVIdeal02.carrier :=
      heq ▸ (by simp [sanityVIdeal01])
    simp [sanityVIdeal02] at hmem
  have hsub : ({sanityVIdeal01, sanityVIdeal02} : Finset (OrderIdeal sanityVPoset)) ⊆
      Finset.univ.filter (fun I : OrderIdeal sanityVPoset => I.rank = 2) := by
    intro I hI
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ I, ?_⟩
    rcases Finset.mem_insert.mp hI with rfl | hI2
    · exact Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)
    · rw [Finset.mem_singleton.mp hI2]
      exact Finset.card_pair (by decide : (0 : Fin 3) ≠ 2)
  have hlt2 : 1 < rankCount sanityVPoset 2 := by
    unfold rankCount
    calc 1 < ({sanityVIdeal01, sanityVIdeal02} : Finset (OrderIdeal sanityVPoset)).card := by
          rw [Finset.card_pair hne]; omega
      _ ≤ (Finset.univ.filter (fun I : OrderIdeal sanityVPoset => I.rank = 2)).card :=
          Finset.card_le_card hsub
  have hle1 : rankCount sanityVPoset 1 ≤ 1 := by
    unfold rankCount
    calc (Finset.univ.filter (fun I : OrderIdeal sanityVPoset => I.rank = 1)).card
        ≤ ({sanityVIdeal0} : Finset (OrderIdeal sanityVPoset)).card := by
          apply Finset.card_le_card
          intro I hI
          have hcard : I.carrier.card = 1 := (Finset.mem_filter.mp hI).2
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
          have hx0 : (0 : Fin 3) ∈ I.carrier :=
            I.isLower (hx ▸ Finset.mem_singleton_self x) (Or.inr rfl)
          have hxeq : x = 0 := (Finset.mem_singleton.mp (hx ▸ hx0)).symm
          rw [Finset.mem_singleton]
          exact OrderIdeal.ext (hx.trans (by rw [hxeq]; rfl))
      _ = 1 := Finset.card_singleton sanityVIdeal0
  omega

theorem sanity_pos_hasTopInterlacingRanks :
    HasTopInterlacingRanks (fencePoset [1, 1, 2]) :=
  theorem12_interlacing_n2_11 [1, 1, 2] (by decide) (by decide) (by decide)

theorem sanity_neg_hasTopInterlacingRanks :
    ¬HasTopInterlacingRanks f3223Fence := by
  intro h
  have h1 := h.1 1 (by simp)
  have h1a : rankCount f3223Fence 1 = 3 := rankCount_f3223 1 (by omega)
  have h10a : rankCount f3223Fence 10 = 2 := rankCount_f3223 10 (by omega)
  have hcard : Fintype.card (Fin 11) - 1 = 10 := by simp
  rw [hcard, h1a, h10a] at h1
  omega

theorem sanity_pos_headAlpha : headAlpha = [2, 1, 1, 1, 1, 1, 2] := rfl
theorem sanity_neg_headAlpha : headAlpha ≠ [] := by decide

theorem sanity_pos_headRankSeq : headRankSeq.length = 11 := rfl
theorem sanity_neg_headRankSeq : headRankSeq ≠ [] := by decide

theorem sanity_pos_mkEquivFromLists :
    (mkEquivFromLists [(0 : Fin 2), 1] [(0 : Fin 2), 1] rfl rfl) 0 = 0 := rfl
theorem sanity_neg_mkEquivFromLists :
    (mkEquivFromLists [(0 : Fin 2), 1] [(0 : Fin 2), 1] rfl rfl) 0 ≠ 1 := by decide

theorem sanity_pos_headBestExt : headBestExt 0 = 0 := rfl
theorem sanity_neg_headBestExt : headBestExt 0 ≠ 1 := by decide

theorem sanity_pos_f3223Alpha : f3223Alpha = [3, 2, 2, 3] := rfl
theorem sanity_neg_f3223Alpha : f3223Alpha ≠ [] := by decide

theorem sanity_pos_f3223R3Labeling : f3223R3Labeling 0 = 0 := rfl
theorem sanity_neg_f3223R3Labeling : f3223R3Labeling 0 ≠ 1 := by decide

theorem sanity_pos_f111Alpha : f111Alpha = [1, 1, 1] := rfl
theorem sanity_neg_f111Alpha : f111Alpha ≠ [] := by decide

theorem sanity_pos_f241Alpha : f241Alpha = [2, 4, 1] := rfl
theorem sanity_neg_f241Alpha : f241Alpha ≠ [] := by decide

theorem sanity_neg_f241Fence : ¬f241Fence.le 1 0 := by
  intro h
  have hb := (fenceLe_iff_fenceLeBool f241Alpha 1 0).mp h
  revert hb; decide

theorem sanity_pos_esExt241 : esExt241 0 = 5 := rfl
theorem sanity_neg_esExt241 : esExt241 0 ≠ 0 := by decide

theorem sanity_pos_f311113Alpha : f311113Alpha = [3, 1, 1, 1, 1, 3] := rfl
theorem sanity_neg_f311113Alpha : f311113Alpha ≠ [] := by decide

theorem sanity_neg_f311113Fence : ¬f311113Fence.le 1 0 := by
  intro h
  have hb := (fenceLe_iff_fenceLeBool f311113Alpha 1 0).mp h
  revert hb; decide

theorem sanity_pos_allCompsN2_10 : allCompsN2_10.length = 511 := census_counts_n2_10.1
theorem sanity_neg_allCompsN2_10 : allCompsN2_10 ≠ [] := by
  intro h
  have hl := census_counts_n2_10.1
  rw [h] at hl
  cases hl

theorem sanity_pos_mode2FailsN10 : mode2FailsN10.length = 13 := rfl
theorem sanity_neg_mode2FailsN10 : mode2FailsN10 ≠ [] := by decide

theorem sanity_neg_mode1FailsN11 : mode1FailsN11 ≠ [] := by decide
theorem sanity_neg_mode2FailsN11 : mode2FailsN11 ≠ [] := by decide

theorem sanity_pos_headOffCenterCount :
    headOffCenterCount (lcd .mode1 headFence headFirstExt) = 4 :=
  headFirstExt_mode1_summary.2

theorem sanity_neg_headOffCenterCount :
    headOffCenterCount (lcd .mode1 headFence headFirstExt) ≠ 0 := by
  rw [sanity_pos_headOffCenterCount]
  decide

theorem sanity_pos_headFirstOffIs18 :
    headFirstOffIs18 (lcd .mode1 headFence headWitnessLabeling) = false := by
  unfold headFirstOffIs18
  have hnone : ((lcd .mode1 headFence headWitnessLabeling).chains.find?
      fun c => decide (c.botRank + c.topRank ≠ 10)) = none := by
    rw [List.find?_eq_none]
    intro c hc
    have hsum : c.botRank + c.topRank = 10 := by
      simpa using headWitness_mode1_scd_ncd.1 c hc
    simp [hsum]
  rw [hnone]

theorem sanity_neg_headFirstOffIs18 :
    headFirstOffIs18 (lcd .mode1 headFence headWitnessLabeling) ≠ true := by
  rw [sanity_pos_headFirstOffIs18]
  decide

theorem sanity_pos_headOffHistExpected : headOffHistExpected.length = 23 := rfl
theorem sanity_neg_headOffHistExpected : headOffHistExpected ≠ [] := by decide

theorem sanity_pos_headChainHistExpected : headChainHistExpected.length = 27 := rfl
theorem sanity_neg_headChainHistExpected : headChainHistExpected ≠ [] := by decide

end FenceLexCounterexample
