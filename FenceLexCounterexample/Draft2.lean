/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.Basic
public import FenceLexCounterexample.LexChainDecomp
public import FenceLexCounterexample.PeelBCDAllAD
public import FenceLexCounterexample.HeadKernel
public import FenceLexCounterexample.HeadChunks
public import FenceLexCounterexample.HeadBridge
public import FenceLexCounterexample.HeadCounterexample
public import FenceLexCounterexample.MaxLeanHandExamples
public import FenceLexCounterexample.MaxLeanF3223
public import FenceLexCounterexample.MaxLeanCensusN10
public import FenceLexCounterexample.MaxLeanCensusN11Witnesses
public import FenceLexCounterexample.MaxLeanHeadDiag

/-! # Unified Draft 2 Target and Bundled Paper Claim Theorems -/

@[expose] public section

namespace FenceLexCounterexample

open MaxLeanKernel

/-- **Proposition 7 (Complete Mode-1 vs. Mode-2 Separation at `F(3, 2, 2, 3)`):**
Exact ideal count (`97`), exact linear-extension count (`12,000`), `0` Mode-1 BCDs across all
linear extensions, exact `598` Mode-2 BCDs, and explicit linear extension `f3223Mode2Labeling`
giving a `16`-chain Mode-2 nested BCD. -/
theorem paper_prop_f3223_sep :
    Fintype.card (OrderIdeal f3223Fence) = 97 ∧
    Fintype.card { L : Fin 11 ≃ Fin 11 // IsLinearExtension f3223Fence L } = 12000 ∧
    (∀ L : Fin 11 ≃ Fin 11, IsLinearExtension f3223Fence L → ¬ IsBCD (lcd .mode1 f3223Fence L)) ∧
    ((by
      classical
      exact Fintype.card { L : Fin 11 ≃ Fin 11 //
        IsLinearExtension f3223Fence L ∧ IsBCD (lcd .mode2 f3223Fence L) }) = 598) ∧
    IsLinearExtension f3223Fence f3223Mode2Labeling ∧
    IsBCD (lcd .mode2 f3223Fence f3223Mode2Labeling) ∧
    IsNCD (lcd .mode2 f3223Fence f3223Mode2Labeling) ∧
    (lcd .mode2 f3223Fence f3223Mode2Labeling).chains.length = 16 :=
  ⟨card_orderIdeal_f3223, card_linearExtension_f3223, f3223_refutation_mode1,
    f3223_mode2_bcd_count, f3223Mode2_isLinearExtension,
    f3223Mode2_bcd_ncd.1, f3223Mode2_bcd_ncd.2.1, f3223Mode2_bcd_ncd.2.2⟩

/-- **Proposition 8 (Pure-Kernel `n ≤ 10` Census, `16,451`-Extension Diagnostics, and `n = 11` Passing Lower Bounds / Failure Upper Bounds):**
Bundles all three numbered items of Proposition 8 into a single pure-kernel theorem. -/
theorem paper_prop_census_n10_diag :
    (allCompsN2_10.length = 511 ∧
     mode2FailsN10.length = 13 ∧
     (mode2FailsN10.filter fun α => decide (α.sum + 1 ≤ 7)).length = 0 ∧
     (mode2FailsN10.filter fun α => decide (α.sum + 1 = 8)).length = 1 ∧
     (mode2FailsN10.filter fun α => decide (α.sum + 1 = 9)).length = 2 ∧
     (mode2FailsN10.filter fun α => decide (α.sum + 1 = 10)).length = 10) ∧
    Fintype.card (OrderIdeal (fencePoset [1, 2, 1, 2, 1])) = 45 ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → 1 ≤ α.sum → α.sum ≤ 9 →
      ((∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L)) ↔
      α ≠ [2, 1, 1, 1, 1, 1, 2])) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → 1 ≤ α.sum → α.sum ≤ 9 →
      ((∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L)) ↔
      α ∉ mode2FailsN10)) ∧
    ((∀ L : Fin 10 ≃ Fin 10, IsLinearExtension headFence L →
        2 ≤ headOffCenterCount (lcd .mode1 headFence L)) ∧
     (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
        headOffCenterCount (lcd .mode1 headFence L.1) = 2).card = 22) ∧
    ((∀ j < 23,
        (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
          headOffCenterCount (lcd .mode1 headFence L.1) = j).card =
        headOffHistExpected.getD j 0) ∧
     (∀ j < 27,
        (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
          (lcd .mode1 headFence L.1).chains.length = j).card =
        headChainHistExpected.getD j 0) ∧
     (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
        headFirstOffIs18 (lcd .mode1 headFence L.1) = true).card = 7484) ∧
    ((kComps 10).length = 512 ∧
     mode1FailsN11.length = 13 ∧
     mode2FailsN11.length = 27) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → α.sum = 10 → α ∉ mode1FailsN11 →
      ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L)) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → α.sum = 10 → α ∉ mode2FailsN11 →
      ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L)) ∧
    Fintype.card (OrderIdeal f311113Fence) = 106 ∧
    Fintype.card { L : Fin 11 ≃ Fin 11 // IsLinearExtension f311113Fence L } = 19392 ∧
    (∀ L : Fin 11 ≃ Fin 11, IsLinearExtension f311113Fence L → ¬ IsBCD (lcd .mode1 f311113Fence L)) :=
  ⟨census_counts_n2_10, card_orderIdeal_f12121, census_mode1_n2_10, census_mode2_n2_10,
    headFence_mode1_at_least_two_off_center, headFence_mode1_diagnostics,
    census_counts_n11, census_mode1_n11_passing, census_mode2_n11_passing,
    card_orderIdeal_f311113, card_linearExtension_f311113, f311113_refutation_mode1⟩

/-- **Proposition 9 (Lean-Proved Passing Lower Bounds / Failure Upper Bounds and Named Refutations at `n = 11`):**
Pure-kernel Lean half of Proposition 9 (`lean_plus_cert`): `499` verified Mode-1 passing
compositions (passing lower bound `≥ 499`, equivalently `≤ 13` failures), `485` verified Mode-2
passing compositions (passing lower bound `≥ 485`, equivalently `≤ 27` failures), and the two named
Mode-1 refutations `F(3, 2, 2, 3)` and `F(3, 1, 1, 1, 1, 3)`. The remaining `11` unnamed Mode-1 and
`27` Mode-2 failures in the externally reported exact census are not replayed in this package. -/
theorem paper_prop_census_n11_partial :
    ((kComps 10).length = 512 ∧
     mode1FailsN11.length = 13 ∧
     mode2FailsN11.length = 27) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → α.sum = 10 → α ∉ mode1FailsN11 →
      ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L)) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → α.sum = 10 → α ∉ mode2FailsN11 →
      ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L)) ∧
    (∀ L : Fin 11 ≃ Fin 11, IsLinearExtension f3223Fence L → ¬ IsBCD (lcd .mode1 f3223Fence L)) ∧
    (∀ L : Fin 11 ≃ Fin 11, IsLinearExtension f311113Fence L → ¬ IsBCD (lcd .mode1 f311113Fence L)) :=
  ⟨census_counts_n11, census_mode1_n11_passing, census_mode2_n11_passing,
    f3223_refutation_mode1, f311113_refutation_mode1⟩

end FenceLexCounterexample
