/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanBridge
public import FenceLexCounterexample.HeadCounterexample
public import FenceLexCounterexample.MaxLeanChunks.WitM1N10_01
public import FenceLexCounterexample.MaxLeanChunks.WitM1N10_02
public import FenceLexCounterexample.MaxLeanChunks.WitM1N10_03
public import FenceLexCounterexample.MaxLeanChunks.WitM1N10_04
public import FenceLexCounterexample.MaxLeanChunks.WitM1N10_05
public import FenceLexCounterexample.MaxLeanChunks.WitM2N10_01
public import FenceLexCounterexample.MaxLeanChunks.WitM2N10_02
public import FenceLexCounterexample.MaxLeanChunks.WitM2N10_03
public import FenceLexCounterexample.MaxLeanChunks.WitM2N10_04
public import FenceLexCounterexample.MaxLeanChunks.WitM2N10_05
public import FenceLexCounterexample.MaxLeanChunks.M2F01_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F02_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F03_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F04_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F05_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F06_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F07_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F08_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F09_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F10_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F11_Agg
public import FenceLexCounterexample.MaxLeanChunks.M2F12_Agg
import FenceLexCounterexample.MaxLeanF3223 -- serialize CI lake build RAM

/-!
# Complete Pure-Kernel Exhaustive Census Through `n = 10` (All `511` Compositions)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Formally proves Proposition 8(1)–(2) (and Table 2) for ALL `511` compositions with `2 ≤ n ≤ 10`
(`1 ≤ α.sum ≤ 9`) in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only):
- **Mode 1 (`census_mode1_n2_10`):** `F(2, 1, 1, 1, 1, 1, 2)` is the UNIQUE failing fence among
  all `511` compositions with `2 ≤ n ≤ 10` (`510` passing witnesses + `headFence_refutation_mode1`).
- **Mode 2 (`census_mode2_n2_10`):** Exactly `13` fences fail among all `511` compositions with
  `2 ≤ n ≤ 10` (`0` for `n ≤ 7`, `1` at `n = 8` (`(1,2,1,2,1)`, `45` ideals), `2` at `n = 9`,
  `10` at `n = 10`), proved by `498` passing witnesses + `headFence_refutation_mode2` + `12`
  exhaustive pure-kernel Mode-2 refutations totaling `107,837` additional linear extensions.
-/

@[expose] public section

namespace FenceLexCounterexample

open HeadKernel MaxLeanKernel

/-! ## Section 1: Exact `n ≤ 10` Composition Census Definitions & Failure Counts -/

/-- All `511` compositions with `2 ≤ n ≤ 10` (`1 ≤ α.sum ≤ 9`). -/
def allCompsN2_10 : List (List ℕ) :=
  ((List.range 9).map (· + 1)).flatMap kComps

/-- Exact list of the `13` Mode-2 failing compositions with `2 ≤ n ≤ 10`. -/
def mode2FailsN10 : List (List ℕ) :=
  [ [1, 2, 1, 2, 1],
    [1, 2, 1, 3, 1],
    [1, 3, 1, 2, 1],
    [1, 2, 1, 4, 1],
    [1, 4, 1, 2, 1],
    [1, 3, 1, 3, 1],
    [1, 2, 3, 2, 1],
    [2, 2, 1, 2, 2],
    [1, 1, 1, 3, 1, 1, 1],
    [1, 1, 1, 2, 1, 2, 1],
    [1, 2, 1, 2, 1, 1, 1],
    [1, 2, 1, 1, 1, 2, 1],
    [2, 1, 1, 1, 1, 1, 2] ]

/-- Total count of compositions with `2 ≤ n ≤ 10` is `511`, and Mode-2 failures break down as
`0` (`n ≤ 7`), `1` (`n = 8`), `2` (`n = 9`), `10` (`n = 10`), total `13`. -/
theorem census_counts_n2_10 :
    allCompsN2_10.length = 511 ∧
    mode2FailsN10.length = 13 ∧
    (mode2FailsN10.filter fun α => decide (α.sum + 1 ≤ 7)).length = 0 ∧
    (mode2FailsN10.filter fun α => decide (α.sum + 1 = 8)).length = 1 ∧
    (mode2FailsN10.filter fun α => decide (α.sum + 1 = 9)).length = 2 ∧
    (mode2FailsN10.filter fun α => decide (α.sum + 1 = 10)).length = 10 := by
  decide +kernel

/-- Table 2 fact: the unique `n = 8` Mode-2 failure `F(1, 2, 1, 2, 1)` has exactly `45` ideals. -/
theorem card_orderIdeal_f12121 : Fintype.card (OrderIdeal (fencePoset [1, 2, 1, 2, 1])) = 45 := by
  rw [card_orderIdeal_eq_kGenIdeals [1, 2, 1, 2, 1]]
  decide +kernel

private theorem mem_allCompsN2_10 {α : List ℕ} (hpos : ∀ a ∈ α, 1 ≤ a)
    (hge : 1 ≤ α.sum) (hle : α.sum ≤ 9) : α ∈ allCompsN2_10 := by
  unfold allCompsN2_10
  rw [List.mem_flatMap]
  refine ⟨α.sum, ?_, (mem_kComps_iff α.sum α).mpr ⟨hpos, rfl⟩⟩
  rw [List.mem_map]
  exact ⟨α.sum - 1, List.mem_range.mpr (by omega), by omega⟩

/-! ## Section 2: Complete Pure-Kernel Mode-1 Census (`2 ≤ n ≤ 10`, All `511` Compositions) -/

private def allWitM1N10 : List (List ℕ × List ℕ) :=
  WitM1N10_01_entries ++ WitM1N10_02_entries ++ WitM1N10_03_entries ++
  WitM1N10_04_entries ++ WitM1N10_05_entries

private theorem allWitM1N10_covers :
    allCompsN2_10.all (fun α => decide (α = [2, 1, 1, 1, 1, 1, 2]) ||
      (allWitM1N10.map Prod.fst).contains α) = true := by
  decide +kernel

private theorem allWitM1N10_sound :
    ∀ p ∈ allWitM1N10, ∃ L : Fin (p.1.sum + 1) ≃ Fin (p.1.sum + 1),
      IsLinearExtension (fencePoset p.1) L ∧
      SatisfiesGoal (kTheorem12Goal p.1) (lcd .mode1 (fencePoset p.1) L) := by
  intro p hp
  simp only [allWitM1N10, List.mem_append] at hp
  rcases hp with (((h1 | h2) | h3) | h4) | h5
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N10_01_ok p h1
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N10_02_ok p h2
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N10_03_ok p h3
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N10_04_ok p h4
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N10_05_ok p h5

/-- **Proposition 8(1) (`n ≤ 10`, Pure Kernel):** Across all `511` compositions with `2 ≤ n ≤ 10`,
`F(α)` admits a Mode-1 linear extension achieving its Theorem 1.2 chain-decomposition target
if and only if `α ≠ [2, 1, 1, 1, 1, 1, 2]`. -/
theorem census_mode1_n2_10 (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a)
    (hge : 1 ≤ α.sum) (hle : α.sum ≤ 9) :
    (∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L)) ↔
    α ≠ [2, 1, 1, 1, 1, 1, 2] := by
  constructor
  · rintro ⟨L, hL, hgood⟩ rfl
    exact (headFence_refutation_mode1 L hL).1 hgood
  · intro hne
    have hcov := List.all_eq_true.mp allWitM1N10_covers α (mem_allCompsN2_10 hpos hge hle)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.mem_map] at hcov
    rcases hcov with rfl | ⟨p, hp, rfl⟩
    · exact absurd rfl hne
    · exact allWitM1N10_sound p hp

/-! ## Section 3: Individual Pure-Kernel Refutations for the `12` Remaining Mode-2 `n ≤ 10` Failures -/

private theorem m2_refute_helper (α : List ℕ) (g : CDGoal) (descs : List ElemDesc)
    (byRank2 : List (List ℕ)) (fuel : ℕ)
    (hg : kTheorem12Goal α = g)
    (hd : descs = kFenceDescs α)
    (hb : byRank2 = (kByRank α).drop 2)
    (hall : kCheckAllM2 (α.sum + 1) g descs byRank2 fuel (α.sum + 1) 0 [] = true)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) (hL : IsLinearExtension (fencePoset α) L) :
    ¬ SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L) := by
  rw [hg]
  rw [hd, hb] at hall
  exact refutation_mode2_of_kCheckAllM2 α g ((kByRank α).drop 2) fuel
    (kByRank_drop2_exact α) hall L hL

theorem m2f01_refutation_mode2 (L : Fin 8 ≃ Fin 8)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 2, 1]) L) :=
  m2_refute_helper [1, 2, 1, 2, 1] .scd m2f01Descs m2f01ByRank2 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f01AllM2 L hL

theorem m2f02_refutation_mode2 (L : Fin 9 ≃ Fin 9)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 3, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 3, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 3, 1]) L) :=
  m2_refute_helper [1, 2, 1, 3, 1] .bcd m2f02Descs m2f02ByRank2 12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f02AllM2 L hL

theorem m2f03_refutation_mode2 (L : Fin 9 ≃ Fin 9)
    (hL : IsLinearExtension (fencePoset [1, 3, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 3, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 3, 1, 2, 1]) L) :=
  m2_refute_helper [1, 3, 1, 2, 1] .tcd m2f03Descs m2f03ByRank2 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f03AllM2 L hL

theorem m2f04_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 4, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 4, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 4, 1]) L) :=
  m2_refute_helper [1, 2, 1, 4, 1] .bcd m2f04Descs m2f04ByRank2 12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f04AllM2 L hL

theorem m2f05_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 4, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 4, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 4, 1, 2, 1]) L) :=
  m2_refute_helper [1, 4, 1, 2, 1] .tcd m2f05Descs m2f05ByRank2 8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f05AllM2 L hL

theorem m2f06_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 3, 1, 3, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 3, 1, 3, 1]) (lcd .mode2 (fencePoset [1, 3, 1, 3, 1]) L) :=
  m2_refute_helper [1, 3, 1, 3, 1] .scd m2f06Descs m2f06ByRank2 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f06AllM2 L hL

theorem m2f07_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 2, 3, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 3, 2, 1]) (lcd .mode2 (fencePoset [1, 2, 3, 2, 1]) L) :=
  m2_refute_helper [1, 2, 3, 2, 1] .scd m2f07Descs m2f07ByRank2 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f07AllM2 L hL

theorem m2f08_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [2, 2, 1, 2, 2]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [2, 2, 1, 2, 2]) (lcd .mode2 (fencePoset [2, 2, 1, 2, 2]) L) :=
  m2_refute_helper [2, 2, 1, 2, 2] .scd m2f08Descs m2f08ByRank2 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f08AllM2 L hL

theorem m2f09_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 1, 1, 3, 1, 1, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 1, 1, 3, 1, 1, 1]) (lcd .mode2 (fencePoset [1, 1, 1, 3, 1, 1, 1]) L) :=
  m2_refute_helper [1, 1, 1, 3, 1, 1, 1] .scd m2f09Descs m2f09ByRank2 11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f09AllM2 L hL

theorem m2f10_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 1, 1, 2, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 1, 1, 2, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 1, 1, 2, 1, 2, 1]) L) :=
  m2_refute_helper [1, 1, 1, 2, 1, 2, 1] .bcd m2f10Descs m2f10ByRank2 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f10AllM2 L hL

theorem m2f11_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 2, 1, 1, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 2, 1, 1, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 2, 1, 1, 1]) L) :=
  m2_refute_helper [1, 2, 1, 2, 1, 1, 1] .tcd m2f11Descs m2f11ByRank2 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f11AllM2 L hL

theorem m2f12_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 1, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 1, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 1, 1, 2, 1]) L) :=
  m2_refute_helper [1, 2, 1, 1, 1, 2, 1] .scd m2f12Descs m2f12ByRank2 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) m2f12AllM2 L hL

/-! ## Section 4: Complete Pure-Kernel Mode-2 Census (`2 ≤ n ≤ 10`, All `511` Compositions) -/

private def allWitM2N10 : List (List ℕ × List ℕ) :=
  WitM2N10_01_entries ++ WitM2N10_02_entries ++ WitM2N10_03_entries ++
  WitM2N10_04_entries ++ WitM2N10_05_entries

private theorem allWitM2N10_covers :
    allCompsN2_10.all (fun α => mode2FailsN10.contains α ||
      (allWitM2N10.map Prod.fst).contains α) = true := by
  decide +kernel

private theorem allWitM2N10_sound :
    ∀ p ∈ allWitM2N10, ∃ L : Fin (p.1.sum + 1) ≃ Fin (p.1.sum + 1),
      IsLinearExtension (fencePoset p.1) L ∧
      SatisfiesGoal (kTheorem12Goal p.1) (lcd .mode2 (fencePoset p.1) L) := by
  intro p hp
  simp only [allWitM2N10, List.mem_append] at hp
  rcases hp with (((h1 | h2) | h3) | h4) | h5
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N10_01_ok p h1
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N10_02_ok p h2
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N10_03_ok p h3
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N10_04_ok p h4
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N10_05_ok p h5

/-- **Proposition 8(2) (`n ≤ 10`, Pure Kernel):** Across all `511` compositions with `2 ≤ n ≤ 10`,
`F(α)` admits a Mode-2 linear extension achieving its Theorem 1.2 chain-decomposition target
if and only if `α ∉ mode2FailsN10` (exact `13`-element failure classification). -/
theorem census_mode2_n2_10 (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a)
    (hge : 1 ≤ α.sum) (hle : α.sum ≤ 9) :
    (∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L)) ↔
    α ∉ mode2FailsN10 := by
  constructor
  · rintro ⟨L, hL, hgood⟩ hmem
    simp only [mode2FailsN10, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f01_refutation_mode2 L hL hgood
    · exact m2f02_refutation_mode2 L hL hgood
    · exact m2f03_refutation_mode2 L hL hgood
    · exact m2f04_refutation_mode2 L hL hgood
    · exact m2f05_refutation_mode2 L hL hgood
    · exact m2f06_refutation_mode2 L hL hgood
    · exact m2f07_refutation_mode2 L hL hgood
    · exact m2f08_refutation_mode2 L hL hgood
    · exact m2f09_refutation_mode2 L hL hgood
    · exact m2f10_refutation_mode2 L hL hgood
    · exact m2f11_refutation_mode2 L hL hgood
    · exact m2f12_refutation_mode2 L hL hgood
    · exact (headFence_refutation_mode2 L hL).1 hgood
  · intro hnot
    have hcov := List.all_eq_true.mp allWitM2N10_covers α (mem_allCompsN2_10 hpos hge hle)
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hcov
    rcases hcov with hmem | ⟨p, hp, rfl⟩
    · exact absurd hmem hnot
    · exact allWitM2N10_sound p hp

end FenceLexCounterexample
