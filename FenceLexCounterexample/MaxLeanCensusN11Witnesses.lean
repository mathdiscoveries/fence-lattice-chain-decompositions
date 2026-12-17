/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanBridge
public import FenceLexCounterexample.MaxLeanF3223
public import FenceLexCounterexample.MaxLeanChunks.WitM1N11_01
public import FenceLexCounterexample.MaxLeanChunks.WitM1N11_02
public import FenceLexCounterexample.MaxLeanChunks.WitM1N11_03
public import FenceLexCounterexample.MaxLeanChunks.WitM1N11_04
public import FenceLexCounterexample.MaxLeanChunks.WitM1N11_05
public import FenceLexCounterexample.MaxLeanChunks.WitM1N11_06
public import FenceLexCounterexample.MaxLeanChunks.WitM1N11_07
public import FenceLexCounterexample.MaxLeanChunks.WitM1N11_08
public import FenceLexCounterexample.MaxLeanChunks.WitM2N11_01
public import FenceLexCounterexample.MaxLeanChunks.WitM2N11_02
public import FenceLexCounterexample.MaxLeanChunks.WitM2N11_03
public import FenceLexCounterexample.MaxLeanChunks.WitM2N11_04
public import FenceLexCounterexample.MaxLeanChunks.WitM2N11_05
public import FenceLexCounterexample.MaxLeanChunks.WitM2N11_06
public import FenceLexCounterexample.MaxLeanChunks.WitM2N11_07
public import FenceLexCounterexample.MaxLeanChunks.WitM2N11_08
import FenceLexCounterexample.MaxLeanCensusN10 -- serialize CI lake build RAM

/-!
# Pure-Kernel `n = 11` Positive Census Witnesses (`499` Mode 1 + `485` Mode 2)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Certifies in pure-kernel Lean 4 passing witnesses at `n = 11` (`512` total compositions),
establishing passing lower bounds of at least `499` Mode-1 and at least `485` Mode-2 passing
compositions (equivalently failure upper bounds of at most `13` Mode-1 and at most `27` Mode-2
failures):
- `census_mode1_n11_passing`: every one of the `499` compositions outside the `13`-element list
  `mode1FailsN11` has a Mode-1 linear extension achieving `kTheorem12Goal α` (giving the pure-kernel
  passing lower bound `≥ 499` and failure upper bound `≤ 13` at `n = 11`, while `MaxLeanF3223`
  proves the two named Mode-1 failures `F(3, 2, 2, 3)` and `F(3, 1, 1, 1, 1, 3)`).
- `census_mode2_n11_passing`: every one of the `485` compositions outside the `27`-element list
  `mode2FailsN11` has a Mode-2 linear extension achieving `kTheorem12Goal α` (giving the pure-kernel
  passing lower bound `≥ 485` and failure upper bound `≤ 27` at `n = 11`).

The remaining `11` unnamed Mode-1 `n = 11` failures (`1,366,344` extensions after even-palindromic
symmetry) and `27` Mode-2 `n = 11` failures (`1,671,251` extensions) from the externally reported
exact census total `3,037,595` linear extensions across lattices of up to `209` ideals
(`external_compute_scale`) and are not replayed inside this Lean package.
-/

@[expose] public section

namespace FenceLexCounterexample

open HeadKernel MaxLeanKernel

/-- The `13` Mode-1 candidate failing compositions at `n = 11` (`α.sum = 10`) from the externally
reported exact census; `F(3, 2, 2, 3)` and `F(3, 1, 1, 1, 1, 3)` are proved in Lean (`MaxLeanF3223`),
while the remaining `11` unnamed refutations are external C/Python census counts. -/
def mode1FailsN11 : List (List ℕ) :=
  [ [1, 1, 1, 1, 1, 2, 1, 1, 1],
    [1, 1, 1, 2, 1, 1, 1, 1, 1],
    [1, 1, 1, 2, 2, 2, 1],
    [1, 1, 2, 1, 1, 1, 1, 1, 1],
    [1, 1, 2, 3, 1, 1, 1],
    [1, 1, 3, 3, 2],
    [1, 2, 1, 1, 1, 1, 2, 1],
    [1, 2, 1, 1, 2, 2, 1],
    [1, 2, 1, 3, 1, 1, 1],
    [1, 2, 2, 1, 1, 2, 1],
    [1, 2, 2, 2, 1, 1, 1],
    [3, 1, 1, 1, 1, 3],
    [3, 2, 2, 3] ]

/-- The `27` Mode-2 candidate failing compositions at `n = 11` (`α.sum = 10`) from the externally
reported exact census (external C/Python census counts not replayed inside this Lean package). -/
def mode2FailsN11 : List (List ℕ) :=
  [ [1, 1, 1, 2, 1, 1, 1, 1, 1],
    [1, 1, 1, 2, 1, 3, 1],
    [1, 1, 1, 2, 3, 1, 1],
    [1, 1, 1, 3, 1, 2, 1],
    [1, 1, 1, 3, 2, 1, 1],
    [1, 1, 1, 4, 1, 1, 1],
    [1, 2, 1, 1, 1, 3, 1],
    [1, 2, 1, 1, 2, 2, 1],
    [1, 2, 1, 2, 1, 1, 2],
    [1, 2, 1, 2, 1, 2, 1],
    [1, 2, 1, 3, 1, 1, 1],
    [1, 2, 1, 5, 1],
    [1, 2, 2, 1, 1, 2, 1],
    [1, 2, 3, 1, 1, 1, 1],
    [1, 2, 3, 3, 1],
    [1, 2, 4, 2, 1],
    [1, 3, 1, 1, 1, 2, 1],
    [1, 3, 1, 2, 1, 1, 1],
    [1, 3, 1, 4, 1],
    [1, 3, 3, 2, 1],
    [1, 4, 1, 3, 1],
    [1, 5, 1, 2, 1],
    [2, 1, 1, 2, 1, 1, 2],
    [2, 2, 1, 1, 1, 1, 2],
    [2, 2, 1, 2, 1, 1, 1],
    [2, 2, 1, 3, 2],
    [2, 3, 1, 2, 2] ]

theorem census_counts_n11 :
    (kComps 10).length = 512 ∧
    mode1FailsN11.length = 13 ∧
    mode2FailsN11.length = 27 := by
  decide +kernel

private def allWitM1N11 : List (List ℕ × List ℕ) :=
  WitM1N11_01_entries ++ WitM1N11_02_entries ++ WitM1N11_03_entries ++ WitM1N11_04_entries ++
  WitM1N11_05_entries ++ WitM1N11_06_entries ++ WitM1N11_07_entries ++ WitM1N11_08_entries

private def allWitM2N11 : List (List ℕ × List ℕ) :=
  WitM2N11_01_entries ++ WitM2N11_02_entries ++ WitM2N11_03_entries ++ WitM2N11_04_entries ++
  WitM2N11_05_entries ++ WitM2N11_06_entries ++ WitM2N11_07_entries ++ WitM2N11_08_entries

private theorem allWitM1N11_covers :
    (kComps 10).all (fun α => mode1FailsN11.contains α ||
      (allWitM1N11.map Prod.fst).contains α) = true := by
  decide +kernel

private theorem allWitM2N11_covers :
    (kComps 10).all (fun α => mode2FailsN11.contains α ||
      (allWitM2N11.map Prod.fst).contains α) = true := by
  decide +kernel

private theorem allWitM1N11_sound :
    ∀ p ∈ allWitM1N11, ∃ L : Fin (p.1.sum + 1) ≃ Fin (p.1.sum + 1),
      IsLinearExtension (fencePoset p.1) L ∧
      SatisfiesGoal (kTheorem12Goal p.1) (lcd .mode1 (fencePoset p.1) L) := by
  intro p hp
  simp only [allWitM1N11, List.mem_append] at hp
  rcases hp with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N11_01_ok p h1
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N11_02_ok p h2
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N11_03_ok p h3
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N11_04_ok p h4
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N11_05_ok p h5
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N11_06_ok p h6
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N11_07_ok p h7
  · exact kCheckWitnessBatch_sound .mode1 _ WitM1N11_08_ok p h8

private theorem allWitM2N11_sound :
    ∀ p ∈ allWitM2N11, ∃ L : Fin (p.1.sum + 1) ≃ Fin (p.1.sum + 1),
      IsLinearExtension (fencePoset p.1) L ∧
      SatisfiesGoal (kTheorem12Goal p.1) (lcd .mode2 (fencePoset p.1) L) := by
  intro p hp
  simp only [allWitM2N11, List.mem_append] at hp
  rcases hp with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N11_01_ok p h1
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N11_02_ok p h2
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N11_03_ok p h3
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N11_04_ok p h4
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N11_05_ok p h5
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N11_06_ok p h6
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N11_07_ok p h7
  · exact kCheckWitnessBatch_sound .mode2 _ WitM2N11_08_ok p h8

/-- **Proposition 8(1) (`n = 11` Passing Lower Bound / Failure Upper Bound, Pure Kernel):**
Every one of the `499` compositions at `n = 11` outside `mode1FailsN11` admits a Mode-1 linear
extension achieving `kTheorem12Goal α` (passing lower bound `≥ 499`, equivalently `≤ 13` failures). -/
theorem census_mode1_n11_passing (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a) (hsum : α.sum = 10)
    (hnot : α ∉ mode1FailsN11) :
    ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L) := by
  have hmem : α ∈ kComps 10 := (mem_kComps_iff 10 α).mpr ⟨hpos, hsum⟩
  have hcov := List.all_eq_true.mp allWitM1N11_covers α hmem
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hcov
  rcases hcov with hf | ⟨p, hp, rfl⟩
  · exact absurd hf hnot
  · exact allWitM1N11_sound p hp

/-- **Proposition 8(2) (`n = 11` Passing Lower Bound / Failure Upper Bound, Pure Kernel):**
Every one of the `485` compositions at `n = 11` outside `mode2FailsN11` admits a Mode-2 linear
extension achieving `kTheorem12Goal α` (passing lower bound `≥ 485`, equivalently `≤ 27` failures). -/
theorem census_mode2_n11_passing (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a) (hsum : α.sum = 10)
    (hnot : α ∉ mode2FailsN11) :
    ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L) := by
  have hmem : α ∈ kComps 10 := (mem_kComps_iff 10 α).mpr ⟨hpos, hsum⟩
  have hcov := List.all_eq_true.mp allWitM2N11_covers α hmem
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hcov
  rcases hcov with hf | ⟨p, hp, rfl⟩
  · exact absurd hf hnot
  · exact allWitM2N11_sound p hp

end FenceLexCounterexample
