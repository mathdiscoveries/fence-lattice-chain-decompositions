/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadBridge
public import FenceLexCounterexample.HeadChunks

/-!
# Headline Pure-Kernel Refutations at `headFence = F(2, 1, 1, 1, 1, 1, 2)` (`R20-3-1` & `ERRATA.md`)

Assembles the exhaustive 28-chunk pure-kernel verification (`HeadChunks`) with the soundness
bridge (`HeadBridge`) to conclude unconditionally that across all `16,451` linear extensions of
`F(2, 1, 1, 1, 1, 1, 2)`, BOTH Mode 1 (Elizalde–Sagan printed reading, refuting Conjecture 4.6 /
Question 4.6) AND Mode 2 (genuine 0/1-word reading, per `ERRATA.md` #1 & #3) fail to yield an
SCD, BCD, TCD, or NCD.
-/

@[expose] public section

namespace FenceLexCounterexample

/-- **Headline Pure-Kernel Refutation of Elizalde–Sagan Conjecture/Question 4.6 (Mode 1,
Elizalde–Sagan Printed Increasing-Sequence Reading):**
Across all `16,451` linear extensions of `headFence = F(2, 1, 1, 1, 1, 1, 2)`, the Mode-1
lexicographic chain decomposition fails to be an SCD, BCD, TCD, or NCD. -/
theorem headFence_refutation_mode1 (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    ¬ IsSCD (lcd .mode1 headFence L) ∧ ¬ IsBCD (lcd .mode1 headFence L) ∧
    ¬ IsTCD (lcd .mode1 headFence L) ∧ ¬ IsNCD (lcd .mode1 headFence L) :=
  refutation_mode1_of_checkAllM1 HeadKernel.headAllM1 L hL

/-- **Headline Pure-Kernel Refutation under Mode 2 (Genuine 0/1-Word Reading, per `ERRATA.md` #1 & #3):**
Across all `16,451` linear extensions of `headFence = F(2, 1, 1, 1, 1, 1, 2)`, the Mode-2
lexicographic chain decomposition ALSO fails to be an SCD, BCD, TCD, or NCD. -/
theorem headFence_refutation_mode2 (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    ¬ IsSCD (lcd .mode2 headFence L) ∧ ¬ IsBCD (lcd .mode2 headFence L) ∧
    ¬ IsTCD (lcd .mode2 headFence L) ∧ ¬ IsNCD (lcd .mode2 headFence L) :=
  refutation_mode2_of_checkAllM2 HeadKernel.headAllM2 L hL

end FenceLexCounterexample
