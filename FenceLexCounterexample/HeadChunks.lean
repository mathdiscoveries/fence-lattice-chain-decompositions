/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadChunks.M1_01
public import FenceLexCounterexample.HeadChunks.M1_02
public import FenceLexCounterexample.HeadChunks.M1_03
public import FenceLexCounterexample.HeadChunks.M1_04
public import FenceLexCounterexample.HeadChunks.M1_05
public import FenceLexCounterexample.HeadChunks.M1_06
public import FenceLexCounterexample.HeadChunks.M1_07
public import FenceLexCounterexample.HeadChunks.M1_08
public import FenceLexCounterexample.HeadChunks.M1_09
public import FenceLexCounterexample.HeadChunks.M1_10
public import FenceLexCounterexample.HeadChunks.M1_11
public import FenceLexCounterexample.HeadChunks.M1_12
public import FenceLexCounterexample.HeadChunks.M1_13
public import FenceLexCounterexample.HeadChunks.M1_14
public import FenceLexCounterexample.HeadChunks.M2_01
public import FenceLexCounterexample.HeadChunks.M2_02
public import FenceLexCounterexample.HeadChunks.M2_03
public import FenceLexCounterexample.HeadChunks.M2_04
public import FenceLexCounterexample.HeadChunks.M2_05
public import FenceLexCounterexample.HeadChunks.M2_06
public import FenceLexCounterexample.HeadChunks.M2_07
public import FenceLexCounterexample.HeadChunks.M2_08
public import FenceLexCounterexample.HeadChunks.M2_09
public import FenceLexCounterexample.HeadChunks.M2_10
public import FenceLexCounterexample.HeadChunks.M2_11
public import FenceLexCounterexample.HeadChunks.M2_12
public import FenceLexCounterexample.HeadChunks.M2_13
public import FenceLexCounterexample.HeadChunks.M2_14

/-!
# Combined Exhaustive Pure-Kernel Refutation of `headFence` (All 16,451 Linear Extensions)

Assembles the 14 Mode-1 and 14 Mode-2 pure-kernel length-2 prefix chunks into
`headAllM1 : checkAllM1 10 0 1 [] = true` and `headAllM2 : checkAllM2 10 0 [] = true`.
-/

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

private theorem checkAllM1_succ (rem placed prefUsed : Nat) (revPref : List ElemDesc) :
    checkAllM1 (rem + 1) placed prefUsed revPref =
      headDescs.all fun d =>
        if canAddDesc placed d then
          checkAllM1 rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref)
        else true := rfl

private theorem checkAllM2_succ (rem placed : Nat) (revPref : List ElemDesc) :
    checkAllM2 (rem + 1) placed revPref =
      headDescs.all fun d =>
        if canAddDesc placed d then
          checkAllM2 rem (placed + d.1) (d :: revPref)
        else true := rfl

private theorem all_step (f : ElemDesc → Bool) (placed : Nat)
    (h : ∀ d ∈ headDescs, canAddDesc placed d = true → f d = true) :
    (headDescs.all fun d => if canAddDesc placed d then f d else true) = true := by
  rw [List.all_eq_true]
  intro d hd
  cases hc : canAddDesc placed d
  · rfl
  · exact h d hd hc

private theorem natPow_add_eq (a b c : Nat) : Nat.pow a (b + c) = Nat.pow a b * Nat.pow a c := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.pow, Nat.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, Nat.pow, Nat.pow, ih]
    change (Nat.pow a b * Nat.pow a k) * a = Nat.pow a b * (Nat.pow a k * a)
    exact Nat.mul_assoc _ _ _

private theorem step2_m1_desc (d0 d1 : ElemDesc) (m u : Nat)
    (hm : d0.1 + d1.1 = m) (hu : 1 + Nat.pow 2 d0.1 + Nat.pow 2 d0.1 * Nat.pow 2 d1.1 = u)
    (h : checkAllM1 8 m u [d1, d0] = true) :
    checkAllM1 8 (0 + d0.1 + d1.1) (1 + Nat.pow 2 (0 + d0.1) + Nat.pow 2 (0 + d0.1 + d1.1)) [d1, d0] = true := by
  rw [Nat.zero_add d0.1, natPow_add_eq 2 d0.1 d1.1, hu, hm]
  exact h

/-- Exhaustive pure-kernel Mode-1 SCD refutation across all 16,451 linear extensions of `headFence`. -/
theorem headAllM1 : checkAllM1 10 0 1 [] = true := by
  rw [checkAllM1_succ]
  refine all_step _ 0 fun d0 hd0 hc0 => ?_
  simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd0
  rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [checkAllM1_succ]
    refine all_step _ 1 fun d1 hd1 hc1 => ?_
    simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hc1 (by decide)
    · exact headChunkM1_01
    · exact absurd hc1 (by decide)
    · exact headChunkM1_02
    · exact absurd hc1 (by decide)
    · exact headChunkM1_03
    · exact absurd hc1 (by decide)
    · exact headChunkM1_04
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · rw [checkAllM1_succ]
    refine all_step _ 8 fun d1 hd1 hc1 => ?_
    simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact headChunkM1_05
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact headChunkM1_06
    · exact absurd hc1 (by decide)
    · exact headChunkM1_07
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · rw [checkAllM1_succ]
    refine all_step _ 32 fun d1 hd1 hc1 => ?_
    simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact headChunkM1_08
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact headChunkM1_09
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact headChunkM1_10
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · rw [checkAllM1_succ]
    refine all_step _ 128 fun d1 hd1 hc1 => ?_
    simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact headChunkM1_11
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact headChunkM1_12
    · exact absurd hc1 (by decide)
    · exact headChunkM1_13
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact step2_m1_desc (128, 0, 0) (256, 128, 0) 384 _ rfl (by decide) headChunkM1_14
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)

/-- Exhaustive pure-kernel Mode-2 SCD refutation across all 16,451 linear extensions of `headFence`. -/
theorem headAllM2 : checkAllM2 10 0 [] = true := by
  rw [checkAllM2_succ]
  refine all_step _ 0 fun d0 hd0 hc0 => ?_
  simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd0
  rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [checkAllM2_succ]
    refine all_step _ 1 fun d1 hd1 hc1 => ?_
    simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hc1 (by decide)
    · exact headChunkM2_01
    · exact absurd hc1 (by decide)
    · exact headChunkM2_02
    · exact absurd hc1 (by decide)
    · exact headChunkM2_03
    · exact absurd hc1 (by decide)
    · exact headChunkM2_04
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · rw [checkAllM2_succ]
    refine all_step _ 8 fun d1 hd1 hc1 => ?_
    simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact headChunkM2_05
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact headChunkM2_06
    · exact absurd hc1 (by decide)
    · exact headChunkM2_07
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · rw [checkAllM2_succ]
    refine all_step _ 32 fun d1 hd1 hc1 => ?_
    simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact headChunkM2_08
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact headChunkM2_09
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact headChunkM2_10
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · rw [checkAllM2_succ]
    refine all_step _ 128 fun d1 hd1 hc1 => ?_
    simp only [headDescs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact headChunkM2_11
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact headChunkM2_12
    · exact absurd hc1 (by decide)
    · exact headChunkM2_13
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact headChunkM2_14
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)

end FenceLexCounterexample.HeadKernel
