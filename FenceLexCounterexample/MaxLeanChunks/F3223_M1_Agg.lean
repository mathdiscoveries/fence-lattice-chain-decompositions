/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_01
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_02
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_03
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_04
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_05
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_06
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_07
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_08
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_09
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_10
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_11
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_12

/-!
# Aggregator `F3223_M1_Agg` for `F(3, 2, 2, 3)` Mode-1 Refutation (6000 half-exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

private theorem add_pow2_congr {a1 a2 e1 e2 : Nat} (ha : a1 = a2) (he : e1 = e2) :
    a1 + Nat.pow 2 e1 = a2 + Nat.pow 2 e2 := by
  rw [ha, he]

private theorem kCheckAllM1Sym_close_u {n fuel lastPow rem placed u1 u2 : Nat} {g : CDGoal}
    {descs : List ElemDesc} {byRank2 : List (List Nat)} {revPref : List ElemDesc}
    (h : kCheckAllM1Sym n g descs byRank2 fuel lastPow rem placed u2 revPref = true)
    (hu : u1 = u2) :
    kCheckAllM1Sym n g descs byRank2 fuel lastPow rem placed u1 revPref = true := by
  rw [hu]
  exact h

private theorem kCheckAllM1Sym_step_eq (placed m' : Nat) (d : ElemDesc)
    {n fuel lastPow rem prefUsed : Nat} {g : CDGoal}
    {descs : List ElemDesc} {byRank2 : List (List Nat)}
    {revPref : List ElemDesc}
    (hm : placed + d.1 = m')
    (h : kCheckAllM1Sym n g descs byRank2 fuel lastPow rem m' (prefUsed + Nat.pow 2 m') (d :: revPref) = true) :
    kCheckAllM1Sym n g descs byRank2 fuel lastPow rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) = true := by
  rw [hm]
  exact h

theorem f3223AllM1Sym : kCheckAllM1Sym 11 .bcd f3223Descs f3223ByRank2 14 1024 11 0 1 [] = true := by
  rw [kCheckAllM1Sym_succ]
  refine all_step_sym f3223Descs 0 1024 _ fun d0 hd0 hc0 hsym0 => ?_
  simp only [f3223Descs, List.mem_cons, List.not_mem_nil, or_false] at hd0
  rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply kCheckAllM1Sym_step_eq 0 1 (1, 0, 0) rfl
    rw [kCheckAllM1Sym_succ]
    refine all_step_sym f3223Descs 1 1024 _ fun d1 hd1 hc1 hsym1 => ?_
    simp only [f3223Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 1 3 (2, 1, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f3223Descs 3 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f3223Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 3 7 (4, 2, 0) rfl
        exact f3223M1_leaf_00
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 3 35 (32, 0, 0) rfl
        exact f3223M1_leaf_01
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 3 1027 (1024, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f3223M1_leaf_02
        apply add_pow2_congr <;> rfl
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 1 33 (32, 0, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f3223Descs 33 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f3223Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 33 35 (2, 1, 0) rfl
        exact f3223M1_leaf_03
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 33 49 (16, 0, 32) rfl
        exact f3223M1_leaf_04
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 33 97 (64, 32, 0) rfl
        exact f3223M1_leaf_05
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 33 1057 (1024, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f3223M1_leaf_06
        apply add_pow2_congr <;> rfl
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 1 1025 (1024, 0, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f3223Descs 1025 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f3223Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 1025 1027 (2, 1, 0) rfl
        apply kCheckAllM1Sym_close_u f3223M1_leaf_07
        apply add_pow2_congr
        · apply add_pow2_congr <;> rfl
        · rfl
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 1025 1057 (32, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f3223M1_leaf_08
        apply add_pow2_congr
        · apply add_pow2_congr <;> rfl
        · rfl
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 1025 1537 (512, 0, 1024) rfl
        apply kCheckAllM1Sym_close_u f3223M1_leaf_09
        apply add_pow2_congr
        · apply add_pow2_congr <;> rfl
        · rfl
      · exact absurd hc2 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · apply kCheckAllM1Sym_step_eq 0 32 (32, 0, 0) rfl
    rw [kCheckAllM1Sym_succ]
    refine all_step_sym f3223Descs 32 1024 _ fun d1 hd1 hc1 hsym1 => ?_
    simp only [f3223Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply kCheckAllM1Sym_step_eq 32 33 (1, 0, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f3223Descs 33 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f3223Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 33 35 (2, 1, 0) rfl
        exact f3223M1_leaf_10
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 33 49 (16, 0, 32) rfl
        exact f3223M1_leaf_11
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 33 97 (64, 32, 0) rfl
        exact f3223M1_leaf_12
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 33 1057 (1024, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f3223M1_leaf_13
        apply add_pow2_congr <;> rfl
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 32 48 (16, 0, 32) rfl
      exact f3223M1_leaf_14
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 32 96 (64, 32, 0) rfl
      exact f3223M1_leaf_15
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hsym1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hsym0 (by decide)

end FenceLexCounterexample.MaxLeanKernel
