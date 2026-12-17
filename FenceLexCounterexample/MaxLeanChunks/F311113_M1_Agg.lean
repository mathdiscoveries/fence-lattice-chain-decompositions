/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_01
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_02
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_03
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_04
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_05
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_06
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_07
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_08
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_09
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_10
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_11
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_12
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_13
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_14
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_15
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_16
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_17

/-!
# Aggregator `F311113_M1_Agg` for `F(3, 1, 1, 1, 1, 3)` Mode-1 Refutation (9696 half-exts)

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

theorem f311113AllM1Sym : kCheckAllM1Sym 11 .bcd f311113Descs f311113ByRank2 14 1024 11 0 1 [] = true := by
  rw [kCheckAllM1Sym_succ]
  refine all_step_sym f311113Descs 0 1024 _ fun d0 hd0 hc0 hsym0 => ?_
  simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd0
  rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply kCheckAllM1Sym_step_eq 0 1 (1, 0, 0) rfl
    rw [kCheckAllM1Sym_succ]
    refine all_step_sym f311113Descs 1 1024 _ fun d1 hd1 hc1 hsym1 => ?_
    simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 1 3 (2, 1, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f311113Descs 3 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 3 7 (4, 2, 0) rfl
        exact f311113M1_leaf_00
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 3 19 (16, 0, 0) rfl
        exact f311113M1_leaf_01
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 3 67 (64, 0, 0) rfl
        exact f311113M1_leaf_02
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 3 1027 (1024, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f311113M1_leaf_03
        apply add_pow2_congr <;> rfl
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 1 17 (16, 0, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f311113Descs 17 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 17 19 (2, 1, 0) rfl
        exact f311113M1_leaf_04
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 17 81 (64, 0, 0) rfl
        exact f311113M1_leaf_05
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 17 1041 (1024, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f311113M1_leaf_06
        apply add_pow2_congr <;> rfl
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 1 65 (64, 0, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f311113Descs 65 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 65 67 (2, 1, 0) rfl
        exact f311113M1_leaf_07
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 65 81 (16, 0, 0) rfl
        exact f311113M1_leaf_08
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 65 1089 (1024, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f311113M1_leaf_09
        apply add_pow2_congr <;> rfl
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 1 1025 (1024, 0, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f311113Descs 1025 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 1025 1027 (2, 1, 0) rfl
        apply kCheckAllM1Sym_close_u f311113M1_leaf_10
        apply add_pow2_congr
        · apply add_pow2_congr <;> rfl
        · rfl
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 1025 1041 (16, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f311113M1_leaf_11
        apply add_pow2_congr
        · apply add_pow2_congr <;> rfl
        · rfl
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 1025 1089 (64, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f311113M1_leaf_12
        apply add_pow2_congr
        · apply add_pow2_congr <;> rfl
        · rfl
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 1025 1537 (512, 0, 1024) rfl
        apply kCheckAllM1Sym_close_u f311113M1_leaf_13
        apply add_pow2_congr
        · apply add_pow2_congr <;> rfl
        · rfl
      · exact absurd hc2 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · apply kCheckAllM1Sym_step_eq 0 16 (16, 0, 0) rfl
    rw [kCheckAllM1Sym_succ]
    refine all_step_sym f311113Descs 16 1024 _ fun d1 hd1 hc1 hsym1 => ?_
    simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply kCheckAllM1Sym_step_eq 16 17 (1, 0, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f311113Descs 17 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 17 19 (2, 1, 0) rfl
        exact f311113M1_leaf_14
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 17 81 (64, 0, 0) rfl
        exact f311113M1_leaf_15
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 17 1041 (1024, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f311113M1_leaf_16
        apply add_pow2_congr <;> rfl
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 16 80 (64, 0, 0) rfl
      exact f311113M1_leaf_17
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hsym1 (by decide)
  · exact absurd hc0 (by decide)
  · apply kCheckAllM1Sym_step_eq 0 64 (64, 0, 0) rfl
    rw [kCheckAllM1Sym_succ]
    refine all_step_sym f311113Descs 64 1024 _ fun d1 hd1 hc1 hsym1 => ?_
    simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply kCheckAllM1Sym_step_eq 64 65 (1, 0, 0) rfl
      rw [kCheckAllM1Sym_succ]
      refine all_step_sym f311113Descs 65 1024 _ fun d2 hd2 hc2 hsym2 => ?_
      simp only [f311113Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 65 67 (2, 1, 0) rfl
        exact f311113M1_leaf_18
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 65 81 (16, 0, 0) rfl
        exact f311113M1_leaf_19
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · apply kCheckAllM1Sym_step_eq 65 1089 (1024, 0, 0) rfl
        apply kCheckAllM1Sym_close_u f311113M1_leaf_20
        apply add_pow2_congr <;> rfl
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · apply kCheckAllM1Sym_step_eq 64 80 (16, 0, 0) rfl
      exact f311113M1_leaf_21
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hsym1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hsym0 (by decide)

end FenceLexCounterexample.MaxLeanKernel
