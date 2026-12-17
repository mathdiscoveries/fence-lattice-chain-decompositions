/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanChunks.M2F10_01
public import FenceLexCounterexample.MaxLeanChunks.M2F10_02
public import FenceLexCounterexample.MaxLeanChunks.M2F10_03
public import FenceLexCounterexample.MaxLeanChunks.M2F10_04
public import FenceLexCounterexample.MaxLeanChunks.M2F10_05
public import FenceLexCounterexample.MaxLeanChunks.M2F10_06
public import FenceLexCounterexample.MaxLeanChunks.M2F10_07
public import FenceLexCounterexample.MaxLeanChunks.M2F10_08
public import FenceLexCounterexample.MaxLeanChunks.M2F10_09
public import FenceLexCounterexample.MaxLeanChunks.M2F10_10
public import FenceLexCounterexample.MaxLeanChunks.M2F10_11
public import FenceLexCounterexample.MaxLeanChunks.M2F10_12
public import FenceLexCounterexample.MaxLeanChunks.M2F10_13
public import FenceLexCounterexample.MaxLeanChunks.M2F10_14
public import FenceLexCounterexample.MaxLeanChunks.M2F10_15
public import FenceLexCounterexample.MaxLeanChunks.M2F10_16
public import FenceLexCounterexample.MaxLeanChunks.M2F10_17

/-!
# Aggregator `M2F10_Agg` for `F(1, 1, 1, 2, 1, 2, 1)` Mode-2 Refutation (20681 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f10AllM2 : kCheckAllM2 10 .bcd m2f10Descs m2f10ByRank2 19 10 0 [] = true := by
  rw [kCheckAllM2_succ]
  refine all_step_descs m2f10Descs 0 _ fun d0 hd0 hc0 => ?_
  simp only [m2f10Descs, List.mem_cons, List.not_mem_nil, or_false] at hd0
  rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f10Descs 1 _ fun d1 hd1 hc1 => ?_
    simp only [m2f10Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_00
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_01
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_02
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f10Descs 4 _ fun d1 hd1 hc1 => ?_
    simp only [m2f10Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f10_leaf_03
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_04
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_05
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f10Descs 32 _ fun d1 hd1 hc1 => ?_
    simp only [m2f10Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f10_leaf_06
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_07
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_08
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · rw [kCheckAllM2_succ]
      refine all_step_descs m2f10Descs 288 _ fun d2 hd2 hc2 => ?_
      simp only [m2f10Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact m2f10_leaf_09
      · exact absurd hc2 (by decide)
      · exact m2f10_leaf_10
      · exact absurd hc2 (by decide)
      · exact m2f10_leaf_11
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact m2f10_leaf_12
      · exact absurd hc2 (by decide)
      · exact m2f10_leaf_13
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f10Descs 256 _ fun d1 hd1 hc1 => ?_
    simp only [m2f10Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f10_leaf_14
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_15
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · rw [kCheckAllM2_succ]
      refine all_step_descs m2f10Descs 288 _ fun d2 hd2 hc2 => ?_
      simp only [m2f10Descs, List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact m2f10_leaf_16
      · exact absurd hc2 (by decide)
      · exact m2f10_leaf_17
      · exact absurd hc2 (by decide)
      · exact m2f10_leaf_18
      · exact absurd hc2 (by decide)
      · exact absurd hc2 (by decide)
      · exact m2f10_leaf_19
      · exact absurd hc2 (by decide)
      · exact m2f10_leaf_20
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_21
    · exact absurd hc1 (by decide)
    · exact m2f10_leaf_22
  · exact absurd hc0 (by decide)

end FenceLexCounterexample.MaxLeanKernel
