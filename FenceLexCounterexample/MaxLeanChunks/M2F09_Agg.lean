/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanChunks.M2F09_01
public import FenceLexCounterexample.MaxLeanChunks.M2F09_02
public import FenceLexCounterexample.MaxLeanChunks.M2F09_03
public import FenceLexCounterexample.MaxLeanChunks.M2F09_04
public import FenceLexCounterexample.MaxLeanChunks.M2F09_05
public import FenceLexCounterexample.MaxLeanChunks.M2F09_06
public import FenceLexCounterexample.MaxLeanChunks.M2F09_07

/-!
# Aggregator `M2F09_Agg` for `F(1, 1, 1, 3, 1, 1, 1)` Mode-2 Refutation (13991 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f09AllM2 : kCheckAllM2 10 .scd m2f09Descs m2f09ByRank2 11 10 0 [] = true := by
  rw [kCheckAllM2_succ]
  refine all_step_descs m2f09Descs 0 _ fun d0 hd0 hc0 => ?_
  simp only [m2f09Descs, List.mem_cons, List.not_mem_nil, or_false] at hd0
  rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m2f09_leaf_00
  · exact absurd hc0 (by decide)
  · exact m2f09_leaf_01
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f09Descs 64 _ fun d1 hd1 hc1 => ?_
    simp only [m2f09Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f09_leaf_02
    · exact absurd hc1 (by decide)
    · exact m2f09_leaf_03
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f09_leaf_04
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f09_leaf_05
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f09Descs 256 _ fun d1 hd1 hc1 => ?_
    simp only [m2f09Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f09_leaf_06
    · exact absurd hc1 (by decide)
    · exact m2f09_leaf_07
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f09_leaf_08
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f09_leaf_09
  · exact absurd hc0 (by decide)

end FenceLexCounterexample.MaxLeanKernel
