/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanChunks.M2F12_01
public import FenceLexCounterexample.MaxLeanChunks.M2F12_02
public import FenceLexCounterexample.MaxLeanChunks.M2F12_03
public import FenceLexCounterexample.MaxLeanChunks.M2F12_04
public import FenceLexCounterexample.MaxLeanChunks.M2F12_05
public import FenceLexCounterexample.MaxLeanChunks.M2F12_06
public import FenceLexCounterexample.MaxLeanChunks.M2F12_07
public import FenceLexCounterexample.MaxLeanChunks.M2F12_08
public import FenceLexCounterexample.MaxLeanChunks.M2F12_09

/-!
# Aggregator `M2F12_Agg` for `F(1, 2, 1, 1, 1, 2, 1)` Mode-2 Refutation (22121 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f12AllM2 : kCheckAllM2 10 .scd m2f12Descs m2f12ByRank2 13 10 0 [] = true := by
  rw [kCheckAllM2_succ]
  refine all_step_descs m2f12Descs 0 _ fun d0 hd0 hc0 => ?_
  simp only [m2f12Descs, List.mem_cons, List.not_mem_nil, or_false] at hd0
  rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m2f12_leaf_00
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f12Descs 8 _ fun d1 hd1 hc1 => ?_
    simp only [m2f12Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f12_leaf_01
    · exact absurd hc1 (by decide)
    · exact m2f12_leaf_02
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f12_leaf_03
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f12_leaf_04
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f12Descs 32 _ fun d1 hd1 hc1 => ?_
    simp only [m2f12Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f12_leaf_05
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f12_leaf_06
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f12_leaf_07
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f12Descs 256 _ fun d1 hd1 hc1 => ?_
    simp only [m2f12Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f12_leaf_08
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f12_leaf_09
    · exact absurd hc1 (by decide)
    · exact m2f12_leaf_10
    · exact absurd hc1 (by decide)
    · exact m2f12_leaf_11
    · exact absurd hc1 (by decide)
    · exact m2f12_leaf_12
  · exact absurd hc0 (by decide)

end FenceLexCounterexample.MaxLeanKernel
