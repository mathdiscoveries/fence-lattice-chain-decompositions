/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanChunks.M2F08_01
public import FenceLexCounterexample.MaxLeanChunks.M2F08_02
public import FenceLexCounterexample.MaxLeanChunks.M2F08_03
public import FenceLexCounterexample.MaxLeanChunks.M2F08_04

/-!
# Aggregator `M2F08_Agg` for `F(2, 2, 1, 2, 2)` Mode-2 Refutation (8371 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f08AllM2 : kCheckAllM2 10 .scd m2f08Descs m2f08ByRank2 14 10 0 [] = true := by
  rw [kCheckAllM2_succ]
  refine all_step_descs m2f08Descs 0 _ fun d0 hd0 hc0 => ?_
  simp only [m2f08Descs, List.mem_cons, List.not_mem_nil, or_false] at hd0
  rcases hd0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m2f08_leaf_00
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · exact m2f08_leaf_01
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)
  · rw [kCheckAllM2_succ]
    refine all_step_descs m2f08Descs 128 _ fun d1 hd1 hc1 => ?_
    simp only [m2f08Descs, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2f08_leaf_02
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
    · exact m2f08_leaf_03
    · exact absurd hc1 (by decide)
    · exact m2f08_leaf_04
    · exact absurd hc1 (by decide)
    · exact m2f08_leaf_05
    · exact absurd hc1 (by decide)
  · exact absurd hc0 (by decide)
  · exact absurd hc0 (by decide)

end FenceLexCounterexample.MaxLeanKernel
