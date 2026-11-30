module

public import FenceLexCounterexample.MaxLeanChunks.M2F01_01

/-!
# Aggregator `M2F01_Agg` for `F(1, 2, 1, 2, 1)` Mode-2 Refutation (589 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f01AllM2 : kCheckAllM2 8 .scd m2f01Descs m2f01ByRank2 8 8 0 [] = true := by
  exact m2f01_leaf_00

end FenceLexCounterexample.MaxLeanKernel
