module

public import FenceLexCounterexample.MaxLeanChunks.M2F02_01

/-!
# Aggregator `M2F02_Agg` for `F(1, 2, 1, 3, 1)` Mode-2 Refutation (1457 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f02AllM2 : kCheckAllM2 9 .bcd m2f02Descs m2f02ByRank2 12 9 0 [] = true := by
  exact m2f02_leaf_00

end FenceLexCounterexample.MaxLeanKernel
