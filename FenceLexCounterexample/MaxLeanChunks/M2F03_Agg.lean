module

public import FenceLexCounterexample.MaxLeanChunks.M2F03_01

/-!
# Aggregator `M2F03_Agg` for `F(1, 3, 1, 2, 1)` Mode-2 Refutation (1457 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f03AllM2 : kCheckAllM2 9 .tcd m2f03Descs m2f03ByRank2 8 9 0 [] = true := by
  exact m2f03_leaf_00

end FenceLexCounterexample.MaxLeanKernel
