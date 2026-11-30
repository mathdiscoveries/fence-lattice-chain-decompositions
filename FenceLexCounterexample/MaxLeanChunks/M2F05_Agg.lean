module

public import FenceLexCounterexample.MaxLeanChunks.M2F05_01

/-!
# Aggregator `M2F05_Agg` for `F(1, 4, 1, 2, 1)` Mode-2 Refutation (3079 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f05AllM2 : kCheckAllM2 10 .tcd m2f05Descs m2f05ByRank2 8 10 0 [] = true := by
  exact m2f05_leaf_00

end FenceLexCounterexample.MaxLeanKernel
