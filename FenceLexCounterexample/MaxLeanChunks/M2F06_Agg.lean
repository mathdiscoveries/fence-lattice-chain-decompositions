module

public import FenceLexCounterexample.MaxLeanChunks.M2F06_01

/-!
# Aggregator `M2F06_Agg` for `F(1, 3, 1, 3, 1)` Mode-2 Refutation (3961 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f06AllM2 : kCheckAllM2 10 .scd m2f06Descs m2f06ByRank2 9 10 0 [] = true := by
  exact m2f06_leaf_00

end FenceLexCounterexample.MaxLeanKernel
