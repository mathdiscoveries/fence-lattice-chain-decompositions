module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F09_03 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F09_04` for `F(1, 1, 1, 3, 1, 1, 1)` (1792 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f09_leaf_04 : kCheckAllM2 10 .scd m2f09Descs m2f09ByRank2 11 8 96 [(32, 0, 64), (64, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
