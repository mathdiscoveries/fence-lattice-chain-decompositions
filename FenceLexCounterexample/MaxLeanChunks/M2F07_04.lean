module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F07_03 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F07_04` for `F(1, 2, 3, 2, 1)` (1680 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f07_leaf_04 : kCheckAllM2 10 .scd m2f07Descs m2f07ByRank2 9 8 264 [(256, 0, 0), (8, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
