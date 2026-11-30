module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F07_01 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F07_02` for `F(1, 2, 3, 2, 1)` (1456 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f07_leaf_01 : kCheckAllM2 10 .scd m2f07Descs m2f07ByRank2 9 8 9 [(1, 0, 0), (8, 0, 0)] = true := by
  decide +kernel

theorem m2f07_leaf_02 : kCheckAllM2 10 .scd m2f07Descs m2f07ByRank2 9 8 12 [(4, 0, 8), (8, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
