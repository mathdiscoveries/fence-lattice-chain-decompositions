module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F07_06 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F07_07` for `F(1, 2, 3, 2, 1)` (715 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f07_leaf_07 : kCheckAllM2 10 .scd m2f07Descs m2f07ByRank2 9 8 384 [(128, 0, 256), (256, 0, 0)] = true := by
  decide +kernel

theorem m2f07_leaf_08 : kCheckAllM2 10 .scd m2f07Descs m2f07ByRank2 9 8 768 [(512, 256, 0), (256, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
