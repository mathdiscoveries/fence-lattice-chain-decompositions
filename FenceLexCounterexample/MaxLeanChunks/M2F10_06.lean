module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F10_05 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F10_06` for `F(1, 1, 1, 2, 1, 2, 1)` (1512 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f10_leaf_05 : kCheckAllM2 10 .bcd m2f10Descs m2f10ByRank2 19 8 260 [(256, 0, 0), (4, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
