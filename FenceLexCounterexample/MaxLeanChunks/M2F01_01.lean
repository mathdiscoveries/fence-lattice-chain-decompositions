module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.Interlacing -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F01_01` for `F(1, 2, 1, 2, 1)` (589 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f01_leaf_00 : kCheckAllM2 8 .scd m2f01Descs m2f01ByRank2 8 8 0 [] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
