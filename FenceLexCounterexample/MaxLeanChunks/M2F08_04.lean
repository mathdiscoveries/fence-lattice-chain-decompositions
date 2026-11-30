module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F08_03 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F08_04` for `F(2, 2, 1, 2, 2)` (1616 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f08_leaf_04 : kCheckAllM2 10 .scd m2f08Descs m2f08ByRank2 14 8 192 [(64, 0, 128), (128, 0, 0)] = true := by
  decide +kernel

theorem m2f08_leaf_05 : kCheckAllM2 10 .scd m2f08Descs m2f08ByRank2 14 8 384 [(256, 128, 0), (128, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
