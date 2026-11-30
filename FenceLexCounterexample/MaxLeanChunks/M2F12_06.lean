module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F12_05 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F12_06` for `F(1, 2, 1, 1, 1, 2, 1)` (3088 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f12_leaf_07 : kCheckAllM2 10 .scd m2f12Descs m2f12ByRank2 13 8 288 [(256, 0, 0), (32, 0, 0)] = true := by
  decide +kernel

theorem m2f12_leaf_08 : kCheckAllM2 10 .scd m2f12Descs m2f12ByRank2 13 8 257 [(1, 0, 0), (256, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
