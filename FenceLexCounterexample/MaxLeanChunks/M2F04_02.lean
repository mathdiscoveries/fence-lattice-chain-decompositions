module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F04_01 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F04_02` for `F(1, 2, 1, 4, 1)` (1555 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f04_leaf_03 : kCheckAllM2 10 .bcd m2f04Descs m2f04ByRank2 12 8 264 [(8, 0, 0), (256, 0, 0)] = true := by
  decide +kernel

theorem m2f04_leaf_04 : kCheckAllM2 10 .bcd m2f04Descs m2f04ByRank2 12 8 384 [(128, 0, 256), (256, 0, 0)] = true := by
  decide +kernel

theorem m2f04_leaf_05 : kCheckAllM2 10 .bcd m2f04Descs m2f04ByRank2 12 8 768 [(512, 256, 0), (256, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
