module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F01_Agg -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F02_01` for `F(1, 2, 1, 3, 1)` (1457 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f02_leaf_00 : kCheckAllM2 9 .bcd m2f02Descs m2f02ByRank2 12 9 0 [] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
