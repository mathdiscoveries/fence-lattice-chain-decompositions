module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F04_Agg -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F05_01` for `F(1, 4, 1, 2, 1)` (3079 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f05_leaf_00 : kCheckAllM2 10 .tcd m2f05Descs m2f05ByRank2 8 10 0 [] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
