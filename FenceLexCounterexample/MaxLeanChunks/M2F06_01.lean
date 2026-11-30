module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F05_Agg -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F06_01` for `F(1, 3, 1, 3, 1)` (3961 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f06_leaf_00 : kCheckAllM2 10 .scd m2f06Descs m2f06ByRank2 9 10 0 [] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
