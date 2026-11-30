module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F07_Agg -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F08_01` for `F(2, 2, 1, 2, 2)` (2107 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f08_leaf_00 : kCheckAllM2 10 .scd m2f08Descs m2f08ByRank2 14 9 1 [(1, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
