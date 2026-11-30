module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F10_Agg -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F11_01` for `F(1, 2, 1, 2, 1, 1, 1)` (2780 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f11_leaf_00 : kCheckAllM2 10 .tcd m2f11Descs m2f11ByRank2 10 9 1 [(1, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
