module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_06 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_07` (336 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_09 : kDiagHeadM1Aux 7 131 (1 + Nat.pow 2 1 + Nat.pow 2 129 + Nat.pow 2 131) [(2, 1, 0), (128, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 336, offHist := [0, 0, 0, 2, 4, 8, 8, 17, 15, 24, 38, 40, 48, 47, 40, 16, 15, 7, 6, 0, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 78, 113, 75, 25, 9, 0, 0], first18 := 149 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
