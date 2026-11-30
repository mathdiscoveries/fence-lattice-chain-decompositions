module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_31 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_32` (378 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_42 : kDiagHeadM1Aux 7 416 (1 + Nat.pow 2 128 + Nat.pow 2 160 + Nat.pow 2 416) [(256, 128, 0), (32, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 378, offHist := [0, 0, 1, 0, 1, 1, 5, 1, 14, 22, 43, 35, 53, 48, 45, 49, 35, 14, 7, 4, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 76, 117, 90, 65, 19, 1, 0], first18 := 135 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
