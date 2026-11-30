module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_02 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_03` (315 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_04 : kDiagHeadM1Aux 7 41 (1 + Nat.pow 2 1 + Nat.pow 2 9 + Nat.pow 2 41) [(32, 0, 0), (8, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 315, offHist := [0, 0, 1, 0, 2, 7, 13, 20, 20, 13, 23, 21, 23, 29, 34, 35, 19, 25, 15, 11, 3, 1, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 58, 72, 69, 46, 27, 8, 0], first18 := 111 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
