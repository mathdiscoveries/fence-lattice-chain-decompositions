module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_28 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_29` (700 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_37 : kDiagHeadM1Aux 7 168 (1 + Nat.pow 2 128 + Nat.pow 2 136 + Nat.pow 2 168) [(32, 0, 0), (8, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 0, 0, 3, 0, 3, 10, 22, 31, 39, 51, 62, 57, 44, 49, 21, 16, 8, 4, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 85, 147, 98, 43, 20, 1, 0], first18 := 180 } := by
  decide +kernel

theorem headDiag_leaf_38 : kDiagHeadM1Aux 7 392 (1 + Nat.pow 2 128 + Nat.pow 2 136 + Nat.pow 2 392) [(256, 128, 0), (8, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 280, offHist := [0, 0, 0, 0, 0, 0, 2, 8, 13, 17, 23, 31, 24, 37, 34, 40, 22, 18, 7, 3, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 54, 71, 94, 33, 9, 0, 0], first18 := 110 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
