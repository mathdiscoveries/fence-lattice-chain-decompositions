module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_09 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_10` (672 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_12 : kDiagHeadM1Aux 7 385 (1 + Nat.pow 2 1 + Nat.pow 2 129 + Nat.pow 2 385) [(256, 128, 0), (128, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 427, offHist := [0, 0, 0, 0, 4, 2, 7, 13, 17, 35, 30, 44, 62, 60, 60, 48, 34, 8, 3, 0, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45, 111, 148, 100, 18, 5, 0, 0], first18 := 214 } := by
  decide +kernel

theorem headDiag_leaf_13 : kDiagHeadM1Aux 7 11 (1 + Nat.pow 2 8 + Nat.pow 2 9 + Nat.pow 2 11) [(2, 1, 0), (1, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 245, offHist := [0, 0, 0, 0, 0, 0, 2, 5, 9, 9, 22, 22, 12, 28, 28, 24, 35, 20, 17, 7, 5, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 60, 74, 52, 23, 10, 0, 0], first18 := 180 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
