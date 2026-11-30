module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_12 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_13` (420 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_16 : kDiagHeadM1Aux 7 41 (1 + Nat.pow 2 8 + Nat.pow 2 40 + Nat.pow 2 41) [(1, 0, 0), (32, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 315, offHist := [0, 0, 0, 0, 2, 3, 3, 10, 19, 12, 16, 26, 23, 31, 42, 28, 40, 33, 17, 7, 3, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 44, 103, 91, 50, 14, 0, 0], first18 := 134 } := by
  decide +kernel

theorem headDiag_leaf_17 : kDiagHeadM1Aux 7 56 (1 + Nat.pow 2 8 + Nat.pow 2 40 + Nat.pow 2 56) [(16, 8, 32), (32, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 105, offHist := [0, 0, 0, 0, 5, 3, 5, 7, 10, 11, 8, 9, 14, 14, 5, 6, 4, 2, 1, 1, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 45, 28, 17, 0, 0, 0, 0], first18 := 27 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
