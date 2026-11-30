module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_18 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_19` (420 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_25 : kDiagHeadM1Aux 7 41 (1 + Nat.pow 2 32 + Nat.pow 2 40 + Nat.pow 2 41) [(1, 0, 0), (8, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 315, offHist := [0, 0, 0, 0, 1, 1, 2, 5, 13, 10, 13, 14, 19, 41, 42, 39, 34, 35, 29, 9, 8, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 43, 107, 84, 61, 14, 0, 0], first18 := 175 } := by
  decide +kernel

theorem headDiag_leaf_26 : kDiagHeadM1Aux 7 56 (1 + Nat.pow 2 32 + Nat.pow 2 40 + Nat.pow 2 56) [(16, 8, 32), (8, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 105, offHist := [0, 0, 1, 1, 2, 2, 3, 3, 6, 7, 10, 15, 13, 14, 10, 6, 5, 3, 1, 2, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 42, 29, 5, 2, 0, 0, 0], first18 := 39 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
