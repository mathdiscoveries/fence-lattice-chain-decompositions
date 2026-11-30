module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_01 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_02` (581 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_02 : kDiagHeadM1Aux 7 131 (1 + Nat.pow 2 1 + Nat.pow 2 3 + Nat.pow 2 131) [(128, 0, 0), (2, 1, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 336, offHist := [0, 0, 2, 2, 3, 4, 14, 13, 12, 22, 34, 48, 47, 50, 25, 26, 16, 9, 7, 2, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 120, 111, 52, 17, 2, 0, 0], first18 := 149 } := by
  decide +kernel

theorem headDiag_leaf_03 : kDiagHeadM1Aux 7 11 (1 + Nat.pow 2 1 + Nat.pow 2 9 + Nat.pow 2 11) [(2, 1, 0), (8, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 245, offHist := [0, 0, 0, 0, 5, 2, 12, 8, 15, 11, 23, 26, 26, 22, 32, 23, 17, 11, 8, 3, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 56, 84, 62, 24, 8, 0, 0], first18 := 64 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
