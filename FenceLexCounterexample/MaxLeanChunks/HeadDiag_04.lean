module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_03 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_04` (630 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_05 : kDiagHeadM1Aux 7 137 (1 + Nat.pow 2 1 + Nat.pow 2 9 + Nat.pow 2 137) [(128, 0, 0), (8, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 1, 0, 4, 5, 9, 16, 20, 27, 30, 37, 55, 52, 45, 54, 22, 20, 14, 4, 4, 1, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 54, 127, 119, 70, 28, 7, 0], first18 := 169 } := by
  decide +kernel

theorem headDiag_leaf_06 : kDiagHeadM1Aux 7 35 (1 + Nat.pow 2 1 + Nat.pow 2 33 + Nat.pow 2 35) [(2, 1, 0), (32, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 210, offHist := [0, 0, 0, 0, 0, 1, 7, 7, 11, 13, 17, 24, 30, 27, 30, 15, 12, 7, 3, 5, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 81, 49, 43, 22, 0, 0, 0], first18 := 112 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
