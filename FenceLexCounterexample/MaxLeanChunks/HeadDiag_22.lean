module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_21 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_22` (609 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_29 : kDiagHeadM1Aux 7 168 (1 + Nat.pow 2 32 + Nat.pow 2 160 + Nat.pow 2 168) [(8, 0, 0), (128, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 1, 0, 1, 6, 7, 7, 24, 25, 40, 57, 45, 76, 41, 41, 17, 22, 9, 1, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 59, 132, 94, 78, 32, 9, 1], first18 := 117 } := by
  decide +kernel

theorem headDiag_leaf_30 : kDiagHeadM1Aux 7 224 (1 + Nat.pow 2 32 + Nat.pow 2 160 + Nat.pow 2 224) [(64, 32, 128), (128, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 189, offHist := [0, 0, 1, 1, 0, 1, 8, 9, 14, 17, 22, 34, 23, 19, 17, 13, 7, 2, 1, 0, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 86, 49, 22, 1, 0, 0, 0], first18 := 80 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
