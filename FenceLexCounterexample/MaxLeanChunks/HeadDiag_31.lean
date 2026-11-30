module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_30 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_31` (609 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_40 : kDiagHeadM1Aux 7 168 (1 + Nat.pow 2 128 + Nat.pow 2 160 + Nat.pow 2 168) [(8, 0, 0), (32, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 0, 0, 4, 2, 9, 11, 27, 31, 58, 49, 54, 57, 35, 44, 18, 9, 10, 2, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 80, 143, 102, 44, 24, 14, 1], first18 := 95 } := by
  decide +kernel

theorem headDiag_leaf_41 : kDiagHeadM1Aux 7 224 (1 + Nat.pow 2 128 + Nat.pow 2 160 + Nat.pow 2 224) [(64, 32, 128), (32, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 189, offHist := [0, 0, 1, 1, 2, 1, 7, 5, 17, 16, 22, 25, 20, 21, 15, 17, 9, 6, 2, 2, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 70, 70, 18, 10, 0, 0, 0], first18 := 45 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
