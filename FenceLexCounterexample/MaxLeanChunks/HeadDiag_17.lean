module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_16 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_17` (525 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_22 : kDiagHeadM1Aux 7 35 (1 + Nat.pow 2 32 + Nat.pow 2 33 + Nat.pow 2 35) [(2, 1, 0), (1, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 210, offHist := [0, 0, 0, 0, 2, 1, 6, 7, 6, 14, 16, 17, 28, 25, 25, 25, 14, 13, 4, 4, 2, 1, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 54, 67, 58, 23, 0, 0, 0], first18 := 112 } := by
  decide +kernel

theorem headDiag_leaf_23 : kDiagHeadM1Aux 7 41 (1 + Nat.pow 2 32 + Nat.pow 2 33 + Nat.pow 2 41) [(8, 0, 0), (1, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 315, offHist := [0, 0, 1, 0, 1, 8, 6, 8, 13, 17, 17, 20, 17, 23, 44, 38, 32, 31, 21, 12, 5, 1, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 70, 80, 66, 52, 17, 3, 0], first18 := 200 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
