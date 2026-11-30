module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_15 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_16` (700 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_20 : kDiagHeadM1Aux 7 168 (1 + Nat.pow 2 8 + Nat.pow 2 136 + Nat.pow 2 168) [(32, 0, 0), (128, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 0, 0, 1, 1, 6, 8, 13, 29, 41, 42, 56, 48, 56, 43, 35, 25, 11, 5, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 57, 129, 122, 62, 31, 2, 0], first18 := 180 } := by
  decide +kernel

theorem headDiag_leaf_21 : kDiagHeadM1Aux 7 392 (1 + Nat.pow 2 8 + Nat.pow 2 136 + Nat.pow 2 392) [(256, 128, 0), (128, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 280, offHist := [0, 0, 1, 0, 0, 0, 9, 6, 11, 17, 19, 34, 21, 27, 32, 47, 26, 15, 11, 4, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 48, 79, 78, 37, 17, 1, 0], first18 := 110 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
