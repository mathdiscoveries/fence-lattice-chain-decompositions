module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_33 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_34` (658 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_44 : kDiagHeadM1Aux 7 392 (1 + Nat.pow 2 128 + Nat.pow 2 384 + Nat.pow 2 392) [(8, 0, 0), (256, 128, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 280, offHist := [0, 0, 0, 0, 1, 3, 6, 8, 13, 20, 22, 23, 27, 39, 31, 30, 29, 15, 12, 1, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 46, 91, 70, 42, 9, 1, 0], first18 := 110 } := by
  decide +kernel

theorem headDiag_leaf_45 : kDiagHeadM1Aux 7 416 (1 + Nat.pow 2 128 + Nat.pow 2 384 + Nat.pow 2 416) [(32, 0, 0), (256, 128, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 378, offHist := [0, 0, 2, 0, 5, 2, 11, 8, 21, 28, 36, 44, 64, 39, 49, 31, 22, 14, 1, 1, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 93, 124, 94, 21, 3, 0, 0], first18 := 146 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
