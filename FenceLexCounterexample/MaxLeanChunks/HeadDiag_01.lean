module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_Agg -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_01` (455 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_00 : kDiagHeadM1Aux 7 11 (1 + Nat.pow 2 1 + Nat.pow 2 3 + Nat.pow 2 11) [(8, 0, 0), (2, 1, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 245, offHist := [0, 0, 2, 3, 7, 6, 19, 5, 20, 13, 19, 30, 30, 22, 20, 12, 16, 10, 4, 6, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 92, 53, 38, 14, 2, 0, 0], first18 := 64 } := by
  decide +kernel

theorem headDiag_leaf_01 : kDiagHeadM1Aux 7 35 (1 + Nat.pow 2 1 + Nat.pow 2 3 + Nat.pow 2 35) [(32, 0, 0), (2, 1, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 210, offHist := [0, 0, 0, 0, 2, 3, 12, 7, 8, 11, 18, 20, 30, 27, 19, 21, 13, 6, 5, 6, 2, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 73, 60, 42, 15, 0, 0, 0], first18 := 112 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
