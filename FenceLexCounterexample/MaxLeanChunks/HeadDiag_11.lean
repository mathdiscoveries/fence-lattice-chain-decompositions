module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_10 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_11` (315 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_14 : kDiagHeadM1Aux 7 41 (1 + Nat.pow 2 8 + Nat.pow 2 9 + Nat.pow 2 41) [(32, 0, 0), (1, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 315, offHist := [0, 0, 0, 2, 5, 1, 10, 21, 16, 12, 22, 17, 21, 41, 37, 29, 27, 24, 15, 10, 5, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 64, 92, 80, 44, 11, 0, 0], first18 := 174 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
