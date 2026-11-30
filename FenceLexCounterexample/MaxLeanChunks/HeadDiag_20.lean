module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_19 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_20` (420 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_27 : kDiagHeadM1Aux 7 168 (1 + Nat.pow 2 32 + Nat.pow 2 40 + Nat.pow 2 168) [(128, 0, 0), (8, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 0, 0, 1, 4, 7, 5, 14, 32, 36, 49, 64, 66, 54, 37, 25, 17, 8, 1, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 34, 132, 115, 87, 24, 14, 1], first18 := 81 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
