module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_13 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_14` (420 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_18 : kDiagHeadM1Aux 7 168 (1 + Nat.pow 2 8 + Nat.pow 2 40 + Nat.pow 2 168) [(128, 0, 0), (32, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 0, 0, 3, 3, 10, 9, 18, 31, 40, 54, 50, 51, 56, 36, 22, 24, 8, 5, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 53, 106, 125, 63, 36, 12, 0], first18 := 94 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
