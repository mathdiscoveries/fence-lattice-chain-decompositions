module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_08 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_09` (525 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_11 : kDiagHeadM1Aux 7 161 (1 + Nat.pow 2 1 + Nat.pow 2 129 + Nat.pow 2 161) [(32, 0, 0), (128, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 525, offHist := [0, 0, 0, 0, 2, 5, 8, 9, 33, 37, 55, 50, 46, 61, 67, 73, 43, 21, 5, 9, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 119, 178, 135, 48, 21, 3, 0], first18 := 295 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
