module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_05 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_06` (525 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_08 : kDiagHeadM1Aux 7 161 (1 + Nat.pow 2 1 + Nat.pow 2 33 + Nat.pow 2 161) [(128, 0, 0), (32, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 525, offHist := [0, 0, 0, 1, 1, 6, 7, 19, 24, 38, 46, 60, 65, 61, 70, 64, 43, 11, 5, 4, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 131, 172, 121, 63, 9, 1, 0], first18 := 273 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
