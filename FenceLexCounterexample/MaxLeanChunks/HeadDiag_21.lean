module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_20 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_21` (525 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_28 : kDiagHeadM1Aux 7 161 (1 + Nat.pow 2 32 + Nat.pow 2 160 + Nat.pow 2 161) [(1, 0, 0), (128, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 525, offHist := [0, 0, 0, 0, 1, 4, 3, 7, 20, 22, 57, 52, 82, 72, 81, 57, 41, 18, 7, 1, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 88, 190, 137, 70, 19, 0, 0], first18 := 259 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
