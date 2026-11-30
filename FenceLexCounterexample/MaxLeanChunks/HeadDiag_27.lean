module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_26 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_27` (427 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_35 : kDiagHeadM1Aux 7 385 (1 + Nat.pow 2 128 + Nat.pow 2 129 + Nat.pow 2 385) [(256, 128, 0), (1, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 427, offHist := [0, 0, 1, 0, 6, 5, 6, 8, 10, 28, 39, 56, 66, 46, 53, 47, 36, 12, 8, 0, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 137, 150, 80, 13, 6, 0, 0], first18 := 214 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
