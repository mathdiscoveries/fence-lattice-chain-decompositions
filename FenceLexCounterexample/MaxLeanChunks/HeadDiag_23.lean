module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_22 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_23` (378 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_31 : kDiagHeadM1Aux 7 416 (1 + Nat.pow 2 32 + Nat.pow 2 160 + Nat.pow 2 416) [(256, 128, 0), (128, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 378, offHist := [0, 0, 1, 0, 2, 2, 10, 15, 13, 32, 40, 42, 48, 53, 43, 40, 21, 11, 4, 1, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 85, 130, 88, 55, 7, 0, 0], first18 := 146 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
