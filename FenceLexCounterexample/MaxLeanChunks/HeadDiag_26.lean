module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_25 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_26` (525 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_34 : kDiagHeadM1Aux 7 161 (1 + Nat.pow 2 128 + Nat.pow 2 129 + Nat.pow 2 161) [(32, 0, 0), (1, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 525, offHist := [0, 0, 0, 0, 0, 2, 4, 15, 23, 27, 35, 50, 55, 64, 85, 63, 48, 35, 17, 2, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 79, 164, 166, 71, 26, 3, 0], first18 := 295 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
