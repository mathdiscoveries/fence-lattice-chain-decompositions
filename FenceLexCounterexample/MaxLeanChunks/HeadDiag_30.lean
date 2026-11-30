module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_29 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_30` (525 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_39 : kDiagHeadM1Aux 7 161 (1 + Nat.pow 2 128 + Nat.pow 2 160 + Nat.pow 2 161) [(1, 0, 0), (32, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 525, offHist := [0, 0, 1, 1, 2, 3, 9, 8, 25, 36, 43, 52, 65, 71, 58, 55, 55, 28, 11, 2, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 77, 170, 152, 77, 32, 0, 0], first18 := 220 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
