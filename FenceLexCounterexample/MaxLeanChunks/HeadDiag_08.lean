module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_07 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_08` (420 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_10 : kDiagHeadM1Aux 7 137 (1 + Nat.pow 2 1 + Nat.pow 2 129 + Nat.pow 2 137) [(8, 0, 0), (128, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 0, 0, 1, 0, 7, 11, 17, 29, 32, 43, 66, 49, 53, 42, 33, 18, 7, 11, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 72, 132, 130, 47, 22, 1, 0], first18 := 229 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
