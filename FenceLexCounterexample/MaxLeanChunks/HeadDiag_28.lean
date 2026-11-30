module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_27 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_28` (420 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_36 : kDiagHeadM1Aux 7 137 (1 + Nat.pow 2 128 + Nat.pow 2 136 + Nat.pow 2 137) [(1, 0, 0), (8, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 0, 0, 1, 0, 8, 7, 24, 25, 39, 34, 49, 63, 49, 36, 34, 28, 17, 5, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 58, 147, 98, 60, 21, 7, 0], first18 := 257 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
