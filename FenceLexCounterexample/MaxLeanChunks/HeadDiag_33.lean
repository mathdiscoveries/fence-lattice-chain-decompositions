module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_32 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_33` (427 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_43 : kDiagHeadM1Aux 7 385 (1 + Nat.pow 2 128 + Nat.pow 2 384 + Nat.pow 2 385) [(1, 0, 0), (256, 128, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 427, offHist := [0, 0, 1, 2, 4, 3, 4, 13, 14, 26, 43, 50, 50, 58, 73, 36, 25, 17, 6, 2, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 126, 135, 91, 33, 9, 0, 0], first18 := 214 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
