module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_23 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_24` (336 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_32 : kDiagHeadM1Aux 7 131 (1 + Nat.pow 2 128 + Nat.pow 2 129 + Nat.pow 2 131) [(2, 1, 0), (1, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 336, offHist := [0, 0, 2, 1, 0, 9, 6, 11, 19, 20, 21, 39, 38, 42, 45, 35, 23, 18, 4, 1, 2, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 61, 133, 75, 28, 12, 0, 0], first18 := 149 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
