module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_14 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_15` (420 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_19 : kDiagHeadM1Aux 7 137 (1 + Nat.pow 2 8 + Nat.pow 2 136 + Nat.pow 2 137) [(1, 0, 0), (128, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 0, 0, 0, 2, 6, 6, 18, 25, 33, 40, 57, 50, 44, 42, 46, 23, 19, 8, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 68, 137, 108, 61, 27, 1, 0], first18 := 257 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
