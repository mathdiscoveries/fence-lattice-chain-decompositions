module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_34 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_35` (155 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_46 : kDiagHeadM1Aux 7 896 (1 + Nat.pow 2 128 + Nat.pow 2 384 + Nat.pow 2 896) [(512, 256, 0), (256, 128, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 155, offHist := [0, 0, 1, 0, 5, 5, 10, 11, 14, 19, 22, 9, 20, 22, 11, 6, 0, 0, 0, 0, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69, 66, 20, 0, 0, 0, 0, 0], first18 := 40 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
