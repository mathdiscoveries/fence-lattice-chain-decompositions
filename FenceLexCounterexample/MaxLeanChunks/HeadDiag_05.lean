module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_04 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_05` (315 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_07 : kDiagHeadM1Aux 7 41 (1 + Nat.pow 2 1 + Nat.pow 2 33 + Nat.pow 2 41) [(8, 0, 0), (32, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 315, offHist := [0, 0, 0, 2, 3, 4, 8, 10, 12, 13, 14, 28, 28, 30, 29, 32, 34, 33, 21, 9, 3, 1, 1], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 69, 77, 60, 36, 33, 12, 3], first18 := 200 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
