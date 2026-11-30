module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_17 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_18` (525 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_24 : kDiagHeadM1Aux 7 161 (1 + Nat.pow 2 32 + Nat.pow 2 33 + Nat.pow 2 161) [(128, 0, 0), (1, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 525, offHist := [0, 0, 0, 1, 1, 1, 7, 16, 20, 32, 55, 53, 53, 61, 79, 54, 50, 25, 15, 2, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 111, 177, 131, 63, 25, 0, 0], first18 := 273 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
