module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_24 -- serialize CI lake build RAM

/-!
# Pure-Kernel `headFence` Mode-1 Diagnostic Chunk `HeadDiag_25` (420 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem headDiag_leaf_33 : kDiagHeadM1Aux 7 137 (1 + Nat.pow 2 128 + Nat.pow 2 129 + Nat.pow 2 137) [(8, 0, 0), (1, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 420, offHist := [0, 0, 0, 0, 1, 1, 10, 8, 16, 21, 37, 39, 41, 52, 60, 50, 34, 33, 10, 5, 2, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 57, 122, 114, 78, 27, 4, 0], first18 := 229 } := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
