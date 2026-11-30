module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F3223_M1_11 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-1 Sym Chunk `F3223_M1_12` for `F(3, 2, 2, 3)` (504 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem f3223M1_leaf_14 : kCheckAllM1Sym 11 .bcd f3223Descs f3223ByRank2 14 1024 9 48 (1 + Nat.pow 2 32 + Nat.pow 2 48) [(16, 0, 32), (32, 0, 0)] = true := by
  decide +kernel

theorem f3223M1_leaf_15 : kCheckAllM1Sym 11 .bcd f3223Descs f3223ByRank2 14 1024 9 96 (1 + Nat.pow 2 32 + Nat.pow 2 96) [(64, 32, 0), (32, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
