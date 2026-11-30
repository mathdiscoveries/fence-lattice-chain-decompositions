module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F3223_M1_08 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-1 Sym Chunk `F3223_M1_09` for `F(3, 2, 2, 3)` (448 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem f3223M1_leaf_10 : kCheckAllM1Sym 11 .bcd f3223Descs f3223ByRank2 14 1024 8 35 (1 + Nat.pow 2 32 + Nat.pow 2 33 + Nat.pow 2 35) [(2, 1, 0), (1, 0, 0), (32, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
