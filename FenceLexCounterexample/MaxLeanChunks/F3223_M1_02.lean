module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F3223_M1_01 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-1 Sym Chunk `F3223_M1_02` for `F(3, 2, 2, 3)` (413 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem f3223M1_leaf_02 : kCheckAllM1Sym 11 .bcd f3223Descs f3223ByRank2 14 1024 8 1027 (1 + Nat.pow 2 1 + Nat.pow 2 3 + Nat.pow 2 1027) [(1024, 0, 0), (2, 1, 0), (1, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
