module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F311113_M1_Agg -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-1 Sym Chunk `F3223_M1_01` for `F(3, 2, 2, 3)` (603 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem f3223M1_leaf_00 : kCheckAllM1Sym 11 .bcd f3223Descs f3223ByRank2 14 1024 8 7 (1 + Nat.pow 2 1 + Nat.pow 2 3 + Nat.pow 2 7) [(4, 2, 0), (2, 1, 0), (1, 0, 0)] = true := by
  decide +kernel

theorem f3223M1_leaf_01 : kCheckAllM1Sym 11 .bcd f3223Descs f3223ByRank2 14 1024 8 35 (1 + Nat.pow 2 1 + Nat.pow 2 3 + Nat.pow 2 35) [(32, 0, 0), (2, 1, 0), (1, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
