module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F311113_M1_05 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-1 Sym Chunk `F311113_M1_06` for `F(3, 1, 1, 1, 1, 3)` (630 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem f311113M1_leaf_07 : kCheckAllM1Sym 11 .bcd f311113Descs f311113ByRank2 14 1024 8 67 (1 + Nat.pow 2 1 + Nat.pow 2 65 + Nat.pow 2 67) [(2, 1, 0), (64, 0, 0), (1, 0, 0)] = true := by
  decide +kernel

theorem f311113M1_leaf_08 : kCheckAllM1Sym 11 .bcd f311113Descs f311113ByRank2 14 1024 8 81 (1 + Nat.pow 2 1 + Nat.pow 2 65 + Nat.pow 2 81) [(16, 0, 0), (64, 0, 0), (1, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
