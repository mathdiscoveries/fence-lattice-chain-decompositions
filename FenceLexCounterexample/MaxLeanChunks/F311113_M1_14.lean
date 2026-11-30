module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F311113_M1_13 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-1 Sym Chunk `F311113_M1_14` for `F(3, 1, 1, 1, 1, 3)` (665 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem f311113M1_leaf_17 : kCheckAllM1Sym 11 .bcd f311113Descs f311113ByRank2 14 1024 9 80 (1 + Nat.pow 2 16 + Nat.pow 2 80) [(64, 0, 0), (16, 0, 0)] = true := by
  decide +kernel

theorem f311113M1_leaf_18 : kCheckAllM1Sym 11 .bcd f311113Descs f311113ByRank2 14 1024 8 67 (1 + Nat.pow 2 64 + Nat.pow 2 65 + Nat.pow 2 67) [(2, 1, 0), (1, 0, 0), (64, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
