module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F311113_M1_10 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-1 Sym Chunk `F311113_M1_11` for `F(3, 1, 1, 1, 1, 3)` (791 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem f311113M1_leaf_13 : kCheckAllM1Sym 11 .bcd f311113Descs f311113ByRank2 14 1024 8 1537 (1 + Nat.pow 2 1 + Nat.pow 2 1025 + Nat.pow 2 1537) [(512, 0, 1024), (1024, 0, 0), (1, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
