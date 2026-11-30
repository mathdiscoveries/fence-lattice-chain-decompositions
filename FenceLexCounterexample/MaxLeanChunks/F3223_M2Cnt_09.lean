module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_08 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 BCD Count Chunk `F3223_M2Cnt_09` for `F(3,2,2,3)` (413 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem f3223M2Cnt_leaf_09 : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 8 1537 [(512, 0, 1024), (1024, 0, 0), (1, 0, 0)] = 9 := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
