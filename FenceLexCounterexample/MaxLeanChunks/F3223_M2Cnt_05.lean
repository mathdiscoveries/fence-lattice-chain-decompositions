module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_04 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 BCD Count Chunk `F3223_M2Cnt_05` for `F(3,2,2,3)` (434 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem f3223M2Cnt_leaf_04 : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 8 49 [(16, 0, 32), (32, 0, 0), (1, 0, 0)] = 50 := by
  decide +kernel

theorem f3223M2Cnt_leaf_05 : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 8 97 [(64, 32, 0), (32, 0, 0), (1, 0, 0)] = 0 := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
