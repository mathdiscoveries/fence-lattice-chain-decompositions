module

public import FenceLexCounterexample.MaxLeanChunks.Defs
import FenceLexCounterexample.MaxLeanChunks.M2F11_04 -- serialize CI lake build RAM

/-!
# Pure-Kernel Mode-2 Refutation Chunk `M2F11_05` for `F(1, 2, 1, 2, 1, 1, 1)` (3472 exts)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

theorem m2f11_leaf_06 : kCheckAllM2 10 .tcd m2f11Descs m2f11ByRank2 10 8 72 [(8, 0, 0), (64, 0, 0)] = true := by
  decide +kernel

theorem m2f11_leaf_07 : kCheckAllM2 10 .tcd m2f11Descs m2f11ByRank2 10 8 96 [(32, 0, 64), (64, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
