/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks.M1_14 -- serialize CI lake build RAM

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-2 SCD refutation chunk 01/14 (prefix `(0, 1)`) for `headFence`. -/
theorem headChunkM2_01 :
    checkAllM2 8 3 [(2, 1, 0), (1, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
