/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks.M1_12 -- serialize CI lake build RAM

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-1 SCD refutation chunk 13/14 (prefix `(7, 5)`) for `headFence`. -/
theorem headChunkM1_13 :
    checkAllM1 8 160 1461501637671185285124623296179657627087700754433 [(32, 0, 0), (128, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
