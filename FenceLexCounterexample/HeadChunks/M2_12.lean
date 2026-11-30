/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks.M2_11 -- serialize CI lake build RAM

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-2 SCD refutation chunk 12/14 (prefix `(7, 3)`) for `headFence`. -/
theorem headChunkM2_12 :
    checkAllM2 8 136 [(8, 0, 0), (128, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
