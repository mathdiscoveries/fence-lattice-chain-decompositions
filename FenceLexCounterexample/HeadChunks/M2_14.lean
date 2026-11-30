/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks.M2_13 -- serialize CI lake build RAM

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-2 SCD refutation chunk 14/14 (prefix `(7, 8)`) for `headFence`. -/
theorem headChunkM2_14 :
    checkAllM2 8 384 [(256, 128, 0), (128, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
