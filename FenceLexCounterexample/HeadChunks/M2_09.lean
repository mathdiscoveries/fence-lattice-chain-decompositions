/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks.M2_08 -- serialize CI lake build RAM

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-2 SCD refutation chunk 09/14 (prefix `(5, 3)`) for `headFence`. -/
theorem headChunkM2_09 :
    checkAllM2 8 40 [(8, 0, 0), (32, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
