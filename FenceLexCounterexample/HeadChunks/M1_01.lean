/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-1 SCD refutation chunk 01/14 (prefix `(0, 1)`) for `headFence`. -/
theorem headChunkM1_01 :
    checkAllM1 8 3 11 [(2, 1, 0), (1, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
