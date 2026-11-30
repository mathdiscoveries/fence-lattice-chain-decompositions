/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks.M1_03 -- serialize CI lake build RAM

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-1 SCD refutation chunk 04/14 (prefix `(0, 7)`) for `headFence`. -/
theorem headChunkM1_04 :
    checkAllM1 8 129 680564733841876926926749214863536422915 [(128, 0, 0), (1, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
