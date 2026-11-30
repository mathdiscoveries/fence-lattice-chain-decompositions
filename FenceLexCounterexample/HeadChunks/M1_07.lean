/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks.M1_06 -- serialize CI lake build RAM

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-1 SCD refutation chunk 07/14 (prefix `(3, 7)`) for `headFence`. -/
theorem headChunkM1_07 :
    checkAllM1 8 136 87112285931760246646623899502532662132993 [(128, 0, 0), (8, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
