/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks.M1_09 -- serialize CI lake build RAM

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-1 SCD refutation chunk 10/14 (prefix `(5, 7)`) for `headFence`. -/
theorem headChunkM1_10 :
    checkAllM1 8 160 1461501637330902918203684832716283019660227510273 [(128, 0, 0), (32, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
