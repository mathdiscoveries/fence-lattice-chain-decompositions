/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks.M1_13 -- serialize CI lake build RAM

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Pure-kernel Mode-1 SCD refutation chunk 14/14 (prefix `(7, 8)`) for `headFence`. -/
theorem headChunkM1_14 :
    checkAllM1 8 384 39402006196394479212279040100143613805079739270465446667948293404245721771497550893781187193348379015414059758518273 [(256, 128, 0), (128, 0, 0)] = true := by
  decide +kernel

end FenceLexCounterexample.HeadKernel
