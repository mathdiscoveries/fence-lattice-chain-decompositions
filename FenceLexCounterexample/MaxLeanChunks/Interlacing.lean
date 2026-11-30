module

public import FenceLexCounterexample.MaxLeanKernel
import FenceLexCounterexample.MaxLeanChunks.HeadDiag_Agg -- serialize CI lake build RAM

/-!
# Pure-Kernel Theorem 1.2 Rank-Interlacing Check for All 1,023 Compositions (2 <= n <= 11)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

theorem interlacing_m1_9 :
    ((List.range 9).map (· + 1)).all (fun m => (kComps m).all kCheckInterlacing) = true := by
  decide +kernel

theorem interlacing_m10 :
    (kComps 10).all kCheckInterlacing = true := by
  decide +kernel

end FenceLexCounterexample.MaxLeanKernel
