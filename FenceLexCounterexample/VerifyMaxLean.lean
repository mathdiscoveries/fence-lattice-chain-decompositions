/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanHandExamples
public import FenceLexCounterexample.MaxLeanF3223
public import FenceLexCounterexample.MaxLeanCensusN10
public import FenceLexCounterexample.MaxLeanCensusN11Witnesses
public import FenceLexCounterexample.MaxLeanHeadDiag

/-!
# Pure-Kernel Axiom Audit for All Max-Lean Hardening Theorems

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Prints axioms for `68` explicitly listed headline theorems and bridge lemmas
from the Max-Lean hardening pass (not enumerating auxiliary leaf chunk lemmas
such as `f3223M1_leaf_00` or public definitions/structures).
Every listed theorem must depend ONLY on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

@[expose] public section

-- 1. Universal Bridge Theorems (`MaxLeanBridge`)
#print axioms FenceLexCounterexample.SatisfiesGoal.isNCD
#print axioms FenceLexCounterexample.PosetIso.mapChainDecomp_satisfiesGoal
#print axioms FenceLexCounterexample.goalOk_iff_prop
#print axioms FenceLexCounterexample.satisfiesGoal_iff_all_goalOk
#print axioms FenceLexCounterexample.kEdgeDirsAux_eq
#print axioms FenceLexCounterexample.kEdgeDirs_eq
#print axioms FenceLexCounterexample.kEdgeUp_eq
#print axioms FenceLexCounterexample.fenceDescs_spec
#print axioms FenceLexCounterexample.fence_minimal_iff_lo_zero
#print axioms FenceLexCounterexample.kGenIdeals_exact
#print axioms FenceLexCounterexample.card_orderIdeal_eq_kGenIdeals
#print axioms FenceLexCounterexample.kByRank_exact
#print axioms FenceLexCounterexample.rankCount_eq_kRankSeq
#print axioms FenceLexCounterexample.kCheckInterlacing_sound
#print axioms FenceLexCounterexample.mem_kComps_iff
#print axioms FenceLexCounterexample.kCheckLinExt_sound
#print axioms FenceLexCounterexample.kFullLCD_eq_runFullLCD
#print axioms FenceLexCounterexample.kCheckWitness_sound
#print axioms FenceLexCounterexample.kCheckWitnessBatch_sound
#print axioms FenceLexCounterexample.refutation_mode1_of_kCheckAllM1
#print axioms FenceLexCounterexample.refutation_mode1_of_kCheckAllM1Sym
#print axioms FenceLexCounterexample.refutation_mode2_of_kCheckAllM2
#print axioms FenceLexCounterexample.kByRank_drop2_exact
#print axioms FenceLexCounterexample.kByRank_drop2_take_exact
#print axioms FenceLexCounterexample.card_goodLinExt_eq_kCountGood
#print axioms FenceLexCounterexample.card_goodLinExt_eq_two_mul_sym
#print axioms FenceLexCounterexample.card_linearExtension_of_dp

-- 2. Worked Hand Examples & Theorem 1.2 Interlacing (`MaxLeanHandExamples`)
#print axioms FenceLexCounterexample.card_orderIdeal_f111
#print axioms FenceLexCounterexample.rankCount_f111
#print axioms FenceLexCounterexample.hasSymmetricRanks_f111
#print axioms FenceLexCounterexample.card_linearExtension_f111
#print axioms FenceLexCounterexample.card_mode1_scd_f111
#print axioms FenceLexCounterexample.card_mode2_scd_f111
#print axioms FenceLexCounterexample.esExt241_isLinearExtension
#print axioms FenceLexCounterexample.esIdeal241_incLabelSeq
#print axioms FenceLexCounterexample.headFirstExt_isLinearExtension
#print axioms FenceLexCounterexample.headBestExt_isLinearExtension
#print axioms FenceLexCounterexample.headFirstExt_mode1_summary
#print axioms FenceLexCounterexample.headBestExt_mode1_summary
#print axioms FenceLexCounterexample.theorem12_interlacing_n2_11

-- 3. Proposition 7 (`F(3, 2, 2, 3)`) & Named `n = 11` Mode-1 Failure `F(3, 1, 1, 1, 1, 3)` (`MaxLeanF3223`)
#print axioms FenceLexCounterexample.rankCount_f3223
#print axioms FenceLexCounterexample.card_linearExtension_f3223
#print axioms FenceLexCounterexample.f3223_refutation_mode1
#print axioms FenceLexCounterexample.f3223_mode2_bcd_count
#print axioms FenceLexCounterexample.card_orderIdeal_f311113
#print axioms FenceLexCounterexample.card_linearExtension_f311113
#print axioms FenceLexCounterexample.f311113_refutation_mode1

-- 4. Proposition 8(1)-(2) Complete Exhaustive Census Through `n = 10` (`MaxLeanCensusN10`)
#print axioms FenceLexCounterexample.census_counts_n2_10
#print axioms FenceLexCounterexample.card_orderIdeal_f12121
#print axioms FenceLexCounterexample.census_mode1_n2_10
#print axioms FenceLexCounterexample.m2f01_refutation_mode2
#print axioms FenceLexCounterexample.m2f02_refutation_mode2
#print axioms FenceLexCounterexample.m2f03_refutation_mode2
#print axioms FenceLexCounterexample.m2f04_refutation_mode2
#print axioms FenceLexCounterexample.m2f05_refutation_mode2
#print axioms FenceLexCounterexample.m2f06_refutation_mode2
#print axioms FenceLexCounterexample.m2f07_refutation_mode2
#print axioms FenceLexCounterexample.m2f08_refutation_mode2
#print axioms FenceLexCounterexample.m2f09_refutation_mode2
#print axioms FenceLexCounterexample.m2f10_refutation_mode2
#print axioms FenceLexCounterexample.m2f11_refutation_mode2
#print axioms FenceLexCounterexample.m2f12_refutation_mode2
#print axioms FenceLexCounterexample.census_mode2_n2_10

-- 5. Proposition 8(1)-(2) `n = 11` Positive Census Witnesses (`MaxLeanCensusN11Witnesses`)
#print axioms FenceLexCounterexample.census_counts_n11
#print axioms FenceLexCounterexample.census_mode1_n11_passing
#print axioms FenceLexCounterexample.census_mode2_n11_passing

-- 6. Proposition 8(3) Complete `headFence` Mode-1 Diagnostics (`MaxLeanHeadDiag`)
#print axioms FenceLexCounterexample.headFence_mode1_diagnostics
#print axioms FenceLexCounterexample.headFence_mode1_at_least_two_off_center
