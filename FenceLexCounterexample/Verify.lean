/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample

/-!
# Axiom Verification Audit for `FenceLexCounterexample`

Prints the Lean 4 kernel axioms used by `517` explicitly listed public `theorem`
and `lemma` declarations across `FenceLexCounterexample` (including auxiliary
computational verification and chunk lemmas such as the `_leaf_` and headline chunk
lemmas, while distinct from public definitions, structures, instances, unlisted
helper lemmas, and the `196` separately checked sanity theorems in `Sanity.lean`). A clean audit must show
ONLY Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Basic.lean (61 listed theorems/lemmas)
#print axioms FenceLexCounterexample.FinPoset.le_refl
#print axioms FenceLexCounterexample.FinPoset.le_trans
#print axioms FenceLexCounterexample.FinPoset.le_antisymm
#print axioms FenceLexCounterexample.FinPoset.lt_iff_le_not_ge
#print axioms FenceLexCounterexample.FinPoset.le_of_lt
#print axioms FenceLexCounterexample.FinPoset.lt_of_le_of_ne
#print axioms FenceLexCounterexample.FinPoset.lt_irrefl
#print axioms FenceLexCounterexample.FinPoset.ne_of_lt
#print axioms FenceLexCounterexample.FinPoset.lt_trans
#print axioms FenceLexCounterexample.PosetIso.map_rel_iff
#print axioms FenceLexCounterexample.PosetIso.map_lt_iff
#print axioms FenceLexCounterexample.fenceEdgeDirsAux_length
#print axioms FenceLexCounterexample.fenceEdgeDirs_length
#print axioms FenceLexCounterexample.fenceLe_iff_fenceLeBool
#print axioms FenceLexCounterexample.fenceLe_refl
#print axioms FenceLexCounterexample.fenceLe_antisymm
#print axioms FenceLexCounterexample.fenceLe_trans
#print axioms FenceLexCounterexample.fenceLe_of_coverEdge
#print axioms FenceLexCounterexample.fenceLe_iff_reflTransGen
#print axioms FenceLexCounterexample.fenceEdgeDirsAux_append
#print axioms FenceLexCounterexample.fenceEdgeDirsAux_reverse_map_not
#print axioms FenceLexCounterexample.fenceEdgeUp_reverse_of_even
#print axioms FenceLexCounterexample.OrderIdeal.mem_carrier
#print axioms FenceLexCounterexample.OrderIdeal.ext_mem
#print axioms FenceLexCounterexample.OrderIdeal.rank_le_card
#print axioms FenceLexCounterexample.OrderIdeal.rank_bot
#print axioms FenceLexCounterexample.OrderIdeal.rank_top
#print axioms FenceLexCounterexample.fence_isLower_iff_coverEdges
#print axioms FenceLexCounterexample.fence_isLower_iff_adj
#print axioms FenceLexCounterexample.covers_iff_exists_insert
#print axioms FenceLexCounterexample.covers_iff_covBy
#print axioms FenceLexCounterexample.isAdjacentRel_map
#print axioms FenceLexCounterexample.SaturatedChain.rank_getElem
#print axioms FenceLexCounterexample.SaturatedChain.topRank_add_one
#print axioms FenceLexCounterexample.SaturatedChain.botRank_le_topRank
#print axioms FenceLexCounterexample.SaturatedChain.nodup
#print axioms FenceLexCounterexample.SaturatedChain.sum_centered_rank
#print axioms FenceLexCounterexample.IsSCD.isBCD
#print axioms FenceLexCounterexample.IsSCD.isTCD
#print axioms FenceLexCounterexample.IsBCD.isNCD
#print axioms FenceLexCounterexample.IsTCD.isNCD
#print axioms FenceLexCounterexample.IsSCD.isNCD
#print axioms FenceLexCounterexample.ChainDecomp.flatten_nodup
#print axioms FenceLexCounterexample.ChainDecomp.flatten_toFinset_eq_univ
#print axioms FenceLexCounterexample.sum_centered_rank_chainDecomp
#print axioms FenceLexCounterexample.sum_centered_rank_eq_zero_of_symmetric_ranks
#print axioms FenceLexCounterexample.isBCD_iff_isSCD_of_symmetric_ranks
#print axioms FenceLexCounterexample.isTCD_iff_isSCD_of_symmetric_ranks
#print axioms FenceLexCounterexample.SaturatedChain.filter_rank_length
#print axioms FenceLexCounterexample.ChainDecomp.rankCount_eq_filter_chains
#print axioms FenceLexCounterexample.isNCD_iff_isSCD_of_symmetric_peak
#print axioms FenceLexCounterexample.PosetIso.mapIdeal_rank
#print axioms FenceLexCounterexample.PosetIso.mapIdeal_covers
#print axioms FenceLexCounterexample.PosetIso.mapChain_botRank
#print axioms FenceLexCounterexample.PosetIso.mapChain_topRank
#print axioms FenceLexCounterexample.PosetIso.mapChainDecomp_isSCD
#print axioms FenceLexCounterexample.PosetIso.mapChainDecomp_isBCD
#print axioms FenceLexCounterexample.PosetIso.mapChainDecomp_isTCD
#print axioms FenceLexCounterexample.PosetIso.mapChainDecomp_isNCD
#print axioms FenceLexCounterexample.isLinearExtension_iff_lt
#print axioms FenceLexCounterexample.isLinearExtension_fence_iff

-- LexChainDecomp.lean (31 listed theorems/lemmas)
#print axioms FenceLexCounterexample.listLexLT_irrefl
#print axioms FenceLexCounterexample.listLexLT_asymm
#print axioms FenceLexCounterexample.listLexLT_map
#print axioms FenceLexCounterexample.boolListVal_lt_two_pow
#print axioms FenceLexCounterexample.listLexLT_bool_iff_val_lt
#print axioms FenceLexCounterexample.boolListVal_ofFn
#print axioms FenceLexCounterexample.boolListVal_zeroOneWord
#print axioms FenceLexCounterexample.lexKey_lt_two_pow
#print axioms FenceLexCounterexample.lexWordLT_iff_lexKey_lt
#print axioms FenceLexCounterexample.lexKey_injective
#print axioms FenceLexCounterexample.lexIncLT_iff_lexKey_gt_of_card_eq
#print axioms FenceLexCounterexample.lexIncLT_iff_lexWordLT_rev_of_card_eq
#print axioms FenceLexCounterexample.modeKey_injective
#print axioms FenceLexCounterexample.lexLT_iff_modeKey_lt
#print axioms FenceLexCounterexample.lexIncLT_insert_iff
#print axioms FenceLexCounterexample.lexWordLT_insert_iff
#print axioms FenceLexCounterexample.pickLexMin_mem
#print axioms FenceLexCounterexample.pickLexMin_le
#print axioms FenceLexCounterexample.pickLexMin_eq_of_min
#print axioms FenceLexCounterexample.pickLexMin_lexLT_of_ne
#print axioms FenceLexCounterexample.extendChain_spec
#print axioms FenceLexCounterexample.minRank_le
#print axioms FenceLexCounterexample.exists_mem_minRank
#print axioms FenceLexCounterexample.lcdAux_spec
#print axioms FenceLexCounterexample.lcdAux_cons_of_nonempty
#print axioms FenceLexCounterexample.not_isNCD_of_mem_pair
#print axioms FenceLexCounterexample.modeKey_mapIdeal
#print axioms FenceLexCounterexample.pickLexMin_mapIdeal
#print axioms FenceLexCounterexample.extendChain_mapIdeal
#print axioms FenceLexCounterexample.lcdAux_mapIdeal
#print axioms FenceLexCounterexample.lcd_mapChainDecomp

-- PeelBCDAllAD.lean (37 listed theorems/lemmas)
#print axioms FenceLexCounterexample.sum_a22d
#print axioms FenceLexCounterexample.fenceEdgeDirs_a22d
#print axioms FenceLexCounterexample.fenceEdgeUp_a22d_lt_a
#print axioms FenceLexCounterexample.fenceEdgeUp_a22d_mid1
#print axioms FenceLexCounterexample.fenceEdgeUp_a22d_mid2
#print axioms FenceLexCounterexample.fenceEdgeUp_a22d_tail
#print axioms FenceLexCounterexample.Core.ofFlags_roundtrip
#print axioms FenceLexCounterexample.Core.hasV_ofFlags
#print axioms FenceLexCounterexample.WCoord.rank_of_coversW
#print axioms FenceLexCounterexample.PeelCoord.aPrime_le_succ
#print axioms FenceLexCounterexample.PeelCoord.memPred_le_a
#print axioms FenceLexCounterexample.PeelCoord.memPred_M1
#print axioms FenceLexCounterexample.PeelCoord.memPred_V
#print axioms FenceLexCounterexample.PeelCoord.memPred_M2
#print axioms FenceLexCounterexample.PeelCoord.memPred_Q
#print axioms FenceLexCounterexample.PeelCoord.memPred_tail
#print axioms FenceLexCounterexample.PeelCoord.toIdeal_rank
#print axioms FenceLexCounterexample.PeelCoord.covers_of_inc_aPrime
#print axioms FenceLexCounterexample.PeelCoord.covers_of_coversW
#print axioms FenceLexCounterexample.card_orderIdeal_F_a22d
#print axioms FenceLexCounterexample.card_orderIdeal_F_k22k
#print axioms FenceLexCounterexample.WChain.baseH_le_heightAt
#print axioms FenceLexCounterexample.WChain.rank_atIdx
#print axioms FenceLexCounterexample.WChain.hookCoords_ne_nil
#print axioms FenceLexCounterexample.WChain.hookChain_botRank
#print axioms FenceLexCounterexample.WChain.hookChain_topRank
#print axioms FenceLexCounterexample.WChain.hookChain_rank_sum
#print axioms FenceLexCounterexample.WChain.mem_hookCoords_iff
#print axioms FenceLexCounterexample.WChain.allHooks_pairwise_disjoint
#print axioms FenceLexCounterexample.WChain.allHooks_covers
#print axioms FenceLexCounterexample.WChain.allHooks_mem_w
#print axioms FenceLexCounterexample.unrepaired_step3_misses_point
#print axioms FenceLexCounterexample.exists_bcd_F_a22d_ge2
#print axioms FenceLexCounterexample.exists_bcd_F_a221
#print axioms FenceLexCounterexample.exists_bcd_F_1221
#print axioms FenceLexCounterexample.exists_bcd_and_ncd_F_a22d
#print axioms FenceLexCounterexample.exists_bcd_and_ncd_F_k22k

-- HeadChunks/M1_01.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_01

-- HeadChunks/M1_02.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_02

-- HeadChunks/M1_03.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_03

-- HeadChunks/M1_04.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_04

-- HeadChunks/M1_05.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_05

-- HeadChunks/M1_06.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_06

-- HeadChunks/M1_07.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_07

-- HeadChunks/M1_08.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_08

-- HeadChunks/M1_09.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_09

-- HeadChunks/M1_10.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_10

-- HeadChunks/M1_11.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_11

-- HeadChunks/M1_12.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_12

-- HeadChunks/M1_13.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_13

-- HeadChunks/M1_14.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM1_14

-- HeadChunks/M2_01.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_01

-- HeadChunks/M2_02.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_02

-- HeadChunks/M2_03.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_03

-- HeadChunks/M2_04.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_04

-- HeadChunks/M2_05.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_05

-- HeadChunks/M2_06.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_06

-- HeadChunks/M2_07.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_07

-- HeadChunks/M2_08.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_08

-- HeadChunks/M2_09.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_09

-- HeadChunks/M2_10.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_10

-- HeadChunks/M2_11.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_11

-- HeadChunks/M2_12.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_12

-- HeadChunks/M2_13.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_13

-- HeadChunks/M2_14.lean (1 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headChunkM2_14

-- HeadChunks.lean (2 listed theorems/lemmas)
#print axioms FenceLexCounterexample.HeadKernel.headAllM1
#print axioms FenceLexCounterexample.HeadKernel.headAllM2

-- HeadBridge.lean (36 listed theorems/lemmas)
#print axioms FenceLexCounterexample.bit_finsetMask
#print axioms FenceLexCounterexample.finsetMask_injective
#print axioms FenceLexCounterexample.finsetMask_lt
#print axioms FenceLexCounterexample.maskToFinset_finsetMask
#print axioms FenceLexCounterexample.finsetMask_maskToFinset
#print axioms FenceLexCounterexample.idealMask_injective
#print axioms FenceLexCounterexample.idealMask_insert
#print axioms FenceLexCounterexample.idealMask_bot
#print axioms FenceLexCounterexample.bit_idealMask
#print axioms FenceLexCounterexample.usedMatches_univ
#print axioms FenceLexCounterexample.usedMatches_erase
#print axioms FenceLexCounterexample.lexKeyPows_eq_lexKey
#print axioms FenceLexCounterexample.popAddableCover_sound
#print axioms FenceLexCounterexample.extendRem_sound
#print axioms FenceLexCounterexample.keyBucket_matches
#print axioms FenceLexCounterexample.pickFromKeyed_sound
#print axioms FenceLexCounterexample.runFullLCD_sound
#print axioms FenceLexCounterexample.isLower_headFence_iff_mask
#print axioms FenceLexCounterexample.headDescSpec
#print axioms FenceLexCounterexample.card_orderIdeal_headFence
#print axioms FenceLexCounterexample.rankCount_headFence
#print axioms FenceLexCounterexample.hasSymmetricRanks_headFence
#print axioms FenceLexCounterexample.headFence_unique_peak
#print axioms FenceLexCounterexample.headFence_equiv_cd_classes
#print axioms FenceLexCounterexample.card_linearExtension_headFence
#print axioms FenceLexCounterexample.refutation_mode1_of_checkAllM1
#print axioms FenceLexCounterexample.refutation_mode2_of_checkAllM2
#print axioms FenceLexCounterexample.headWitness_not_linearExtension
#print axioms FenceLexCounterexample.headWitness_mode1_scd_ncd
#print axioms FenceLexCounterexample.isLower_f3223Fence_iff_mask
#print axioms FenceLexCounterexample.card_orderIdeal_f3223
#print axioms FenceLexCounterexample.f3223DescSpec
#print axioms FenceLexCounterexample.f3223Mode2_isLinearExtension
#print axioms FenceLexCounterexample.f3223Mode2_bcd_ncd
#print axioms FenceLexCounterexample.f3223R3_not_linearExtension
#print axioms FenceLexCounterexample.f3223R3_mode1_bcd_ncd

-- HeadCounterexample.lean (2 listed theorems/lemmas)
#print axioms FenceLexCounterexample.headFence_refutation_mode1
#print axioms FenceLexCounterexample.headFence_refutation_mode2

-- Standalone sync auxiliary theorems
#print axioms FenceLexCounterexample.OrderIdeal.ext
#print axioms FenceLexCounterexample.extendChain_eq
#print axioms FenceLexCounterexample.lcdAux_eq

-- MaxLean hardening modules (unified coverage)
#print axioms FenceLexCounterexample.MaxLeanKernel.HeadDiagAcc.add_assoc
#print axioms FenceLexCounterexample.MaxLeanKernel.HeadDiagAcc.add_zero_right
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N10_01_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N10_02_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N10_03_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N10_04_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N10_05_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N11_01_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N11_02_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N11_03_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N11_04_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N11_05_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N11_06_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N11_07_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM1N11_08_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N10_01_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N10_02_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N10_03_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N10_04_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N10_05_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N11_01_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N11_02_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N11_03_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N11_04_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N11_05_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N11_06_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N11_07_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.WitM2N11_08_ok
#print axioms FenceLexCounterexample.MaxLeanKernel.all_step_descs
#print axioms FenceLexCounterexample.MaxLeanKernel.all_step_sym
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113AllM1Sym
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_06
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_07
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_08
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_09
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_10
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_11
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_12
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_13
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_14
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_15
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_16
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_17
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_18
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_19
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_20
#print axioms FenceLexCounterexample.MaxLeanKernel.f311113M1_leaf_21
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223AllM1Sym
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_06
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_07
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_08
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_09
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_10
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_11
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_12
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_13
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_14
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M1_leaf_15
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_06
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_07
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_08
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_09
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_10
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_11
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_12
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_13
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_14
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2Cnt_leaf_15
#print axioms FenceLexCounterexample.MaxLeanKernel.f3223M2HalfCount
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiagAll
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_06
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_07
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_08
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_09
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_10
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_11
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_12
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_13
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_14
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_15
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_16
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_17
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_18
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_19
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_20
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_21
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_22
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_23
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_24
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_25
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_26
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_27
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_28
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_29
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_30
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_31
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_32
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_33
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_34
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_35
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_36
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_37
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_38
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_39
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_40
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_41
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_42
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_43
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_44
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_45
#print axioms FenceLexCounterexample.MaxLeanKernel.headDiag_leaf_46
#print axioms FenceLexCounterexample.MaxLeanKernel.interlacing_m10
#print axioms FenceLexCounterexample.MaxLeanKernel.interlacing_m1_9
#print axioms FenceLexCounterexample.MaxLeanKernel.kCheckAllM1Sym_succ
#print axioms FenceLexCounterexample.MaxLeanKernel.kCheckAllM2_succ
#print axioms FenceLexCounterexample.MaxLeanKernel.kCountBranch_cant
#print axioms FenceLexCounterexample.MaxLeanKernel.kCountBranch_hit
#print axioms FenceLexCounterexample.MaxLeanKernel.kCountBranch_sym
#print axioms FenceLexCounterexample.MaxLeanKernel.kCountGood_unfold
#print axioms FenceLexCounterexample.MaxLeanKernel.kDiagBranch_cant
#print axioms FenceLexCounterexample.MaxLeanKernel.kDiagBranch_hit
#print axioms FenceLexCounterexample.MaxLeanKernel.kDiagHeadM1Aux_lens
#print axioms FenceLexCounterexample.MaxLeanKernel.kDiagHeadM1Aux_shift
#print axioms FenceLexCounterexample.MaxLeanKernel.kDiagHeadM1_unfold
#print axioms FenceLexCounterexample.MaxLeanKernel.kRecordHeadIvs_shift
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f01AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f01_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f02AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f02_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f03AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f03_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f04AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f04_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f04_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f04_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f04_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f04_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f04_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f05AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f05_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f06AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f06_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07_leaf_06
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07_leaf_07
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f07_leaf_08
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f08AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f08_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f08_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f08_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f08_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f08_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f08_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_06
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_07
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_08
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f09_leaf_09
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_06
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_07
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_08
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_09
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_10
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_11
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_12
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_13
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_14
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_15
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_16
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_17
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_18
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_19
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_20
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_21
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f10_leaf_22
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_06
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_07
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_08
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_09
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_10
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_11
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f11_leaf_12
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12AllM2
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_00
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_01
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_02
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_03
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_04
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_05
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_06
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_07
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_08
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_09
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_10
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_11
#print axioms FenceLexCounterexample.MaxLeanKernel.m2f12_leaf_12
#print axioms FenceLexCounterexample.PosetIso.mapChainDecomp_satisfiesGoal
#print axioms FenceLexCounterexample.SatisfiesGoal.isNCD
#print axioms FenceLexCounterexample.card_goodLinExt_eq_kCountGood
#print axioms FenceLexCounterexample.card_goodLinExt_eq_two_mul_sym
#print axioms FenceLexCounterexample.card_linearExtension_f111
#print axioms FenceLexCounterexample.card_linearExtension_f311113
#print axioms FenceLexCounterexample.card_linearExtension_f3223
#print axioms FenceLexCounterexample.card_linearExtension_of_dp
#print axioms FenceLexCounterexample.card_mode1_scd_f111
#print axioms FenceLexCounterexample.card_mode2_scd_f111
#print axioms FenceLexCounterexample.card_orderIdeal_eq_kGenIdeals
#print axioms FenceLexCounterexample.card_orderIdeal_f111
#print axioms FenceLexCounterexample.card_orderIdeal_f12121
#print axioms FenceLexCounterexample.card_orderIdeal_f311113
#print axioms FenceLexCounterexample.census_counts_n11
#print axioms FenceLexCounterexample.census_counts_n2_10
#print axioms FenceLexCounterexample.census_mode1_n11_passing
#print axioms FenceLexCounterexample.census_mode1_n2_10
#print axioms FenceLexCounterexample.census_mode2_n11_passing
#print axioms FenceLexCounterexample.census_mode2_n2_10
#print axioms FenceLexCounterexample.esExt241_isLinearExtension
#print axioms FenceLexCounterexample.esIdeal241_incLabelSeq
#print axioms FenceLexCounterexample.f311113_refutation_mode1
#print axioms FenceLexCounterexample.f3223_mode2_bcd_count
#print axioms FenceLexCounterexample.f3223_refutation_mode1
#print axioms FenceLexCounterexample.fenceDescs_spec
#print axioms FenceLexCounterexample.fence_minimal_iff_lo_zero
#print axioms FenceLexCounterexample.goalOk_iff_prop
#print axioms FenceLexCounterexample.hasSymmetricRanks_f111
#print axioms FenceLexCounterexample.headBestExt_isLinearExtension
#print axioms FenceLexCounterexample.headBestExt_mode1_summary
#print axioms FenceLexCounterexample.headFence_mode1_at_least_two_off_center
#print axioms FenceLexCounterexample.headFence_mode1_diagnostics
#print axioms FenceLexCounterexample.headFirstExt_isLinearExtension
#print axioms FenceLexCounterexample.headFirstExt_mode1_summary
#print axioms FenceLexCounterexample.kByRank_drop2_exact
#print axioms FenceLexCounterexample.kByRank_drop2_take_exact
#print axioms FenceLexCounterexample.kByRank_exact
#print axioms FenceLexCounterexample.kCheckInterlacing_sound
#print axioms FenceLexCounterexample.kCheckLinExt_sound
#print axioms FenceLexCounterexample.kCheckWitnessBatch_sound
#print axioms FenceLexCounterexample.kCheckWitness_sound
#print axioms FenceLexCounterexample.kEdgeDirsAux_eq
#print axioms FenceLexCounterexample.kEdgeDirs_eq
#print axioms FenceLexCounterexample.kEdgeUp_eq
#print axioms FenceLexCounterexample.kFullLCD_eq_runFullLCD
#print axioms FenceLexCounterexample.kGenIdeals_exact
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
#print axioms FenceLexCounterexample.mem_kComps_iff
#print axioms FenceLexCounterexample.rankCount_eq_kRankSeq
#print axioms FenceLexCounterexample.rankCount_f111
#print axioms FenceLexCounterexample.rankCount_f3223
#print axioms FenceLexCounterexample.refutation_mode1_of_kCheckAllM1
#print axioms FenceLexCounterexample.refutation_mode1_of_kCheckAllM1Sym
#print axioms FenceLexCounterexample.refutation_mode2_of_kCheckAllM2
#print axioms FenceLexCounterexample.satisfiesGoal_iff_all_goalOk
#print axioms FenceLexCounterexample.theorem12_interlacing_n2_11

-- Draft2 bundled paper claim theorems
#print axioms FenceLexCounterexample.paper_prop_census_n10_diag
#print axioms FenceLexCounterexample.paper_prop_census_n11_partial
#print axioms FenceLexCounterexample.paper_prop_f3223_sep
