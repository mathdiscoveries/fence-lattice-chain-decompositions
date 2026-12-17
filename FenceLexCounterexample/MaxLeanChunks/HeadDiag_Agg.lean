/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_01
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_02
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_03
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_04
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_05
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_06
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_07
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_08
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_09
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_10
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_11
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_12
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_13
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_14
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_15
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_16
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_17
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_18
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_19
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_20
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_21
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_22
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_23
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_24
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_25
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_26
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_27
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_28
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_29
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_30
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_31
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_32
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_33
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_34
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_35

/-!
# Aggregator `HeadDiag_Agg`: Exact Mode-1 Diagnostics Across All 16,451 Linear Extensions of `headFence`

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

private theorem headDescs_foldl_eq (f : ElemDesc → HeadDiagAcc) :
    headDescs.foldl (fun a d => HeadDiagAcc.add a (f d)) HeadDiagAcc.zero =
      ((((((((((HeadDiagAcc.zero.add (f (1, 0, 0))).add (f (2, 1, 0))).add (f (4, 2, 8))).add
        (f (8, 0, 0))).add (f (16, 8, 32))).add (f (32, 0, 0))).add
        (f (64, 32, 128))).add (f (128, 0, 0))).add (f (256, 128, 0))).add (f (512, 256, 0))) := rfl

private theorem add_pow2_congr {a1 a2 e1 e2 : Nat} (ha : a1 = a2) (he : e1 = e2) :
    a1 + Nat.pow 2 e1 = a2 + Nat.pow 2 e2 := by
  rw [ha, he]

private theorem add_pow2_congr2 {a1 a2 e1 e2 f1 f2 : Nat} (ha : a1 = a2) (he : e1 = e2) (hf : f1 = f2) :
    a1 + Nat.pow 2 e1 + Nat.pow 2 f1 = a2 + Nat.pow 2 e2 + Nat.pow 2 f2 := by
  rw [ha, he, hf]

private theorem kDiagBranch_hit_eq (placed prefUsed m' : Nat) {rem : Nat} {revPref : List ElemDesc}
    {d : ElemDesc} {val : HeadDiagAcc}
    (hv : kDiagHeadM1Aux rem m' (prefUsed + Nat.pow 2 m') (d :: revPref) HeadDiagAcc.zero = val)
    (hc : canAddDesc placed d = true)
    (hm : placed + d.1 = m') :
    kDiagBranch rem placed prefUsed revPref d = val := by
  apply kDiagBranch_hit hc
  rw [hm]
  exact hv

private theorem kDiagBranch_hit_val (placed prefUsed m' : Nat) {rem u' : Nat} {revPref : List ElemDesc}
    {d : ElemDesc} {val : HeadDiagAcc}
    (hv : kDiagHeadM1Aux rem m' u' (d :: revPref) HeadDiagAcc.zero = val)
    (hc : canAddDesc placed d = true)
    (hm : placed + d.1 = m')
    (hu : prefUsed + Nat.pow 2 m' = u') :
    kDiagBranch rem placed prefUsed revPref d = val := by
  apply kDiagBranch_hit hc
  rw [hm, hu]
  exact hv

private theorem headDiag_node_00 : kDiagHeadM1Aux 8 3 (1 + Nat.pow 2 1 + Nat.pow 2 3) [(2, 1, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 791, offHist := [0, 0, 4, 5, 12, 13, 45, 25, 40, 46, 71, 98, 107, 99, 64, 59, 45, 25, 16, 14, 3, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 285, 224, 132, 46, 4, 0, 0], first18 := 325 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 3 (1 + Nat.pow 2 1 + Nat.pow 2 3) 11 headDiag_leaf_00 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 3 (1 + Nat.pow 2 1 + Nat.pow 2 3) 35 headDiag_leaf_01 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 3 (1 + Nat.pow 2 1 + Nat.pow 2 3) 131 headDiag_leaf_02 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_01 : kDiagHeadM1Aux 8 9 (1 + Nat.pow 2 1 + Nat.pow 2 9) [(8, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 980, offHist := [0, 0, 2, 0, 11, 14, 34, 44, 55, 51, 76, 84, 104, 103, 111, 112, 58, 56, 37, 18, 8, 2, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 168, 283, 250, 140, 63, 15, 0], first18 := 344 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_cant (by decide), kDiagBranch_hit_eq 9 (1 + Nat.pow 2 1 + Nat.pow 2 9) 11 headDiag_leaf_03 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 9 (1 + Nat.pow 2 1 + Nat.pow 2 9) 41 headDiag_leaf_04 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 9 (1 + Nat.pow 2 1 + Nat.pow 2 9) 137 headDiag_leaf_05 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_02 : kDiagHeadM1Aux 8 33 (1 + Nat.pow 2 1 + Nat.pow 2 33) [(32, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 1050, offHist := [0, 0, 0, 3, 4, 11, 22, 36, 47, 64, 77, 112, 123, 118, 129, 111, 89, 51, 29, 18, 4, 1, 1], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 68, 281, 298, 224, 121, 42, 13, 3], first18 := 585 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_cant (by decide), kDiagBranch_hit_eq 33 (1 + Nat.pow 2 1 + Nat.pow 2 33) 35 headDiag_leaf_06 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 33 (1 + Nat.pow 2 1 + Nat.pow 2 33) 41 headDiag_leaf_07 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 33 (1 + Nat.pow 2 1 + Nat.pow 2 33) 161 headDiag_leaf_08 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_03 : kDiagHeadM1Aux 8 129 (1 + Nat.pow 2 1 + Nat.pow 2 129) [(128, 0, 0), (1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 1708, offHist := [0, 0, 0, 2, 11, 15, 30, 50, 82, 125, 155, 177, 222, 217, 220, 179, 125, 54, 21, 20, 3, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 118, 380, 571, 440, 138, 57, 4, 0], first18 := 887 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_cant (by decide), kDiagBranch_hit_eq 129 (1 + Nat.pow 2 1 + Nat.pow 2 129) 131 headDiag_leaf_09 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 129 (1 + Nat.pow 2 1 + Nat.pow 2 129) 137 headDiag_leaf_10 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 129 (1 + Nat.pow 2 1 + Nat.pow 2 129) 161 headDiag_leaf_11 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_val 129 (1 + Nat.pow 2 1 + Nat.pow 2 129) 385 headDiag_leaf_12 (by decide) rfl (by apply add_pow2_congr <;> rfl), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_04 : kDiagHeadM1Aux 9 1 (1 + Nat.pow 2 1) [(1, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 4529, offHist := [0, 0, 6, 10, 38, 53, 131, 155, 224, 286, 379, 471, 556, 537, 524, 461, 317, 186, 103, 70, 18, 3, 1], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 347, 1114, 1376, 1046, 445, 166, 32, 3], first18 := 2141 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_cant (by decide), kDiagBranch_hit_eq 1 (1 + Nat.pow 2 1) 3 headDiag_node_00 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 1 (1 + Nat.pow 2 1) 9 headDiag_node_01 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 1 (1 + Nat.pow 2 1) 33 headDiag_node_02 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 1 (1 + Nat.pow 2 1) 129 headDiag_node_03 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_05 : kDiagHeadM1Aux 8 9 (1 + Nat.pow 2 8 + Nat.pow 2 9) [(1, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 980, offHist := [0, 0, 0, 2, 6, 1, 20, 31, 39, 41, 64, 86, 68, 125, 122, 113, 100, 76, 47, 26, 11, 2, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 206, 305, 232, 129, 41, 5, 0], first18 := 620 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_cant (by decide), kDiagBranch_hit_eq 9 (1 + Nat.pow 2 8 + Nat.pow 2 9) 11 headDiag_leaf_13 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 9 (1 + Nat.pow 2 8 + Nat.pow 2 9) 41 headDiag_leaf_14 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 9 (1 + Nat.pow 2 8 + Nat.pow 2 9) 137 headDiag_leaf_15 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_06 : kDiagHeadM1Aux 8 40 (1 + Nat.pow 2 8 + Nat.pow 2 40) [(32, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 840, offHist := [0, 0, 0, 0, 10, 9, 18, 26, 47, 54, 64, 89, 87, 96, 103, 70, 66, 59, 26, 13, 3, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53, 142, 237, 233, 113, 50, 12, 0], first18 := 255 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 40 (1 + Nat.pow 2 8 + Nat.pow 2 40) 41 headDiag_leaf_16 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 40 (1 + Nat.pow 2 8 + Nat.pow 2 40) 56 headDiag_leaf_17 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 40 (1 + Nat.pow 2 8 + Nat.pow 2 40) 168 headDiag_leaf_18 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_07 : kDiagHeadM1Aux 8 136 (1 + Nat.pow 2 8 + Nat.pow 2 136) [(128, 0, 0), (8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 1120, offHist := [0, 0, 1, 0, 1, 3, 21, 20, 42, 71, 93, 116, 134, 125, 132, 132, 107, 63, 41, 17, 1, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 173, 345, 308, 160, 75, 4, 0], first18 := 547 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 136 (1 + Nat.pow 2 8 + Nat.pow 2 136) 137 headDiag_leaf_19 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 136 (1 + Nat.pow 2 8 + Nat.pow 2 136) 168 headDiag_leaf_20 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_val 136 (1 + Nat.pow 2 8 + Nat.pow 2 136) 392 headDiag_leaf_21 (by decide) rfl (by apply add_pow2_congr <;> rfl), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_08 : kDiagHeadM1Aux 9 8 (1 + Nat.pow 2 8) [(8, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 2940, offHist := [0, 0, 1, 2, 17, 13, 59, 77, 128, 166, 221, 291, 289, 346, 357, 315, 273, 198, 114, 56, 15, 2, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170, 521, 887, 773, 402, 166, 21, 0], first18 := 1422 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 8 (1 + Nat.pow 2 8) 9 headDiag_node_05 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 8 (1 + Nat.pow 2 8) 40 headDiag_node_06 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 8 (1 + Nat.pow 2 8) 136 headDiag_node_07 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_09 : kDiagHeadM1Aux 8 33 (1 + Nat.pow 2 32 + Nat.pow 2 33) [(1, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 1050, offHist := [0, 0, 1, 1, 4, 10, 19, 31, 39, 63, 88, 90, 98, 109, 148, 117, 96, 69, 40, 18, 7, 2, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53, 235, 324, 255, 138, 42, 3, 0], first18 := 585 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_cant (by decide), kDiagBranch_hit_eq 33 (1 + Nat.pow 2 32 + Nat.pow 2 33) 35 headDiag_leaf_22 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 33 (1 + Nat.pow 2 32 + Nat.pow 2 33) 41 headDiag_leaf_23 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 33 (1 + Nat.pow 2 32 + Nat.pow 2 33) 161 headDiag_leaf_24 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_10 : kDiagHeadM1Aux 8 40 (1 + Nat.pow 2 32 + Nat.pow 2 40) [(8, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 840, offHist := [0, 0, 1, 1, 4, 7, 12, 13, 33, 49, 59, 78, 96, 121, 106, 82, 64, 55, 38, 12, 9, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 119, 268, 204, 150, 38, 14, 1], first18 := 295 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 40 (1 + Nat.pow 2 32 + Nat.pow 2 40) 41 headDiag_leaf_25 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 40 (1 + Nat.pow 2 32 + Nat.pow 2 40) 56 headDiag_leaf_26 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 40 (1 + Nat.pow 2 32 + Nat.pow 2 40) 168 headDiag_leaf_27 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_11 : kDiagHeadM1Aux 8 160 (1 + Nat.pow 2 32 + Nat.pow 2 160) [(128, 0, 0), (32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 1512, offHist := [0, 0, 3, 1, 4, 13, 28, 38, 71, 96, 159, 185, 198, 220, 182, 151, 86, 53, 21, 3, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80, 318, 501, 341, 204, 58, 9, 1], first18 := 602 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 160 (1 + Nat.pow 2 32 + Nat.pow 2 160) 161 headDiag_leaf_28 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 160 (1 + Nat.pow 2 32 + Nat.pow 2 160) 168 headDiag_leaf_29 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 160 (1 + Nat.pow 2 32 + Nat.pow 2 160) 224 headDiag_leaf_30 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_val 160 (1 + Nat.pow 2 32 + Nat.pow 2 160) 416 headDiag_leaf_31 (by decide) rfl (by apply add_pow2_congr <;> rfl), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_12 : kDiagHeadM1Aux 9 32 (1 + Nat.pow 2 32) [(32, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 3402, offHist := [0, 0, 5, 3, 12, 30, 59, 82, 143, 208, 306, 353, 392, 450, 436, 350, 246, 177, 99, 33, 16, 2, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 179, 672, 1093, 800, 492, 138, 26, 2], first18 := 1482 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 32 (1 + Nat.pow 2 32) 33 headDiag_node_09 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 32 (1 + Nat.pow 2 32) 40 headDiag_node_10 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 32 (1 + Nat.pow 2 32) 160 headDiag_node_11 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_13 : kDiagHeadM1Aux 8 129 (1 + Nat.pow 2 128 + Nat.pow 2 129) [(1, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 1708, offHist := [0, 0, 3, 1, 7, 17, 26, 42, 68, 96, 132, 184, 200, 204, 243, 195, 141, 98, 39, 8, 4, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102, 334, 569, 435, 190, 71, 7, 0], first18 := 887 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_cant (by decide), kDiagBranch_hit_eq 129 (1 + Nat.pow 2 128 + Nat.pow 2 129) 131 headDiag_leaf_32 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 129 (1 + Nat.pow 2 128 + Nat.pow 2 129) 137 headDiag_leaf_33 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 129 (1 + Nat.pow 2 128 + Nat.pow 2 129) 161 headDiag_leaf_34 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_val 129 (1 + Nat.pow 2 128 + Nat.pow 2 129) 385 headDiag_leaf_35 (by decide) rfl (by apply add_pow2_congr <;> rfl), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_14 : kDiagHeadM1Aux 8 136 (1 + Nat.pow 2 128 + Nat.pow 2 136) [(8, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 1120, offHist := [0, 0, 0, 0, 4, 0, 13, 25, 59, 73, 101, 116, 135, 157, 127, 125, 77, 62, 32, 12, 2, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 197, 365, 290, 136, 50, 8, 0], first18 := 547 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 136 (1 + Nat.pow 2 128 + Nat.pow 2 136) 137 headDiag_leaf_36 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 136 (1 + Nat.pow 2 128 + Nat.pow 2 136) 168 headDiag_leaf_37 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_val 136 (1 + Nat.pow 2 128 + Nat.pow 2 136) 392 headDiag_leaf_38 (by decide) rfl (by apply add_pow2_congr <;> rfl), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_15 : kDiagHeadM1Aux 8 160 (1 + Nat.pow 2 128 + Nat.pow 2 160) [(32, 0, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 1512, offHist := [0, 0, 3, 2, 9, 7, 30, 25, 83, 105, 166, 161, 192, 197, 153, 165, 117, 57, 30, 10, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 303, 500, 362, 196, 75, 15, 1], first18 := 495 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 160 (1 + Nat.pow 2 128 + Nat.pow 2 160) 161 headDiag_leaf_39 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 160 (1 + Nat.pow 2 128 + Nat.pow 2 160) 168 headDiag_leaf_40 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 160 (1 + Nat.pow 2 128 + Nat.pow 2 160) 224 headDiag_leaf_41 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_val 160 (1 + Nat.pow 2 128 + Nat.pow 2 160) 416 headDiag_leaf_42 (by decide) rfl (by apply add_pow2_congr <;> rfl), kDiagBranch_cant (by decide)]
  rfl

private theorem headDiag_node_16 : kDiagHeadM1Aux 8 384 (1 + Nat.pow 2 128 + Nat.pow 2 384) [(256, 128, 0), (128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 1240, offHist := [0, 0, 4, 2, 15, 13, 31, 40, 62, 93, 123, 126, 161, 158, 164, 103, 76, 46, 19, 4, 0, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 166, 331, 370, 255, 96, 21, 1, 0], first18 := 510 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_val 384 (1 + Nat.pow 2 128 + Nat.pow 2 384) 385 headDiag_leaf_43 (by decide) rfl (by apply add_pow2_congr2 <;> rfl), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_val 384 (1 + Nat.pow 2 128 + Nat.pow 2 384) 392 headDiag_leaf_44 (by decide) rfl (by apply add_pow2_congr2 <;> rfl), kDiagBranch_cant (by decide), kDiagBranch_hit_val 384 (1 + Nat.pow 2 128 + Nat.pow 2 384) 416 headDiag_leaf_45 (by decide) rfl (by apply add_pow2_congr2 <;> rfl), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_val 384 (1 + Nat.pow 2 128 + Nat.pow 2 384) 896 headDiag_leaf_46 (by decide) rfl (by apply add_pow2_congr2 <;> rfl)]
  rfl

private theorem headDiag_node_17 : kDiagHeadM1Aux 9 128 (1 + Nat.pow 2 128) [(128, 0, 0)] HeadDiagAcc.zero =
    { totalExts := 5580, offHist := [0, 0, 10, 5, 35, 37, 100, 132, 272, 367, 522, 587, 688, 716, 687, 588, 411, 263, 120, 34, 6, 0, 0], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 402, 1165, 1804, 1342, 618, 217, 31, 1], first18 := 2439 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 128 (1 + Nat.pow 2 128) 129 headDiag_node_13 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 128 (1 + Nat.pow 2 128) 136 headDiag_node_14 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 128 (1 + Nat.pow 2 128) 160 headDiag_node_15 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_val 128 (1 + Nat.pow 2 128) 384 headDiag_node_16 (by decide) rfl (by apply add_pow2_congr <;> rfl), kDiagBranch_cant (by decide)]
  rfl

theorem headDiagAll : kDiagHeadM1Aux 10 0 (1) [] HeadDiagAcc.zero =
    { totalExts := 16451, offHist := [0, 0, 22, 20, 102, 133, 349, 446, 767, 1027, 1428, 1702, 1925, 2049, 2004, 1714, 1247, 824, 436, 193, 55, 7, 1], chainHist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1098, 3472, 5160, 3961, 1957, 687, 110, 6], first18 := 7484 } := by
  rw [kDiagHeadM1_unfold, headDescs_foldl_eq]
  rw [kDiagBranch_hit_eq 0 1 1 headDiag_node_04 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide), kDiagBranch_hit_eq 0 1 8 headDiag_node_08 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 0 1 32 headDiag_node_12 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_hit_eq 0 1 128 headDiag_node_17 (by decide) rfl, kDiagBranch_cant (by decide), kDiagBranch_cant (by decide)]
  rfl

end FenceLexCounterexample.MaxLeanKernel
