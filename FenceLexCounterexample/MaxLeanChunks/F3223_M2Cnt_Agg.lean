/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_01
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_02
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_03
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_04
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_05
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_06
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_07
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_08
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_09
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_10
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_11
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_12
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_13

/-!
# Aggregator `F3223_M2Cnt_Agg`: Exact Half-Count `299` (`598` Full) for `F(3,2,2,3)` Mode-2 BCDs

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

private theorem f3223_map_sum (f : ElemDesc → Nat) :
    (f3223Descs.map f).sum =
      f (1, 0, 0) + (f (2, 1, 0) + (f (4, 2, 0) + (f (8, 4, 16) + (f (16, 0, 32) +
      (f (32, 0, 0) + (f (64, 32, 0) + (f (128, 64, 256) + (f (256, 0, 512) +
      (f (512, 0, 1024) + (f (1024, 0, 0) + 0)))))))))) := rfl

private theorem kCountBranch_hit_eq (placed : Nat) {isMode1 symHalf : Bool} {n : Nat} {g : CDGoal}
    {descs : List ElemDesc} {byRank : List (List Nat)} {fuel lastPow rem m' v : Nat}
    {revPref : List ElemDesc} {d : ElemDesc}
    (hv : kCountGoodAux isMode1 symHalf n g descs byRank fuel lastPow rem m' (d :: revPref) = v)
    (hc : canAddDesc placed d = true)
    (hs : (symHalf && Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0) = false)
    (hm : placed + d.1 = m') :
    kCountBranch isMode1 symHalf n g descs byRank fuel lastPow rem placed revPref d = v := by
  apply kCountBranch_hit hc hs
  rw [hm]
  exact hv

private theorem f3223M2Cnt_node_00 : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 9 3 [(2, 1, 0), (1, 0, 0)] = 66 := by
  rw [kCountGood_unfold, f3223_map_sum]
  rw [kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 3 f3223M2Cnt_leaf_00 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 3 f3223M2Cnt_leaf_01 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 3 f3223M2Cnt_leaf_02 (by decide) (by decide) rfl]

private theorem f3223M2Cnt_node_01 : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 9 33 [(32, 0, 0), (1, 0, 0)] = 54 := by
  rw [kCountGood_unfold, f3223_map_sum]
  rw [kCountBranch_cant (by decide), kCountBranch_hit_eq 33 f3223M2Cnt_leaf_03 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 33 f3223M2Cnt_leaf_04 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_hit_eq 33 f3223M2Cnt_leaf_05 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 33 f3223M2Cnt_leaf_06 (by decide) (by decide) rfl]

private theorem f3223M2Cnt_node_02 : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 9 1025 [(1024, 0, 0), (1, 0, 0)] = 69 := by
  rw [kCountGood_unfold, f3223_map_sum]
  rw [kCountBranch_cant (by decide), kCountBranch_hit_eq 1025 f3223M2Cnt_leaf_07 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 1025 f3223M2Cnt_leaf_08 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 1025 f3223M2Cnt_leaf_09 (by decide) (by decide) rfl, kCountBranch_cant (by decide)]

private theorem f3223M2Cnt_node_03 : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 10 1 [(1, 0, 0)] = 189 := by
  rw [kCountGood_unfold, f3223_map_sum]
  rw [kCountBranch_cant (by decide), kCountBranch_hit_eq 1 f3223M2Cnt_node_00 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 1 f3223M2Cnt_node_01 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 1 f3223M2Cnt_node_02 (by decide) (by decide) rfl]

private theorem f3223M2Cnt_node_04 : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 9 33 [(1, 0, 0), (32, 0, 0)] = 35 := by
  rw [kCountGood_unfold, f3223_map_sum]
  rw [kCountBranch_cant (by decide), kCountBranch_hit_eq 33 f3223M2Cnt_leaf_10 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 33 f3223M2Cnt_leaf_11 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_hit_eq 33 f3223M2Cnt_leaf_12 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 33 f3223M2Cnt_leaf_13 (by decide) (by decide) rfl]

private theorem f3223M2Cnt_node_05 : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 10 32 [(32, 0, 0)] = 110 := by
  rw [kCountGood_unfold, f3223_map_sum]
  rw [kCountBranch_hit_eq 32 f3223M2Cnt_node_04 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 32 f3223M2Cnt_leaf_14 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_hit_eq 32 f3223M2Cnt_leaf_15 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_sym (by decide)]

theorem f3223M2HalfCount : kCountGoodAux false true 11 .bcd f3223Descs f3223ByRankAll 97 1024 11 0 [] = 299 := by
  rw [kCountGood_unfold, f3223_map_sum]
  rw [kCountBranch_hit_eq 0 f3223M2Cnt_node_03 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_hit_eq 0 f3223M2Cnt_node_05 (by decide) (by decide) rfl, kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_cant (by decide), kCountBranch_sym (by decide)]

end FenceLexCounterexample.MaxLeanKernel
