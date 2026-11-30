/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Pure-Kernel Bitmask LCD Evaluator for `headFence = F(2, 1, 1, 1, 1, 1, 2)`

This module has **zero Mathlib imports** so that the 28 parallel pure-kernel chunk modules
(`HeadChunks/M1_01.lean` .. `M1_14.lean` and `HeadChunks/M2_01.lean` .. `M2_14.lean`) can be
verified by Lean's pure kernel (`decide +kernel`) with minimal startup overhead and maximum
parallelism. Soundness linking `checkAllM1` and `checkAllM2` to `lcd mode headFence L` is proved
in `FenceLexCounterexample.HeadBridge` and assembled in `FenceLexCounterexample.HeadCounterexample`.
-/

@[expose] public section

namespace FenceLexCounterexample.HeadKernel

/-- Descriptor `(pow2, lo1, lo2)` of an element `e ∈ Fin n` in a fence poset:
`pow2 = 2^e`, and `lo1, lo2` are `2^u` for the lower cover(s) `u <· e` (or `0` if absent). -/
abbrev ElemDesc := Nat × Nat × Nat

/-- Element descriptors for `headFence = F(2, 1, 1, 1, 1, 1, 2)` (`0<1<2>3<4>5<6>7<8<9`). -/
def headDescs : List ElemDesc :=
  [ (1, 0, 0),
    (2, 1, 0),
    (4, 2, 8),
    (8, 0, 0),
    (16, 8, 32),
    (32, 0, 0),
    (64, 32, 128),
    (128, 0, 0),
    (256, 128, 0),
    (512, 256, 0) ]

/-- Order-ideal bitmasks of `headFence` for ranks `2`, `3`, and `4`. -/
def headByRank24 : List (List Nat) :=
  [ [3, 9, 33, 40, 129, 136, 160, 384],
    [11, 35, 41, 56, 131, 137, 161, 168, 224, 385, 392, 416, 896],
    [15, 43, 57, 139, 163, 169, 184, 225, 232, 387, 393, 417, 424, 480, 897, 904, 928] ]

/-- Test whether ideal mask `m` is marked used in the bitset `used : Nat`. -/
@[inline] def usedBit (used m : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div used (Nat.pow 2 m)) 2) 1

/-- Check lower-cover prerequisites for element descriptor `d` against ideal mask `cur`. -/
@[inline] def hasLo (cur : Nat) (d : ElemDesc) : Bool :=
  (Nat.beq d.2.1 0 || Nat.beq (Nat.mod (Nat.div cur d.2.1) 2) 1) &&
  (Nat.beq d.2.2 0 || Nat.beq (Nat.mod (Nat.div cur d.2.2) 2) 1)

/-- Test whether element `d` can be added to order-ideal bitmask `cur` to form an upper cover. -/
@[inline] def canAddDesc (cur : Nat) (d : ElemDesc) : Bool :=
  Nat.beq (Nat.mod (Nat.div cur d.1) 2) 0 && hasLo cur d

/-- Filter `scanOrder` to elements not yet present in `cur`. -/
def filterNotIn (cur : Nat) : List ElemDesc → List ElemDesc
  | [] => []
  | d :: rest =>
    if Nat.beq (Nat.mod (Nat.div cur d.1) 2) 0 then d :: filterNotIn cur rest
    else filterNotIn cur rest

/-- Remove the first descriptor with power `p` from a descriptor list. -/
def removePow (p : Nat) : List ElemDesc → List ElemDesc
  | [] => []
  | d :: rest => if Nat.beq d.1 p then rest else d :: removePow p rest

/-- Find the first unused upper cover in `remScan` (whose elements are all absent from `cur`)
and return both the new ideal mask and the remaining scan list with the added element removed. -/
def popAddableCover (cur used : Nat) :
    List ElemDesc → List ElemDesc → Option (Nat × List ElemDesc)
  | [], _ => none
  | d :: rest, revSkipped =>
    if hasLo cur d then
      let nxt := cur + d.1
      if !usedBit used nxt then some (nxt, revSkipped.reverseAux rest)
      else popAddableCover cur used rest (d :: revSkipped)
    else popAddableCover cur used rest (d :: revSkipped)

/-- Greedily extend a saturated chain upward from `cur` at rank `top` using the shrinking
remaining-element scan list `remScan`. -/
def extendRem : Nat → Nat → Nat → Nat → List ElemDesc → Nat × Nat
  | 0, _, top, used, _ => (top, used)
  | fuel + 1, cur, top, used, remScan =>
    match popAddableCover cur used remScan [] with
    | none => (top, used)
    | some (nxt, remScan') => extendRem fuel nxt (top + 1) (used + Nat.pow 2 nxt) remScan'

/-- Integer 0/1-word key `lexKey` of ideal mask `m` with respect to element list `order`. -/
def lexKeyPows : List ElemDesc → Nat → Nat → Nat
  | [], _, acc => acc
  | (p, _, _) :: rest, m, acc =>
    lexKeyPows rest m (acc * 2 + Nat.mod (Nat.div m p) 2)

/-- Filter a rank bucket to unused ideals and precompute each ideal's `lexKeyPows`. -/
def keyBucket (order : List ElemDesc) (used : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | m :: rest =>
    if usedBit used m then keyBucket order used rest
    else (m, lexKeyPows order m 0) :: keyBucket order used rest

/-- Select the lex-minimum unused ideal from a keyed rank bucket (Mode 1 = largest key,
Mode 2 = smallest key) and return the remaining unused entries. -/
def pickFromKeyed (isMode1 : Bool) (used : Nat) :
    List (Nat × Nat) → Option (Nat × Nat) → List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [], none, _ => none
  | [], some (bm, _), kept => some (bm, kept)
  | (m, k) :: rest, best, kept =>
    if usedBit used m then
      pickFromKeyed isMode1 used rest best kept
    else
      match best with
      | none => pickFromKeyed isMode1 used rest (some (m, k)) kept
      | some (bm, bk) =>
        if (if isMode1 then Nat.blt bk k else Nat.blt k bk) then
          pickFromKeyed isMode1 used rest (some (m, k)) ((bm, bk) :: kept)
        else
          pickFromKeyed isMode1 used rest (some (bm, bk)) ((m, k) :: kept)

/-- Process all unused rank-1 singletons in `scanOrder` order (`d.2.1 = 0` characterizes minimal
elements of `headFence`); return `none` immediately if any rank-1 chain has `topRank ≠ 9`. -/
def checkRank1 (scanOrder : List ElemDesc) : List ElemDesc → Nat → Option Nat
  | [], used => some used
  | d :: rest, used =>
    if Nat.beq d.2.1 0 && !usedBit used d.1 then
      let (top, used') := extendRem 9 d.1 1 (used + Nat.pow 2 d.1) (removePow d.1 scanOrder)
      if !Nat.beq top 9 then none
      else checkRank1 scanOrder rest used'
    else checkRank1 scanOrder rest used

/-- Advance to the minimum non-exhausted rank bucket `≥ r` and pick its lex-min unused ideal. -/
def findNextRank (isMode1 : Bool) (order : List ElemDesc) (used : Nat) :
    Nat → List (Nat × Nat) → List (List Nat) →
    Option (Nat × Nat × List (Nat × Nat) × List (List Nat))
  | r, curKeyed, restBuckets =>
    match pickFromKeyed isMode1 used curKeyed none [] with
    | some (start, remKeyed) => some (r, start, remKeyed, restBuckets)
    | none =>
      match restBuckets with
      | [] => none
      | nextRaw :: tail =>
        findNextRank isMode1 order used (r + 1) (keyBucket order used nextRaw) tail

/-- Run greedy LCD from rank `≥ 2`, returning `true` upon encountering a chain with
`botRank + topRank ≠ 10`. -/
def checkFailsSCDAux (isMode1 : Bool) (order scanOrder : List ElemDesc) :
    Nat → Nat → List (Nat × Nat) → List (List Nat) → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, r, curKeyed, restBuckets, used =>
    match findNextRank isMode1 order used r curKeyed restBuckets with
    | none => false
    | some (r', start, remKeyed, restBuckets') =>
      let (top, used') :=
        extendRem (10 - r') start r' (used + Nat.pow 2 start) (filterNotIn start scanOrder)
      if !Nat.beq (r' + top) 10 then true
      else checkFailsSCDAux isMode1 order scanOrder fuel r' remKeyed restBuckets' used'

/-- Mode-1 SCD refutation check for a single linear extension `order` with prefix-chain bitmask
`prefUsed`. -/
def checkFailsM1 (order : List ElemDesc) (prefUsed : Nat) : Bool :=
  match checkRank1 order order prefUsed with
  | none => true
  | some used1 =>
    checkFailsSCDAux true order order 16 2
      (keyBucket order used1 [3, 9, 33, 40, 129, 136, 160, 384]) headByRank24.tail used1

/-- Mode-2 SCD refutation check for a single linear extension given in reversed order `revOrder`
(= `scanOrder`, avoiding reversal whenever rank 0 or rank 1 already fails SCD). -/
def checkFailsM2 (revOrder : List ElemDesc) : Bool :=
  let (top0, used0) := extendRem 10 0 0 1 revOrder
  if !Nat.beq top0 10 then true
  else
    match checkRank1 revOrder revOrder used0 with
    | none => true
    | some used1 =>
      let order := revOrder.reverse
      checkFailsSCDAux false order revOrder 16 2
        (keyBucket order used1 [3, 9, 33, 40, 129, 136, 160, 384]) headByRank24.tail used1

/-- Exhaustive pure-kernel Mode-1 linear-extension enumerator for `headFence`. -/
def checkAllM1 : Nat → Nat → Nat → List ElemDesc → Bool
  | 0, _, prefUsed, revPref => checkFailsM1 revPref.reverse prefUsed
  | rem + 1, placed, prefUsed, revPref =>
    headDescs.all fun d =>
      if canAddDesc placed d then
        let placed' := placed + d.1
        checkAllM1 rem placed' (prefUsed + Nat.pow 2 placed') (d :: revPref)
      else true

/-- Exhaustive pure-kernel Mode-2 linear-extension enumerator for `headFence`. -/
def checkAllM2 : Nat → Nat → List ElemDesc → Bool
  | 0, _, revPref => checkFailsM2 revPref
  | rem + 1, placed, revPref =>
    headDescs.all fun d =>
      if canAddDesc placed d then
        checkAllM2 rem (placed + d.1) (d :: revPref)
      else true

end FenceLexCounterexample.HeadKernel
