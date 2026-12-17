module

public import FenceLexCounterexample.HeadKernel
import FenceLexCounterexample.HeadChunks -- serialize CI lake build RAM

/-!
# Zero-Mathlib Pure-Kernel Engine for Max-Lean Hardening of `FenceLexCounterexample`

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Extends `FenceLexCounterexample.HeadKernel` (zero Mathlib imports) with general pure-kernel
checkers for arbitrary rising-first fences `F(α)`:
1. Exact edge-by-edge DP order-ideal generator `kGenIdeals`, rank bucketing `kByRank`, and
   element descriptor generator `kFenceDescs` directly from a composition `α : List Nat`.
2. Exact Oğuz–Ravichandran Theorem 1.2 target classifier `kTheorem12Goal` and rank-sequence
   interlacing verifier `kCheckInterlacing`.
3. General full-LCD witness verifier `kCheckWitness` and batch verifier `kCheckWitnessBatch`
   (matching `HeadBridge.runFullLCD` definitionally).
4. General exhaustive linear-extension refutation engines `kCheckAllM1`, `kCheckAllM2`, and
   palindromic half-symmetry engine `kCheckAllM1Sym` / `kCountGoodM2Sym`.
5. Exact Mode-1 diagnostic accumulator `kDiagHeadM1` for all `16,451` linear extensions of
   `headFence = F(2, 1, 1, 1, 1, 1, 2)`.
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

/-- Target chain-decomposition class prescribed by Oğuz–Ravichandran Theorem 1.2. -/
inductive CDGoal where
  | scd
  | bcd
  | tcd
  deriving DecidableEq

/-- Flip `bcd ↔ tcd` while preserving `scd` (recursive case of Theorem 1.2). -/
@[inline] def flipBT : CDGoal → CDGoal
  | .scd => .scd
  | .bcd => .tcd
  | .tcd => .bcd

/-- Check whether a saturated chain with rank interval `[u, v]` satisfies target `g` at size `n`. -/
@[inline] def goalOk (n : Nat) (g : CDGoal) (u v : Nat) : Bool :=
  match g with
  | .scd => Nat.beq (u + v) n
  | .bcd => Nat.beq (u + v) n || Nat.beq (u + v + 1) n
  | .tcd => Nat.beq (u + v) n || Nat.beq (u + v) (n + 1)

/-- Rising-first edge directions auxiliary (matching `Basic.fenceEdgeDirsAux`). -/
def kEdgeDirsAux : List Nat → Bool → List Bool
  | [], _ => []
  | a :: rest, up => List.replicate a up ++ kEdgeDirsAux rest (!up)

/-- Rising-first edge directions of `F(α)` (matching `Basic.fenceEdgeDirs`). -/
def kEdgeDirs (α : List Nat) : List Bool :=
  kEdgeDirsAux α true

/-- Orientation of edge `(k, k + 1)` from `dirs` (`true` = rising `k < k + 1`). -/
@[inline] def kEdgeUp (dirs : List Bool) (k : Nat) : Bool :=
  (dirs[k]?).getD false

/-- Recursive Oğuz–Ravichandran Theorem 1.2 target classification. -/
def kTheorem12GoalAux : Nat → List Nat → CDGoal
  | 0, _ => .scd
  | _ + 1, [] => .scd
  | _ + 1, [_] => .scd
  | fuel + 1, a :: rest =>
    if Nat.beq ((rest.length + 1) % 2) 0 then .bcd
    else
      match rest.reverse with
      | [] => .scd
      | b :: midRev =>
        if Nat.blt b a then .bcd
        else if Nat.blt a b then .tcd
        else flipBT (kTheorem12GoalAux fuel midRev.reverse)

/-- Oğuz–Ravichandran Theorem 1.2 target (`scd`, `bcd`, or `tcd`) for composition `α`. -/
def kTheorem12Goal (α : List Nat) : CDGoal :=
  kTheorem12GoalAux α.length α

/-- Generate element descriptors `(2^k, lo1, lo2)` directly from edge directions `dirs`. -/
def kFenceDescsFromDirs (dirs : List Bool) : List ElemDesc :=
  let m := dirs.length
  (List.range (m + 1)).map fun k =>
    let pow2 := Nat.pow 2 k
    let lo1 := if Nat.blt 0 k && kEdgeUp dirs (k - 1) then Nat.pow 2 (k - 1) else 0
    let lo2 := if Nat.blt k m && !kEdgeUp dirs k then Nat.pow 2 (k + 1) else 0
    (pow2, lo1, lo2)

/-- Generate element descriptors for `fencePoset α`. -/
def kFenceDescs (α : List Nat) : List ElemDesc :=
  kFenceDescsFromDirs (kEdgeDirs α)

/-- One DP step extending all current prefix order ideals along edge `k → k + 1` with `pow = 2^(k+1)`. -/
def kGenIdealsStep (pow : Nat) (up : Bool) :
    List (Nat × Nat × Bool) → List (Nat × Nat × Bool)
  | [] => []
  | (m, r, prev) :: rest =>
    if up then
      if prev then (m, r, false) :: (m + pow, r + 1, true) :: kGenIdealsStep pow up rest
      else (m, r, false) :: kGenIdealsStep pow up rest
    else
      if prev then (m + pow, r + 1, true) :: kGenIdealsStep pow up rest
      else (m, r, false) :: (m + pow, r + 1, true) :: kGenIdealsStep pow up rest

/-- Iterate `kGenIdealsStep` across all edges of `dirs`. -/
def kGenIdealsLoop : List Bool → Nat → List (Nat × Nat × Bool) → List (Nat × Nat × Bool)
  | [], _, cur => cur
  | up :: rest, pow, cur => kGenIdealsLoop rest (pow * 2) (kGenIdealsStep pow up cur)

/-- Exact list of `(idealMask, rank)` pairs for all order ideals of `fencePoset α` via edge-by-edge DP. -/
def kGenIdeals (α : List Nat) : List (Nat × Nat) :=
  (kGenIdealsLoop (kEdgeDirs α) 2 [(0, 0, false), (1, 1, true)]).map fun t => (t.1, t.2.1)

/-- Exact rank-bucket table `[rank 0, ..., rank n]` of ideal masks for `fencePoset α`. -/
def kByRank (α : List Nat) : List (List Nat) :=
  let ideals := kGenIdeals α
  (List.range (α.sum + 2)).map fun r =>
    (ideals.filter fun p => Nat.beq p.2 r).map Prod.fst

/-- Exact rank-count sequence `[r_0, ..., r_n]` of `L(α)`. -/
def kRankSeq (α : List Nat) : List Nat :=
  (kByRank α).map List.length

/-- Check whether rank sequence `rs` of length `n + 1` is symmetric (`r_k = r_{n-k}`). -/
def kIsSymRanks (rs : List Nat) : Bool :=
  let n := rs.length - 1
  (List.range (n + 1)).all fun k => Nat.beq (rs.getD k 0) (rs.getD (n - k) 0)

/-- Check bottom-interlacing: `r_n ≤ r_0 ≤ r_{n-1} ≤ r_1 ≤ ...`. -/
def kIsBotInterlacing (rs : List Nat) : Bool :=
  let n := rs.length - 1
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | fuel + 1, k =>
      let hi := n - k
      if Nat.blt hi k then true
      else if Nat.beq hi k then true
      else
        let rLo := rs.getD k 0
        let rHi := rs.getD hi 0
        let ok1 := !Nat.blt rLo rHi
        let ok2 :=
          if Nat.blt (k + 1) hi then !Nat.blt (rs.getD (hi - 1) 0) rLo
          else if Nat.beq (k + 1) hi then true
          else true
        ok1 && ok2 && go fuel (k + 1)
  go (n + 1) 0

/-- Check top-interlacing: `r_0 ≤ r_n ≤ r_1 ≤ r_{n-1} ≤ ...`. -/
def kIsTopInterlacing (rs : List Nat) : Bool :=
  kIsBotInterlacing rs.reverse

/-- Check that `kRankSeq α` satisfies the exact interlacing class prescribed by `kTheorem12Goal α`. -/
def kCheckInterlacing (α : List Nat) : Bool :=
  let rs := kRankSeq α
  match kTheorem12Goal α with
  | .scd => kIsSymRanks rs
  | .bcd => kIsBotInterlacing rs
  | .tcd => kIsTopInterlacing rs

/-- Generate all compositions of `m` (each part `≥ 1`, summing to `m`) in lexicographic order. -/
def kCompsAux : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => [[]]
  | fuel + 1, m + 1 =>
    (List.range (m + 1)).flatMap fun j =>
      let part := j + 1
      (kCompsAux fuel (m + 1 - part)).map (part :: ·)

/-- All `2^(m-1)` compositions of `m ≥ 1` (corresponding to fences on `n = m + 1` elements). -/
def kComps (m : Nat) : List (List Nat) :=
  kCompsAux m m

/-! ## Section 2: Full-LCD Runner and Linear-Extension Witness Verifier -/

/-- Run complete bitmask LCD and return `(botRank, topRank)` intervals of all chains
(definitionally identical to `HeadBridge.runFullLCDAux`). -/
def kFullLCDAux (isMode1 : Bool) (n : Nat) (order scanOrder : List ElemDesc) :
    Nat → Nat → List (Nat × Nat) → List (List Nat) → Nat → List (Nat × Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, r, curKeyed, restBuckets, used =>
    match findNextRank isMode1 order used r curKeyed restBuckets with
    | none => []
    | some (r', start, remKeyed, restBuckets') =>
      let (top, used') :=
        extendRem (n - r') start r' (used + Nat.pow 2 start) (filterNotIn start scanOrder)
      (r', top) :: kFullLCDAux isMode1 n order scanOrder fuel r' remKeyed restBuckets' used'

/-- Complete bitmask LCD runner starting from rank buckets `byRank` (`r = 0..n`). -/
def kFullLCD (isMode1 : Bool) (n : Nat) (byRank : List (List Nat)) (order : List ElemDesc)
    (fuel : Nat) : List (Nat × Nat) :=
  let scanOrder := if isMode1 then order else order.reverse
  match byRank with
  | [] => []
  | b0 :: rest =>
    kFullLCDAux isMode1 n order scanOrder fuel 0 (keyBucket order 0 b0) rest 0

/-- Find the position of `x` in `l`, returning `l.length` if absent. -/
def kIdxOf (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => if Nat.beq a x then 0 else 1 + kIdxOf x rest

/-- Check that `inv` is a valid permutation of `0..n-1` and a linear extension of `fencePoset α`. -/
def kCheckLinExt (α : List Nat) (inv : List Nat) : Bool :=
  let m := α.sum
  let n := m + 1
  let dirs := kEdgeDirs α
  Nat.beq inv.length n &&
  (List.range n).all (fun e => Nat.blt (kIdxOf e inv) n) &&
  (List.range m).all fun i =>
    let pi := kIdxOf i inv
    let pi1 := kIdxOf (i + 1) inv
    if kEdgeUp dirs i then Nat.blt pi pi1 else Nat.blt pi1 pi

/-- Build `order : List ElemDesc` from `descs` and `inv : List Nat`. -/
def kOrderFromInv (descs : List ElemDesc) (inv : List Nat) : List ElemDesc :=
  inv.map fun e => descs.getD e (0, 0, 0)

/-- Verify a single positive linear-extension witness `(α, inv)` for `mode` against `kTheorem12Goal α`. -/
def kCheckWitness (isMode1 : Bool) (α : List Nat) (inv : List Nat) : Bool :=
  let n := α.sum + 1
  let ideals := kGenIdeals α
  let byRank := (List.range (n + 1)).map fun r =>
    (ideals.filter fun p => Nat.beq p.2 r).map Prod.fst
  let descs := kFenceDescs α
  let g := kTheorem12Goal α
  kCheckLinExt α inv &&
  (kFullLCD isMode1 n byRank (kOrderFromInv descs inv) ideals.length).all fun p =>
    goalOk n g p.1 p.2

/-- Batch-verify a list of `(α, inv)` positive witnesses for `mode`. -/
def kCheckWitnessBatch (isMode1 : Bool) (entries : List (List Nat × List Nat)) : Bool :=
  entries.all fun entry => kCheckWitness isMode1 entry.1 entry.2

/-! ## Section 3: General Exhaustive Refutation Engine (Arbitrary Fence & Goal) -/

/-- Process all unused rank-1 singletons in `scanOrder` order (`d.2.1 = 0 ∧ d.2.2 = 0` characterizes
minimal elements of any fence); return `none` immediately if any rank-1 chain violates `goalOk n g`. -/
def kCheckRank1 (n : Nat) (g : CDGoal) (scanOrder : List ElemDesc) :
    List ElemDesc → Nat → Option Nat
  | [], used => some used
  | d :: rest, used =>
    if Nat.beq d.2.1 0 && Nat.beq d.2.2 0 && !usedBit used d.1 then
      let (top, used') := extendRem (n - 1) d.1 1 (used + Nat.pow 2 d.1) (removePow d.1 scanOrder)
      if !goalOk n g 1 top then none
      else kCheckRank1 n g scanOrder rest used'
    else kCheckRank1 n g scanOrder rest used

/-- Run greedy LCD from rank `≥ 2`, returning `true` immediately upon encountering a chain
violating `goalOk n g r' top`. Running out of fuel or buckets returns `false` (no false positives). -/
def kCheckFailsAux (isMode1 : Bool) (n : Nat) (g : CDGoal) (order scanOrder : List ElemDesc) :
    Nat → Nat → List (Nat × Nat) → List (List Nat) → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, r, curKeyed, restBuckets, used =>
    match findNextRank isMode1 order used r curKeyed restBuckets with
    | none => false
    | some (r', start, remKeyed, restBuckets') =>
      let (top, used') :=
        extendRem (n - r') start r' (used + Nat.pow 2 start) (filterNotIn start scanOrder)
      if !goalOk n g r' top then true
      else kCheckFailsAux isMode1 n g order scanOrder fuel r' remKeyed restBuckets' used'

/-- General Mode-1 refutation check for a single linear extension `order` with rank-0 prefix bitset `prefUsed`.
`byRank2` holds `[rank 2, rank 3, ...]`. -/
def kCheckFailsM1 (n : Nat) (g : CDGoal) (byRank2 : List (List Nat)) (fuel : Nat)
    (order : List ElemDesc) (prefUsed : Nat) : Bool :=
  match kCheckRank1 n g order order prefUsed with
  | none => true
  | some used1 =>
    match byRank2 with
    | [] => false
    | b2 :: tail =>
      kCheckFailsAux true n g order order fuel 2 (keyBucket order used1 b2) tail used1

/-- General Mode-2 refutation check for a single linear extension given in reversed order `revOrder`. -/
def kCheckFailsM2 (n : Nat) (g : CDGoal) (byRank2 : List (List Nat)) (fuel : Nat)
    (revOrder : List ElemDesc) : Bool :=
  let (top0, used0) := extendRem n 0 0 1 revOrder
  if !goalOk n g 0 top0 then true
  else
    match kCheckRank1 n g revOrder revOrder used0 with
    | none => true
    | some used1 =>
      let order := revOrder.reverse
      match byRank2 with
      | [] => false
      | b2 :: tail =>
        kCheckFailsAux false n g order revOrder fuel 2 (keyBucket order used1 b2) tail used1

/-- Exhaustive Mode-1 linear-extension refutation over all completions of a prefix. -/
def kCheckAllM1 (n : Nat) (g : CDGoal) (descs : List ElemDesc) (byRank2 : List (List Nat))
    (fuel : Nat) : Nat → Nat → Nat → List ElemDesc → Bool
  | 0, _, prefUsed, revPref => kCheckFailsM1 n g byRank2 fuel revPref.reverse prefUsed
  | rem + 1, placed, prefUsed, revPref =>
    descs.all fun d =>
      if canAddDesc placed d then
        let placed' := placed + d.1
        kCheckAllM1 n g descs byRank2 fuel rem placed' (prefUsed + Nat.pow 2 placed') (d :: revPref)
      else true

/-- Exhaustive Mode-1 linear-extension refutation restricted to the symmetry half `L(0) < L(n - 1)`
(skipping placement of `lastPow = 2^(n-1)` whenever bit 0 of `placed` is 0). -/
def kCheckAllM1Sym (n : Nat) (g : CDGoal) (descs : List ElemDesc) (byRank2 : List (List Nat))
    (fuel lastPow : Nat) : Nat → Nat → Nat → List ElemDesc → Bool
  | 0, _, prefUsed, revPref => kCheckFailsM1 n g byRank2 fuel revPref.reverse prefUsed
  | rem + 1, placed, prefUsed, revPref =>
    descs.all fun d =>
      if canAddDesc placed d then
        if Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0 then true
        else
          let placed' := placed + d.1
          kCheckAllM1Sym n g descs byRank2 fuel lastPow rem placed'
            (prefUsed + Nat.pow 2 placed') (d :: revPref)
      else true

/-- Exhaustive Mode-2 linear-extension refutation over all completions of a prefix. -/
def kCheckAllM2 (n : Nat) (g : CDGoal) (descs : List ElemDesc) (byRank2 : List (List Nat))
    (fuel : Nat) : Nat → Nat → List ElemDesc → Bool
  | 0, _, revPref => kCheckFailsM2 n g byRank2 fuel revPref
  | rem + 1, placed, revPref =>
    descs.all fun d =>
      if canAddDesc placed d then
        kCheckAllM2 n g descs byRank2 fuel rem (placed + d.1) (d :: revPref)
      else true

/-! ## Section 4: Exact Counting & `headFence` Diagnostic Accumulators -/

/-- Exact count of linear extensions in a prefix subtree whose full LCD satisfies `goalOk n g`
(restricted to `L(0) < L(n - 1)` when `symHalf = true`). -/
def kCountGoodAux (isMode1 symHalf : Bool) (n : Nat) (g : CDGoal) (descs : List ElemDesc)
    (byRankAll : List (List Nat)) (fuel lastPow : Nat) :
    Nat → Nat → List ElemDesc → Nat
  | 0, _, revPref =>
    let ivs := kFullLCD isMode1 n byRankAll revPref.reverse fuel
    if ivs.all (fun p => goalOk n g p.1 p.2) then 1 else 0
  | rem + 1, placed, revPref =>
    descs.foldl (fun acc d =>
      if canAddDesc placed d then
        if symHalf && Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0 then acc
        else acc + kCountGoodAux isMode1 symHalf n g descs byRankAll fuel lastPow
          rem (placed + d.1) (d :: revPref)
      else acc) 0

/-- Increment position `k` in a `List Nat` histogram. -/
def kBumpAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, a :: rest => (a + 1) :: rest
  | k + 1, a :: rest => a :: kBumpAt k rest

/-- Add two `List Nat` histograms componentwise. -/
def kAddList : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: kAddList xs ys

/-- Diagnostic summary for a subtree of linear extensions of `headFence`:
`(totalExts, offHist[0..22], chainHist[0..26], firstFail18Count)`. -/
structure HeadDiagAcc where
  totalExts : Nat
  offHist : List Nat
  chainHist : List Nat
  first18 : Nat
  deriving DecidableEq, Repr

/-- Zero accumulator for `headFence` Mode-1 diagnostics. -/
def HeadDiagAcc.zero : HeadDiagAcc :=
  { totalExts := 0
    offHist := List.replicate 23 0
    chainHist := List.replicate 27 0
    first18 := 0 }

/-- Merge two `HeadDiagAcc` summaries. -/
def HeadDiagAcc.add (a b : HeadDiagAcc) : HeadDiagAcc :=
  { totalExts := a.totalExts + b.totalExts
    offHist := kAddList a.offHist b.offHist
    chainHist := kAddList a.chainHist b.chainHist
    first18 := a.first18 + b.first18 }

/-- Inspect the full Mode-1 interval list of one linear extension of `headFence`:
returns `(offCount, chainCount, firstOffIs18)`. -/
def kAnalyzeHeadIvs : List (Nat × Nat) → Nat → Nat → Bool → Bool → Nat × Nat × Bool
  | [], off, len, _, is18 => (off, len, is18)
  | (u, v) :: rest, off, len, seenOff, is18 =>
    if Nat.beq (u + v) 10 then
      kAnalyzeHeadIvs rest off (len + 1) seenOff is18
    else
      let is18' := if seenOff then is18 else (Nat.beq u 1 && Nat.beq v 8)
      kAnalyzeHeadIvs rest (off + 1) (len + 1) true is18'

/-- Record one linear extension's intervals into `HeadDiagAcc`. -/
def kRecordHeadIvs (ivs : List (Nat × Nat)) (acc : HeadDiagAcc) : HeadDiagAcc :=
  let (off, len, is18) := kAnalyzeHeadIvs ivs 0 0 false false
  { totalExts := acc.totalExts + 1
    offHist := kBumpAt off acc.offHist
    chainHist := kBumpAt len acc.chainHist
    first18 := if is18 then acc.first18 + 1 else acc.first18 }

/-- Complete rank-bucket table `r = 0..10` of `headFence` (zero-Mathlib copy of `headByRankAll`). -/
def kHeadByRankAll : List (List Nat) :=
  [ [0],
    [1, 8, 32, 128],
    [3, 9, 33, 40, 129, 136, 160, 384],
    [11, 35, 41, 56, 131, 137, 161, 168, 224, 385, 392, 416, 896],
    [15, 43, 57, 139, 163, 169, 184, 225, 232, 387, 393, 417, 424, 480, 897, 904, 928],
    [47, 59, 143, 171, 185, 227, 233, 248, 395, 419, 425, 440, 481, 488, 899, 905, 929, 936, 992],
    [63, 175, 187, 235, 249, 399, 427, 441, 483, 489, 504, 907, 931, 937, 952, 993, 1000],
    [191, 239, 251, 431, 443, 491, 505, 911, 939, 953, 995, 1001, 1016],
    [255, 447, 495, 507, 943, 955, 1003, 1017],
    [511, 959, 1007, 1019],
    [1023] ]

/-- Mode-1 full-LCD runner for `headFence` reusing the precomputed chain-0 prefix `prefUsed`. -/
def kHeadFullLCDM1 (order : List ElemDesc) (prefUsed : Nat) : List (Nat × Nat) :=
  (0, 10) :: kFullLCDAux true 10 order order 104 1
    (keyBucket order prefUsed [1, 8, 32, 128]) kHeadByRankAll.tail.tail prefUsed

/-- Exhaustive Mode-1 diagnostic accumulator over a prefix subtree of `headFence`. -/
def kDiagHeadM1Aux : Nat → Nat → Nat → List ElemDesc → HeadDiagAcc → HeadDiagAcc
  | 0, _, prefUsed, revPref, acc =>
    kRecordHeadIvs (kHeadFullLCDM1 revPref.reverse prefUsed) acc
  | rem + 1, placed, prefUsed, revPref, acc =>
    headDescs.foldl (fun a d =>
      if canAddDesc placed d then
        let placed' := placed + d.1
        kDiagHeadM1Aux rem placed' (prefUsed + Nat.pow 2 placed') (d :: revPref) a
      else a) acc

end FenceLexCounterexample.MaxLeanKernel
