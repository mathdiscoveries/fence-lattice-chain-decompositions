/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.Basic
public import Mathlib.Data.List.OfFn

import Mathlib.Tactic

/-!
# Unconditional All-`(a, d)` Repaired Peel Nested-BCD Theorem for `F(a, 2, 2, d)` (all `(a, d)` family)

Complete, 100% unconditional formalization of the repaired peel bottom-interlacing chain
decomposition (BCD) for every four-part fence `F(a, 2, 2, d)` (`a ≥ 1, d ≥ 1`), incorporating
the Step 3 peeling construction of the companion paper:

1. **Exact ideal coordinate bijection (`peelEquiv a d`):**
   `L(F(a, 2, 2, d)) ≃ PeelCoord a d`, where a coordinate `(a', w)` consists of an ideal
   `w = (m, core)` of the right sub-fence `F' = {M1, V, M2, Q, e₁, ..., e_d}` (`|W| = 5d + 7`)
   and a left-segment prefix length `a' ≤ a + [M1 ∈ w]`.
   Yields exact ideal counts `|L(F(a, 2, 2, d))| = 5ad + 7a + 7d + 10` and
   `|L(F(k, 2, 2, k))| = 5k² + 14k + 10`.
2. **Repaired Hook-Grid Decomposition (`WChain.allHooks`):**
   Over a saturated chain `c` of length `q + 1` in `W` with height function `hi t = a + [c_t ∈ W1]`
   and base height `H = hi 0` (so `H = a + 1` whenever `c_0 ∈ W1`, providing the extra hook
   `i = a + 1` needed for `S1, S2` when `d ≥ a + 2`), hooks `i = 0, ..., min H q` partition
   `{(a', t) | t ≤ q ∧ a' ≤ hi t}` via the unique hook-index map `i = min a' (q - t)` **provided**
   `c` satisfies the hook-coverage condition `WChain.HookCoverCond a`
   (`∀ t ≤ q, H < hi t → q - t ≤ H`, i.e., `q - t ≤ H` whenever the grid height exceeds `H`),
   as explicitly required by `allHooks_covers`. Each concrete chain family in the partition of `W`
   (`X, Y, Z, S1, S2` for `d ≥ 2`; `X, Y, S` for `d = 1`) discharges `HookCoverCond a` before
   applying `allHooks_covers` via `build_peel_bcd`.
   We also explicitly prove `unrepaired_step3_misses_point`: omitting `i = a + 1` on `S1`
   misses `(a + 1, (0, Core.cVM1))` whenever `d ≥ a + 2`.
3. **Complete Partition of `W` (`X, Y, Z, S1, S2` for `d ≥ 2`; `X, Y, S` for `d = 1`)**
   combined with `a ≥ 2`, the reversal isomorphism `fencePosetReverseIso` for `a = 1, d ≥ 2`,
   and an explicit 6-chain BCD for `F(1, 2, 2, 1)`.
4. **Headline Theorem (`exists_bcd_and_ncd_F_a22d`):**
   `∀ a d : ℕ, 1 ≤ a → 1 ≤ d → ∃ cd : ChainDecomp (fencePoset [a, 2, 2, d]), IsBCD cd ∧ IsNCD cd`
   (settling Conjecture 1.5 unconditionally for the entire infinite two-parameter family
   `F(a, 2, 2, d)`, including all `F(k, 2, 2, k)` for `k ≥ 1`).
-/

@[expose] public section

namespace FenceLexCounterexample

open Finset

/-! ## Section 1: Edge Structure & Coordinate Bijection `PeelCoord a d ≃ OrderIdeal F(a,2,2,d)` -/

theorem sum_a22d (a d : ℕ) : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := by
  simp only [List.sum_cons, List.sum_nil]
  omega

theorem fenceEdgeDirs_a22d (a d : ℕ) :
    fenceEdgeDirs [a, 2, 2, d] =
      List.replicate a true ++ [false, false, true, true] ++ List.replicate d false := by
  simp [fenceEdgeDirs, fenceEdgeDirsAux, List.replicate_succ, List.append_assoc]

theorem fenceEdgeUp_a22d_lt_a (a d k : ℕ) (hk : k < a) :
    fenceEdgeUp [a, 2, 2, d] k = true := by
  unfold fenceEdgeUp
  rw [fenceEdgeDirs_a22d]
  have h1 : k < (List.replicate a true ++ [false, false, true, true]).length := by simp; omega
  have h2 : k < (List.replicate a true ++ [false, false, true, true] ++ List.replicate d false).length := by
    simp; omega
  rw [List.getElem?_eq_getElem h2, Option.getD_some,
    List.getElem_append_left h1, List.getElem_append_left (by simp; omega), List.getElem_replicate]

theorem fenceEdgeUp_a22d_mid1 (a d k : ℕ) (hk1 : a ≤ k) (hk2 : k < a + 2) :
    fenceEdgeUp [a, 2, 2, d] k = false := by
  unfold fenceEdgeUp
  rw [fenceEdgeDirs_a22d]
  have h1 : k < (List.replicate a true ++ [false, false, true, true]).length := by simp; omega
  have h2 : k < (List.replicate a true ++ [false, false, true, true] ++ List.replicate d false).length := by
    simp; omega
  rw [List.getElem?_eq_getElem h2, Option.getD_some,
    List.getElem_append_left h1, List.getElem_append_right (by simp; omega)]
  simp only [List.length_replicate]
  have hcase : k - a = 0 ∨ k - a = 1 := by omega
  rcases hcase with h | h <;> simp [h]

theorem fenceEdgeUp_a22d_mid2 (a d k : ℕ) (hk1 : a + 2 ≤ k) (hk2 : k < a + 4) :
    fenceEdgeUp [a, 2, 2, d] k = true := by
  unfold fenceEdgeUp
  rw [fenceEdgeDirs_a22d]
  have h1 : k < (List.replicate a true ++ [false, false, true, true]).length := by simp; omega
  have h2 : k < (List.replicate a true ++ [false, false, true, true] ++ List.replicate d false).length := by
    simp; omega
  rw [List.getElem?_eq_getElem h2, Option.getD_some,
    List.getElem_append_left h1, List.getElem_append_right (by simp; omega)]
  simp only [List.length_replicate]
  have hcase : k - a = 2 ∨ k - a = 3 := by omega
  rcases hcase with h | h <;> simp [h]

theorem fenceEdgeUp_a22d_tail (a d k : ℕ) (hk1 : a + 4 ≤ k) (hk2 : k < a + d + 4) :
    fenceEdgeUp [a, 2, 2, d] k = false := by
  unfold fenceEdgeUp
  rw [fenceEdgeDirs_a22d]
  have h1 : (List.replicate a true ++ [false, false, true, true]).length ≤ k := by simp; omega
  have h2 : k < (List.replicate a true ++ [false, false, true, true] ++ List.replicate d false).length := by
    simp; omega
  rw [List.getElem?_eq_getElem h2, Option.getD_some,
    List.getElem_append_right h1, List.getElem_replicate]

/-- The 7 valid order ideals of the 4-element middle core `{M1, V, M2, Q}`
satisfying `M1 > V < M2 < Q`. -/
inductive Core where
  | cEmpty
  | cV
  | cVM1
  | cVM2
  | cVM1M2
  | cVM2Q
  | cVM1M2Q
  deriving DecidableEq, Repr

namespace Core

def hasV : Core → Bool
  | cEmpty => false
  | _ => true

def hasM1 : Core → Bool
  | cVM1 | cVM1M2 | cVM1M2Q => true
  | _ => false

def hasM2 : Core → Bool
  | cVM2 | cVM1M2 | cVM2Q | cVM1M2Q => true
  | _ => false

def hasQ : Core → Bool
  | cVM2Q | cVM1M2Q => true
  | _ => false

def card : Core → ℕ
  | cEmpty => 0
  | cV => 1
  | cVM1 => 2
  | cVM2 => 2
  | cVM1M2 => 3
  | cVM2Q => 3
  | cVM1M2Q => 4

def ofFlags (bV bM1 bM2 bQ : Bool) : Core :=
  if !bV then cEmpty
  else if !bM1 then
    if !bM2 then cV
    else if !bQ then cVM2
    else cVM2Q
  else
    if !bM2 then cVM1
    else if !bQ then cVM1M2
    else cVM1M2Q

theorem ofFlags_roundtrip (c : Core) : ofFlags c.hasV c.hasM1 c.hasM2 c.hasQ = c := by
  cases c <;> rfl

theorem hasV_ofFlags {bV bM1 bM2 bQ : Bool} (h1 : bM1 = true → bV = true)
    (h2 : bM2 = true → bV = true) (h3 : bQ = true → bM2 = true) :
    (ofFlags bV bM1 bM2 bQ).hasV = bV ∧
    (ofFlags bV bM1 bM2 bQ).hasM1 = bM1 ∧
    (ofFlags bV bM1 bM2 bQ).hasM2 = bM2 ∧
    (ofFlags bV bM1 bM2 bQ).hasQ = bQ := by
  cases bV <;> cases bM1 <;> cases bM2 <;> cases bQ <;> simp_all [ofFlags, hasV, hasM1, hasM2, hasQ]

def all : List Core := [cEmpty, cV, cVM1, cVM2, cVM1M2, cVM2Q, cVM1M2Q]

instance instFintype : Fintype Core where
  elems := ⟨all, by decide⟩
  complete := fun c => by cases c <;> decide

end Core

/-- An element of `W = L(F')`, where `F' = {M1, V, M2, Q, e₁, ..., e_d}`:
a tail prefix length `m ≤ d` paired with a core state `core` satisfying `core.hasQ → m = d`. -/
@[ext]
structure WCoord (d : ℕ) where
  m : ℕ
  core : Core
  hm : m ≤ d
  hQ : core.hasQ = true → m = d
  deriving DecidableEq

namespace WCoord

/-- Rank of `w ∈ W`, equal to `m + core.card`. -/
def rank {d : ℕ} (w : WCoord d) : ℕ := w.m + w.core.card

/-- Membership in `W1 = {w ∈ W | M1 ∈ w}`. -/
def inW1 {d : ℕ} (w : WCoord d) : Bool := w.core.hasM1

/-- Coordinate cover relation in `W`. -/
def CoversW {d : ℕ} (w₁ w₂ : WCoord d) : Prop :=
  (w₁.core = w₂.core ∧ w₂.m = w₁.m + 1) ∨
  (w₁.m = w₂.m ∧
    (w₁.core.hasV = true → w₂.core.hasV = true) ∧
    (w₁.core.hasM1 = true → w₂.core.hasM1 = true) ∧
    (w₁.core.hasM2 = true → w₂.core.hasM2 = true) ∧
    (w₁.core.hasQ = true → w₂.core.hasQ = true) ∧
    w₂.core.card = w₁.core.card + 1)

theorem rank_of_coversW {d : ℕ} {w₁ w₂ : WCoord d} (h : CoversW w₁ w₂) :
    w₂.rank = w₁.rank + 1 := by
  unfold rank
  rcases h with ⟨hcore, hm⟩ | ⟨hm, _, _, _, _, hcard⟩
  · rw [hcore, hm]; omega
  · rw [hm, hcard]; omega

end WCoord

/-- Coordinate of an order ideal in `L(F(a, 2, 2, d))`:
a left-segment prefix length `a' ≤ a + [w ∈ W1]` paired with `w ∈ W`. -/
@[ext]
structure PeelCoord (a d : ℕ) where
  a' : ℕ
  w : WCoord d
  ha' : a' ≤ a + (if w.inW1 then 1 else 0)
  deriving DecidableEq

namespace PeelCoord

def rank {a d : ℕ} (p : PeelCoord a d) : ℕ := p.a' + p.w.rank

theorem aPrime_le_succ {a d : ℕ} (p : PeelCoord a d) : p.a' ≤ a + 1 := by
  have h := p.ha'
  cases h1 : p.w.inW1 <;> rw [h1] at h <;> simp at h <;> omega

/-- Predicate defining the elements of `Fin ([a, 2, 2, d].sum + 1)` belonging to `p`. -/
def memPred {a d : ℕ} (p : PeelCoord a d) (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) : Bool :=
  if v.val ≤ a then decide (v.val < p.a')
  else if v.val = a + 1 then p.w.core.hasM1
  else if v.val = a + 2 then p.w.core.hasV
  else if v.val = a + 3 then p.w.core.hasM2
  else if v.val = a + 4 then p.w.core.hasQ
  else decide (a + d + 5 - p.w.m ≤ v.val)

theorem memPred_le_a {a d : ℕ} (p : PeelCoord a d)
    (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) (hv : v.val ≤ a) :
    p.memPred v = decide (v.val < p.a') := by
  unfold memPred; simp only [hv, ↓reduceIte]

theorem memPred_M1 {a d : ℕ} (p : PeelCoord a d)
    (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) (hv : v.val = a + 1) :
    p.memPred v = p.w.core.hasM1 := by
  unfold memPred
  rw [hv]
  have h1 : ¬ (a + 1 ≤ a) := by omega
  simp only [h1, ↓reduceIte]

theorem memPred_V {a d : ℕ} (p : PeelCoord a d)
    (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) (hv : v.val = a + 2) :
    p.memPred v = p.w.core.hasV := by
  unfold memPred
  rw [hv]
  have h1 : ¬ (a + 2 ≤ a) := by omega
  have h2 : ¬ (a + 2 = a + 1) := by omega
  simp only [h1, h2, ↓reduceIte]

theorem memPred_M2 {a d : ℕ} (p : PeelCoord a d)
    (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) (hv : v.val = a + 3) :
    p.memPred v = p.w.core.hasM2 := by
  unfold memPred
  rw [hv]
  have h1 : ¬ (a + 3 ≤ a) := by omega
  have h2 : ¬ (a + 3 = a + 1) := by omega
  have h3 : ¬ (a + 3 = a + 2) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

theorem memPred_Q {a d : ℕ} (p : PeelCoord a d)
    (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) (hv : v.val = a + 4) :
    p.memPred v = p.w.core.hasQ := by
  unfold memPred
  rw [hv]
  have h1 : ¬ (a + 4 ≤ a) := by omega
  have h2 : ¬ (a + 4 = a + 1) := by omega
  have h3 : ¬ (a + 4 = a + 2) := by omega
  have h4 : ¬ (a + 4 = a + 3) := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

theorem memPred_tail {a d : ℕ} (p : PeelCoord a d)
    (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) (hv : a + 5 ≤ v.val) :
    p.memPred v = decide (a + d + 5 - p.w.m ≤ v.val) := by
  unfold memPred
  have h1 : ¬ (v.val ≤ a) := by omega
  have h2 : ¬ (v.val = a + 1) := by omega
  have h3 : ¬ (v.val = a + 2) := by omega
  have h4 : ¬ (v.val = a + 3) := by omega
  have h5 : ¬ (v.val = a + 4) := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]

private theorem memPred_adj {a d : ℕ} (p : PeelCoord a d)
    (i : ℕ) (hi : i < ([a, 2, 2, d] : List ℕ).sum) :
    if fenceEdgeUp [a, 2, 2, d] i then
      p.memPred ⟨i + 1, by omega⟩ = true → p.memPred ⟨i, by omega⟩ = true
    else
      p.memPred ⟨i, by omega⟩ = true → p.memPred ⟨i + 1, by omega⟩ = true := by
  have hsum : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := sum_a22d a d
  have hmp := p.ha'
  have hwm := p.w.hm
  have hwQ := p.w.hQ
  by_cases h1 : i < a
  · rw [fenceEdgeUp_a22d_lt_a a d i h1]
    simp only [↓reduceIte]
    rw [p.memPred_le_a ⟨i + 1, by omega⟩ (by dsimp; omega),
      p.memPred_le_a ⟨i, by omega⟩ (by dsimp; omega)]
    simp only [decide_eq_true_eq]
    omega
  · by_cases h2 : i < a + 2
    · rw [fenceEdgeUp_a22d_mid1 a d i (by omega) h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcase : i = a ∨ i = a + 1 := by omega
      rcases hcase with hi0 | hi1
      · subst hi0
        rw [p.memPred_le_a ⟨i, by omega⟩ (by dsimp; exact le_rfl),
          p.memPred_M1 ⟨i + 1, by omega⟩ rfl]
        simp only [decide_eq_true_eq]
        intro hlt
        cases hc : p.w.core <;> simp [WCoord.inW1, Core.hasM1, hc] at hmp hlt ⊢ <;> omega
      · subst hi1
        rw [p.memPred_M1 ⟨a + 1, by omega⟩ rfl, p.memPred_V ⟨a + 1 + 1, by omega⟩ rfl]
        cases p.w.core <;> simp [Core.hasM1, Core.hasV]
    · by_cases h3 : i < a + 4
      · rw [fenceEdgeUp_a22d_mid2 a d i (by omega) h3]
        simp only [↓reduceIte]
        have hcase : i = a + 2 ∨ i = a + 3 := by omega
        rcases hcase with hi2 | hi3
        · subst hi2
          rw [p.memPred_M2 ⟨a + 2 + 1, by omega⟩ rfl, p.memPred_V ⟨a + 2, by omega⟩ rfl]
          cases p.w.core <;> simp [Core.hasM2, Core.hasV]
        · subst hi3
          rw [p.memPred_Q ⟨a + 3 + 1, by omega⟩ rfl, p.memPred_M2 ⟨a + 3, by omega⟩ rfl]
          cases p.w.core <;> simp [Core.hasQ, Core.hasM2]
      · rw [fenceEdgeUp_a22d_tail a d i (by omega) (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : i = a + 4
        · subst h4
          rw [p.memPred_Q ⟨a + 4, by omega⟩ rfl,
            p.memPred_tail ⟨a + 4 + 1, by omega⟩ (by dsimp; omega)]
          simp only [decide_eq_true_eq]
          intro hq
          have hmd := hwQ hq
          omega
        · rw [p.memPred_tail ⟨i, by omega⟩ (by dsimp; omega),
            p.memPred_tail ⟨i + 1, by omega⟩ (by dsimp; omega)]
          simp only [decide_eq_true_eq]
          omega

/-- Map a coordinate `p : PeelCoord a d` to an `OrderIdeal (fencePoset [a, 2, 2, d])`. -/
def toIdeal {a d : ℕ} (p : PeelCoord a d) : OrderIdeal (fencePoset [a, 2, 2, d]) where
  carrier := Finset.univ.filter (fun v => p.memPred v = true)
  isLower := by
    rw [fence_isLower_iff_adj]
    intro i hi
    have h := p.memPred_adj i hi
    cases hdir : fenceEdgeUp [a, 2, 2, d] i
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h ⊢
      intro hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hmem).2⟩
    · simp only [hdir, ↓reduceIte] at h ⊢
      intro hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hmem).2⟩

private theorem mem_toIdeal_iff {a d : ℕ} (p : PeelCoord a d)
    (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) :
    v ∈ p.toIdeal.carrier ↔ p.memPred v = true := by
  simp only [toIdeal, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_toIdeal_left {a d : ℕ} (p : PeelCoord a d) :
    (p.toIdeal.carrier.filter (fun v => v.val ≤ a)).card = p.a' := by
  have hsum : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := sum_a22d a d
  have hle : p.a' ≤ a + 1 := p.aPrime_le_succ
  let f : Fin p.a' → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
    fun k => ⟨k.val, by have := k.isLt; omega⟩
  have hbij : p.toIdeal.carrier.filter (fun v => v.val ≤ a) = Finset.univ.image f := by
    ext v
    simp only [Finset.mem_filter, mem_toIdeal_iff, Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨hpred, hva⟩
      rw [p.memPred_le_a v hva, decide_eq_true_eq] at hpred
      exact ⟨⟨v.val, hpred⟩, Fin.ext rfl⟩
    · rintro ⟨k, rfl⟩
      have hva : k.val ≤ a := by have := k.isLt; omega
      refine ⟨?_, hva⟩
      rw [p.memPred_le_a ⟨k.val, _⟩ hva, decide_eq_true_eq]
      exact k.isLt
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    exact Fin.ext (by simpa [f, Fin.ext_iff] using hxy)

private theorem card_toIdeal_right {a d : ℕ} (p : PeelCoord a d) :
    (p.toIdeal.carrier.filter (fun v => a + 5 ≤ v.val)).card = p.w.m := by
  have hsum : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := sum_a22d a d
  have hwm : p.w.m ≤ d := p.w.hm
  let f : Fin p.w.m → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
    fun k => ⟨a + d + 5 - p.w.m + k.val, by have := k.isLt; omega⟩
  have hbij : p.toIdeal.carrier.filter (fun v => a + 5 ≤ v.val) = Finset.univ.image f := by
    ext v
    simp only [Finset.mem_filter, mem_toIdeal_iff, Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨hpred, hva⟩
      rw [p.memPred_tail v hva, decide_eq_true_eq] at hpred
      have hvlt : v.val < a + d + 5 := by have := v.isLt; omega
      exact ⟨⟨v.val - (a + d + 5 - p.w.m), by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨k, rfl⟩
      have hk := k.isLt
      have hva : a + 5 ≤ a + d + 5 - p.w.m + k.val := by omega
      refine ⟨?_, hva⟩
      rw [p.memPred_tail ⟨a + d + 5 - p.w.m + k.val, _⟩ hva, decide_eq_true_eq]
      dsimp
      omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    have h : a + d + 5 - p.w.m + x.val = a + d + 5 - p.w.m + y.val := by
      simpa [f, Fin.ext_iff] using hxy
    exact Fin.ext (by omega)

theorem toIdeal_rank {a d : ℕ} (p : PeelCoord a d) :
    p.toIdeal.rank = p.rank := by
  unfold OrderIdeal.rank rank WCoord.rank
  have hsum : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := sum_a22d a d
  let sA := p.toIdeal.carrier.filter (fun v => v.val ≤ a)
  let sC := p.toIdeal.carrier.filter (fun v => a + 1 ≤ v.val ∧ v.val ≤ a + 4)
  let sE := p.toIdeal.carrier.filter (fun v => a + 5 ≤ v.val)
  have hpart : p.toIdeal.carrier = sA ∪ sC ∪ sE := by
    ext v
    simp only [sA, sC, sE, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      by_cases h1 : v.val ≤ a
      · exact Or.inl (Or.inl ⟨hv, h1⟩)
      · by_cases h2 : v.val ≤ a + 4
        · exact Or.inl (Or.inr ⟨hv, by omega, h2⟩)
        · exact Or.inr ⟨hv, by omega⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hdAC : Disjoint sA sC := Finset.disjoint_left.mpr (fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega)
  have hdACE : Disjoint (sA ∪ sC) sE := Finset.disjoint_left.mpr (fun v h1 h2 => by
    have hE := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hA | hC
    · have := (Finset.mem_filter.mp hA).2; omega
    · have := (Finset.mem_filter.mp hC).2; omega)
  rw [hpart, Finset.card_union_of_disjoint hdACE, Finset.card_union_of_disjoint hdAC]
  have hcardA : sA.card = p.a' := p.card_toIdeal_left
  have hcardE : sE.card = p.w.m := p.card_toIdeal_right
  have hcardC : sC.card = p.w.core.card := by
    let vM1 : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 1, by omega⟩
    let vV : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 2, by omega⟩
    let vM2 : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 3, by omega⟩
    let vQ : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 4, by omega⟩
    have hsCeq : sC = ({vM1, vV, vM2, vQ} : Finset _).filter (fun v => p.memPred v = true) := by
      ext v
      simp only [sC, Finset.mem_filter, mem_toIdeal_iff, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, vM1, vV, vM2, vQ]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, by omega, by omega⟩
    rw [hsCeq]
    have hM1 : p.memPred vM1 = p.w.core.hasM1 := p.memPred_M1 vM1 rfl
    have hV : p.memPred vV = p.w.core.hasV := p.memPred_V vV rfl
    have hM2 : p.memPred vM2 = p.w.core.hasM2 := p.memPred_M2 vM2 rfl
    have hQ : p.memPred vQ = p.w.core.hasQ := p.memPred_Q vQ rfl
    have hne12 : vM1 ≠ vV := by simp [vM1, vV, Fin.ext_iff]
    have hne13 : vM1 ≠ vM2 := by simp [vM1, vM2, Fin.ext_iff]
    have hne14 : vM1 ≠ vQ := by simp [vM1, vQ, Fin.ext_iff]
    have hne23 : vV ≠ vM2 := by simp [vV, vM2, Fin.ext_iff]
    have hne24 : vV ≠ vQ := by simp [vV, vQ, Fin.ext_iff]
    have hne34 : vM2 ≠ vQ := by simp [vM2, vQ, Fin.ext_iff]
    have hcard_sum : (({vM1, vV, vM2, vQ} : Finset _).filter (fun v => p.memPred v = true)).card =
        ∑ v ∈ ({vM1, vV, vM2, vQ} : Finset _), if p.memPred v = true then 1 else 0 := by
      rw [Finset.card_filter]
    have h1 : vM1 ∉ ({vV, vM2, vQ} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne12, hne13, hne14⟩
    have h2 : vV ∉ ({vM2, vQ} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne23, hne24⟩
    have h3 : vM2 ∉ ({vQ} : Finset _) := by
      simp only [Finset.mem_singleton]
      exact hne34
    rw [hcard_sum, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_singleton, hM1, hV, hM2, hQ]
    cases p.w.core <;> rfl
  omega

/-- Inverse map: extract the unique `PeelCoord a d` from an arbitrary `OrderIdeal (fencePoset [a,2,2,d])`. -/
def fromIdeal {a d : ℕ} (I : OrderIdeal (fencePoset [a, 2, 2, d])) : PeelCoord a d :=
  let hsum : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := sum_a22d a d
  let vM1 : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 1, by omega⟩
  let vV : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 2, by omega⟩
  let vM2 : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 3, by omega⟩
  let vQ : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 4, by omega⟩
  let sA := I.carrier.filter (fun v => v.val ≤ a)
  let sE := I.carrier.filter (fun v => a + 5 ≤ v.val)
  let bV := decide (vV ∈ I.carrier)
  let bM1 := decide (vM1 ∈ I.carrier)
  let bM2 := decide (vM2 ∈ I.carrier)
  let bQ := decide (vQ ∈ I.carrier)
  let c := Core.ofFlags bV bM1 bM2 bQ
  have h1 : bM1 = true → bV = true := by
    simp only [bM1, bV, decide_eq_true_eq]
    intro hmem
    have hcov : fenceCoverEdge [a, 2, 2, d] vV vM1 :=
      Or.inr ⟨rfl, fenceEdgeUp_a22d_mid1 a d (a + 1) (by omega) (by omega)⟩
    exact I.isLower hmem (fenceLe_of_coverEdge hcov)
  have h2 : bM2 = true → bV = true := by
    simp only [bM2, bV, decide_eq_true_eq]
    intro hmem
    have hcov : fenceCoverEdge [a, 2, 2, d] vV vM2 :=
      Or.inl ⟨rfl, fenceEdgeUp_a22d_mid2 a d (a + 2) (by omega) (by omega)⟩
    exact I.isLower hmem (fenceLe_of_coverEdge hcov)
  have h3 : bQ = true → bM2 = true := by
    simp only [bQ, bM2, decide_eq_true_eq]
    intro hmem
    have hcov : fenceCoverEdge [a, 2, 2, d] vM2 vQ :=
      Or.inl ⟨rfl, fenceEdgeUp_a22d_mid2 a d (a + 3) (by omega) (by omega)⟩
    exact I.isLower hmem (fenceLe_of_coverEdge hcov)
  have hflags := Core.hasV_ofFlags h1 h2 h3
  have hm_le : sE.card ≤ d := by
    let f : Fin d → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
      fun k => ⟨a + 5 + k.val, by have := k.isLt; omega⟩
    have hsub : sE ⊆ Finset.univ.image f := by
      intro v hv
      have hva : a + 5 ≤ v.val := (Finset.mem_filter.mp hv).2
      have hvlt : v.val < a + d + 5 := by have := v.isLt; omega
      exact Finset.mem_image.mpr ⟨⟨v.val - (a + 5), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
    calc sE.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp
  have hm_Q : c.hasQ = true → sE.card = d := by
    intro hq
    have hqI : vQ ∈ I.carrier := by
      have : bQ = true := by rw [← hflags.2.2.2]; exact hq
      exact decide_eq_true_eq.mp this
    have hall : ∀ v : Fin (([a, 2, 2, d] : List ℕ).sum + 1), a + 5 ≤ v.val → v ∈ I.carrier := by
      intro v hv
      have hle : (fencePoset [a, 2, 2, d]).le v vQ := by
        right
        refine ⟨by simp [vQ]; omega, fun k hk1 hk2 => ?_⟩
        exact fenceEdgeUp_a22d_tail a d k (by simp [vQ] at hk1; omega) (by have := v.isLt; omega)
      exact I.isLower hqI hle
    let f : Fin d → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
      fun k => ⟨a + 5 + k.val, by have := k.isLt; omega⟩
    have heq : sE = Finset.univ.image f := by
      ext v
      simp only [sE, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨_, hva⟩
        have hvlt : v.val < a + d + 5 := by have := v.isLt; omega
        exact ⟨⟨v.val - (a + 5), by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨k, rfl⟩
        exact ⟨hall _ (by simp), by simp⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      have h : a + 5 + x.val = a + 5 + y.val := by simpa [f, Fin.ext_iff] using hxy
      exact Fin.ext (by omega)
  have ha'_le : sA.card ≤ a + (if c.hasM1 then 1 else 0) := by
    by_cases hM1 : c.hasM1 = true
    · simp only [hM1, ↓reduceIte]
      let f : Fin (a + 1) → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
        fun k => ⟨k.val, by have := k.isLt; omega⟩
      have hsub : sA ⊆ Finset.univ.image f := by
        intro v hv
        have hva : v.val ≤ a := (Finset.mem_filter.mp hv).2
        exact Finset.mem_image.mpr ⟨⟨v.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      calc sA.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (a + 1))).card := Finset.card_image_le
        _ = a + 1 := by simp
    · have hnotM1 : vM1 ∉ I.carrier := by
        intro hmem
        exact hM1 (by rw [hflags.2.1]; exact decide_eq_true hmem)
      have hnotP : (⟨a, by omega⟩ : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) ∉ I.carrier := by
        intro hP
        have hcov : fenceCoverEdge [a, 2, 2, d] vM1 ⟨a, by omega⟩ :=
          Or.inr ⟨rfl, fenceEdgeUp_a22d_mid1 a d a le_rfl (by omega)⟩
        exact hnotM1 (I.isLower hP (fenceLe_of_coverEdge hcov))
      simp only [hM1, Bool.false_eq_true, ↓reduceIte, add_zero]
      let f : Fin a → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
        fun k => ⟨k.val, by have := k.isLt; omega⟩
      have hsub : sA ⊆ Finset.univ.image f := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvI, hva⟩
        have hne : v.val ≠ a := fun heq => hnotP ((Fin.ext heq : v = ⟨a, by omega⟩) ▸ hvI)
        exact Finset.mem_image.mpr ⟨⟨v.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      calc sA.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
        _ = a := by simp
  ⟨sA.card, ⟨sE.card, c, hm_le, hm_Q⟩, ha'_le⟩

private theorem prefix_chain_mem_iff_lt_card {a d : ℕ}
    (I : OrderIdeal (fencePoset [a, 2, 2, d]))
    (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) (hv : v.val ≤ a) :
    v ∈ I.carrier ↔ v.val < (I.carrier.filter (fun u => u.val ≤ a)).card := by
  have hsum : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := sum_a22d a d
  have hdown : ∀ u w : Fin (([a, 2, 2, d] : List ℕ).sum + 1),
      u.val ≤ w.val → w.val ≤ a → w ∈ I.carrier → u ∈ I.carrier := by
    intro u w huw hwa hwI
    have hle : (fencePoset [a, 2, 2, d]).le u w := by
      left
      exact ⟨huw, fun k hk1 hk2 => fenceEdgeUp_a22d_lt_a a d k (by omega)⟩
    exact I.isLower hwI hle
  set sA := I.carrier.filter (fun u => u.val ≤ a)
  constructor
  · intro hvI
    let f : Fin (v.val + 1) → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
      fun k => ⟨k.val, by have := k.isLt; omega⟩
    have hsub : Finset.univ.image f ⊆ sA := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
      have hk := k.isLt
      exact Finset.mem_filter.mpr ⟨hdown _ v (by simp [f]; omega) hv hvI, by simp [f]; omega⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hle
    · simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
    · intro x y hxy; exact Fin.ext (by simpa [f, Fin.ext_iff] using hxy)
  · intro hlt
    by_contra hvnot
    let f : Fin v.val → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
      fun k => ⟨k.val, by have := k.isLt; omega⟩
    have hsub : sA ⊆ Finset.univ.image f := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hua⟩
      have hlt' : u.val < v.val := by
        by_contra hge
        exact hvnot (hdown v u (by omega) hua huI)
      exact Finset.mem_image.mpr ⟨⟨u.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hle := Finset.card_le_card hsub
    have hle2 : (Finset.univ.image f).card ≤ v.val := by
      calc _ ≤ (Finset.univ : Finset (Fin v.val)).card := Finset.card_image_le
        _ = v.val := by simp
    omega

private theorem tail_chain_mem_iff_ge {a d : ℕ}
    (I : OrderIdeal (fencePoset [a, 2, 2, d]))
    (v : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) (hv : a + 5 ≤ v.val) :
    v ∈ I.carrier ↔ a + d + 5 - (I.carrier.filter (fun u => a + 5 ≤ u.val)).card ≤ v.val := by
  have hsum : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := sum_a22d a d
  have hvlt : v.val < a + d + 5 := by have := v.isLt; omega
  have hdown : ∀ u w : Fin (([a, 2, 2, d] : List ℕ).sum + 1),
      a + 5 ≤ w.val → w.val ≤ u.val → w ∈ I.carrier → u ∈ I.carrier := by
    intro u w hwa hwu hwI
    have hle : (fencePoset [a, 2, 2, d]).le u w := by
      right
      exact ⟨hwu, fun k hk1 hk2 => fenceEdgeUp_a22d_tail a d k (by omega) (by have := u.isLt; omega)⟩
    exact I.isLower hwI hle
  set sE := I.carrier.filter (fun u => a + 5 ≤ u.val)
  constructor
  · intro hvI
    let f : Fin (a + d + 5 - v.val) → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
      fun k => ⟨v.val + k.val, by have := k.isLt; omega⟩
    have hsub : Finset.univ.image f ⊆ sE := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨hdown _ v hv (by simp [f]) hvI, by simp [f]; omega⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hle
    · simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
    · intro x y hxy
      have h : v.val + x.val = v.val + y.val := by simpa [f, Fin.ext_iff] using hxy
      exact Fin.ext (by omega)
  · intro hge
    by_contra hvnot
    let f : Fin (a + d + 4 - v.val) → Fin (([a, 2, 2, d] : List ℕ).sum + 1) :=
      fun k => ⟨v.val + 1 + k.val, by have := k.isLt; omega⟩
    have hsub : sE ⊆ Finset.univ.image f := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hua⟩
      have hgt : v.val < u.val := by
        by_contra hle
        exact hvnot (hdown v u hua (by omega) huI)
      have hult : u.val < a + d + 5 := by have := u.isLt; omega
      exact Finset.mem_image.mpr ⟨⟨u.val - (v.val + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
    have hle := Finset.card_le_card hsub
    have hle2 : (Finset.univ.image f).card ≤ a + d + 4 - v.val := by
      calc _ ≤ (Finset.univ : Finset (Fin (a + d + 4 - v.val))).card := Finset.card_image_le
        _ = a + d + 4 - v.val := by simp
    omega

/-- Exact bijection between coordinates `PeelCoord a d` and order ideals `L(F(a, 2, 2, d))`. -/
def peelEquiv (a d : ℕ) : PeelCoord a d ≃ OrderIdeal (fencePoset [a, 2, 2, d]) where
  toFun := toIdeal
  invFun := fromIdeal
  left_inv p := by
    have hsum : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := sum_a22d a d
    have hV : decide ((⟨a + 2, by omega⟩ : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) ∈ p.toIdeal.carrier) =
        p.w.core.hasV := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_toIdeal_iff, p.memPred_V ⟨a + 2, by omega⟩ rfl]
    have hM1 : decide ((⟨a + 1, by omega⟩ : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) ∈ p.toIdeal.carrier) =
        p.w.core.hasM1 := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_toIdeal_iff, p.memPred_M1 ⟨a + 1, by omega⟩ rfl]
    have hM2 : decide ((⟨a + 3, by omega⟩ : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) ∈ p.toIdeal.carrier) =
        p.w.core.hasM2 := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_toIdeal_iff, p.memPred_M2 ⟨a + 3, by omega⟩ rfl]
    have hQ : decide ((⟨a + 4, by omega⟩ : Fin (([a, 2, 2, d] : List ℕ).sum + 1)) ∈ p.toIdeal.carrier) =
        p.w.core.hasQ := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_toIdeal_iff, p.memPred_Q ⟨a + 4, by omega⟩ rfl]
    apply PeelCoord.ext
    · exact p.card_toIdeal_left
    · apply WCoord.ext
      · exact p.card_toIdeal_right
      · change Core.ofFlags _ _ _ _ = p.w.core
        rw [hV, hM1, hM2, hQ, Core.ofFlags_roundtrip]
  right_inv I := by
    have hsum : ([a, 2, 2, d] : List ℕ).sum = a + d + 4 := sum_a22d a d
    let vM1 : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 1, by omega⟩
    let vV : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 2, by omega⟩
    let vM2 : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 3, by omega⟩
    let vQ : Fin (([a, 2, 2, d] : List ℕ).sum + 1) := ⟨a + 4, by omega⟩
    have h1 : decide (vM1 ∈ I.carrier) = true → decide (vV ∈ I.carrier) = true := by
      simp only [decide_eq_true_eq]
      intro hmem
      exact I.isLower hmem (fenceLe_of_coverEdge (Or.inr ⟨rfl, fenceEdgeUp_a22d_mid1 a d (a + 1) (by omega) (by omega)⟩))
    have h2 : decide (vM2 ∈ I.carrier) = true → decide (vV ∈ I.carrier) = true := by
      simp only [decide_eq_true_eq]
      intro hmem
      exact I.isLower hmem (fenceLe_of_coverEdge (Or.inl ⟨rfl, fenceEdgeUp_a22d_mid2 a d (a + 2) (by omega) (by omega)⟩))
    have h3 : decide (vQ ∈ I.carrier) = true → decide (vM2 ∈ I.carrier) = true := by
      simp only [decide_eq_true_eq]
      intro hmem
      exact I.isLower hmem (fenceLe_of_coverEdge (Or.inl ⟨rfl, fenceEdgeUp_a22d_mid2 a d (a + 3) (by omega) (by omega)⟩))
    have hflags := Core.hasV_ofFlags h1 h2 h3
    ext v
    rw [mem_toIdeal_iff]
    by_cases hvA : v.val ≤ a
    · rw [(fromIdeal I).memPred_le_a v hvA, decide_eq_true_eq]
      exact (prefix_chain_mem_iff_lt_card I v hvA).symm
    · by_cases hv1 : v.val = a + 1
      · rw [(fromIdeal I).memPred_M1 v hv1]
        have hveq : v = vM1 := Fin.ext hv1
        subst hveq
        change (Core.ofFlags _ _ _ _).hasM1 = true ↔ vM1 ∈ I.carrier
        rw [hflags.2.1, decide_eq_true_eq]
      · by_cases hv2 : v.val = a + 2
        · rw [(fromIdeal I).memPred_V v hv2]
          have hveq : v = vV := Fin.ext hv2
          subst hveq
          change (Core.ofFlags _ _ _ _).hasV = true ↔ vV ∈ I.carrier
          rw [hflags.1, decide_eq_true_eq]
        · by_cases hv3 : v.val = a + 3
          · rw [(fromIdeal I).memPred_M2 v hv3]
            have hveq : v = vM2 := Fin.ext hv3
            subst hveq
            change (Core.ofFlags _ _ _ _).hasM2 = true ↔ vM2 ∈ I.carrier
            rw [hflags.2.2.1, decide_eq_true_eq]
          · by_cases hv4 : v.val = a + 4
            · rw [(fromIdeal I).memPred_Q v hv4]
              have hveq : v = vQ := Fin.ext hv4
              subst hveq
              change (Core.ofFlags _ _ _ _).hasQ = true ↔ vQ ∈ I.carrier
              rw [hflags.2.2.2, decide_eq_true_eq]
            · rw [(fromIdeal I).memPred_tail v (by omega), decide_eq_true_eq]
              exact (tail_chain_mem_iff_ge I v (by omega)).symm

/-- Cover criterion on `PeelCoord`: incrementing `a'` by 1 gives a Hasse cover in `L(F(a,2,2,d))`. -/
theorem covers_of_inc_aPrime {a d : ℕ} {p₁ p₂ : PeelCoord a d}
    (hw : p₁.w = p₂.w) (ha : p₂.a' = p₁.a' + 1) :
    Covers (fencePoset [a, 2, 2, d]) p₁.toIdeal p₂.toIdeal := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [mem_toIdeal_iff] at hv ⊢
    by_cases h1 : v.val ≤ a
    · rw [p₁.memPred_le_a v h1, decide_eq_true_eq] at hv
      rw [p₂.memPred_le_a v h1, decide_eq_true_eq]
      omega
    · by_cases h2 : v.val = a + 1
      · rw [p₁.memPred_M1 v h2] at hv; rw [p₂.memPred_M1 v h2, ← hw]; exact hv
      · by_cases h3 : v.val = a + 2
        · rw [p₁.memPred_V v h3] at hv; rw [p₂.memPred_V v h3, ← hw]; exact hv
        · by_cases h4 : v.val = a + 3
          · rw [p₁.memPred_M2 v h4] at hv; rw [p₂.memPred_M2 v h4, ← hw]; exact hv
          · by_cases h5 : v.val = a + 4
            · rw [p₁.memPred_Q v h5] at hv; rw [p₂.memPred_Q v h5, ← hw]; exact hv
            · rw [p₁.memPred_tail v (by omega)] at hv; rw [p₂.memPred_tail v (by omega), ← hw]; exact hv
  · rw [toIdeal_rank, toIdeal_rank]
    unfold rank
    rw [hw, ha]
    omega

/-- Cover criterion on `PeelCoord`: stepping `w₁ ⋖_W w₂` at fixed `a'` gives a Hasse cover. -/
theorem covers_of_coversW {a d : ℕ} {p₁ p₂ : PeelCoord a d}
    (ha : p₁.a' = p₂.a') (hw : WCoord.CoversW p₁.w p₂.w) :
    Covers (fencePoset [a, 2, 2, d]) p₁.toIdeal p₂.toIdeal := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [mem_toIdeal_iff] at hv ⊢
    rcases hw with ⟨hcore, hm⟩ | ⟨hm, hV, hM1, hM2, hQ, _⟩
    · by_cases h1 : v.val ≤ a
      · rw [p₁.memPred_le_a v h1] at hv; rw [p₂.memPred_le_a v h1, ← ha]; exact hv
      · by_cases h2 : v.val = a + 1
        · rw [p₁.memPred_M1 v h2] at hv; rw [p₂.memPred_M1 v h2, ← hcore]; exact hv
        · by_cases h3 : v.val = a + 2
          · rw [p₁.memPred_V v h3] at hv; rw [p₂.memPred_V v h3, ← hcore]; exact hv
          · by_cases h4 : v.val = a + 3
            · rw [p₁.memPred_M2 v h4] at hv; rw [p₂.memPred_M2 v h4, ← hcore]; exact hv
            · by_cases h5 : v.val = a + 4
              · rw [p₁.memPred_Q v h5] at hv; rw [p₂.memPred_Q v h5, ← hcore]; exact hv
              · rw [p₁.memPred_tail v (by omega), decide_eq_true_eq] at hv
                rw [p₂.memPred_tail v (by omega), decide_eq_true_eq]
                omega
    · by_cases h1 : v.val ≤ a
      · rw [p₁.memPred_le_a v h1] at hv; rw [p₂.memPred_le_a v h1, ← ha]; exact hv
      · by_cases h2 : v.val = a + 1
        · rw [p₁.memPred_M1 v h2] at hv; rw [p₂.memPred_M1 v h2]; exact hM1 hv
        · by_cases h3 : v.val = a + 2
          · rw [p₁.memPred_V v h3] at hv; rw [p₂.memPred_V v h3]; exact hV hv
          · by_cases h4 : v.val = a + 3
            · rw [p₁.memPred_M2 v h4] at hv; rw [p₂.memPred_M2 v h4]; exact hM2 hv
            · by_cases h5 : v.val = a + 4
              · rw [p₁.memPred_Q v h5] at hv; rw [p₂.memPred_Q v h5]; exact hQ hv
              · rw [p₁.memPred_tail v (by omega)] at hv; rw [p₂.memPred_tail v (by omega), ← hm]; exact hv
  · rw [toIdeal_rank, toIdeal_rank]
    unfold rank
    rw [ha, WCoord.rank_of_coversW hw]
    omega

end PeelCoord

/-- Exact ideal count for every four-part fence `F(a, 2, 2, d)`:
`|L(F(a, 2, 2, d))| = 5ad + 7a + 7d + 10`. -/
theorem card_orderIdeal_F_a22d (a d : ℕ) :
    Fintype.card (OrderIdeal (fencePoset [a, 2, 2, d])) = 5 * a * d + 7 * a + 7 * d + 10 := by
  let S : Finset (ℕ × ℕ × Core) :=
    ((Finset.range (a + 2) ×ˢ Finset.range (d + 1)) ×ˢ (Finset.univ : Finset Core)).map
      ⟨fun x => (x.1.1, x.1.2, x.2), fun x y h => by
        rcases x with ⟨⟨x1, x2⟩, x3⟩; rcases y with ⟨⟨y1, y2⟩, y3⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩
  let valid (x : ℕ × ℕ × Core) : Bool :=
    decide (x.2.1 ≤ d) &&
    (!x.2.2.hasQ || decide (x.2.1 = d)) &&
    decide (x.1 ≤ a + (if x.2.2.hasM1 then 1 else 0))
  let e : PeelCoord a d ≃ { x // x ∈ S.filter (fun x => valid x = true) } :=
    { toFun := fun p => ⟨(p.a', p.w.m, p.w.core), by
        simp only [Finset.mem_filter, S, Finset.mem_map, Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true, valid,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        have ha1 : p.a' < a + 2 := by have := p.aPrime_le_succ; omega
        have hm1 : p.w.m < d + 1 := by have := p.w.hm; omega
        refine ⟨⟨((p.a', p.w.m), p.w.core), ⟨ha1, hm1⟩, rfl⟩, ⟨p.w.hm, ?_⟩, p.ha'⟩
        cases hq : p.w.core.hasQ
        · exact Or.inl rfl
        · exact Or.inr (p.w.hQ hq)⟩
      invFun := fun ⟨⟨a', m, c⟩, hx⟩ => by
        simp only [Finset.mem_filter, valid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hx
        refine ⟨a', ⟨m, c, hx.2.1.1, fun hq => ?_⟩, hx.2.2⟩
        rcases hx.2.1.2 with hbad | heq
        · rw [hq] at hbad; exact Bool.noConfusion hbad
        · exact heq
      left_inv := fun p => by apply PeelCoord.ext <;> [rfl; apply WCoord.ext <;> rfl]
      right_inv := fun ⟨⟨a', m, c⟩, _⟩ => rfl }
  let _ : Fintype (PeelCoord a d) := Fintype.ofEquiv _ e.symm
  rw [← Fintype.card_congr (PeelCoord.peelEquiv a d), Fintype.card_congr e, Fintype.card_coe]
  have hcount : (S.filter (fun x => valid x = true)).card =
      ∑ c : Core,
        (if c.hasQ then 1 else d + 1) * (a + 1 + (if c.hasM1 then 1 else 0)) := by
    have hfiber := Finset.card_eq_sum_card_fiberwise
      (s := S.filter (fun x => valid x = true))
      (t := (Finset.univ : Finset Core))
      (f := fun x : ℕ × ℕ × Core => x.2.2)
      (fun _ _ => Finset.mem_univ _)
    rw [hfiber]
    refine Finset.sum_congr rfl fun c _ => ?_
    have heq : (S.filter (fun x => valid x = true)).filter (fun x => x.2.2 = c) =
        ((Finset.range (a + 1 + (if c.hasM1 then 1 else 0))) ×ˢ
          (if c.hasQ then {d} else Finset.range (d + 1))).map
          ⟨fun xy => (xy.1, xy.2, c), fun x y h => by
            rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 h.2.1⟩ := by
      ext ⟨a', m, c'⟩
      simp only [Finset.mem_filter, S, Finset.mem_map, Finset.mem_product, Finset.mem_range,
        Finset.mem_univ, and_true, valid,
        Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, ⟨_, _⟩, hmk⟩, ⟨hmd, hq⟩, ha'⟩, hc'⟩
        cases hmk
        dsimp only at hc'
        subst hc'
        refine ⟨(x1, x2), ⟨?_, ?_⟩, rfl⟩
        · cases hm1 : x3.hasM1 <;> simp [hm1] at ha' ⊢ <;> omega
        · cases hqc : x3.hasQ
          · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_range]; omega
          · simp only [↓reduceIte, Finset.mem_singleton]
            rcases hq with hbad | heq
            · rw [hqc] at hbad; exact Bool.noConfusion hbad
            · exact heq
      · rintro ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, hmk⟩
        cases hmk
        have hmd : x2 ≤ d := by
          cases hqc : c.hasQ <;> simp [hqc] at hx2 <;> omega
        have ha' : x1 ≤ a + (if c.hasM1 then 1 else 0) := by
          cases hm1 : c.hasM1 <;> simp [hm1] at hx1 ⊢ <;> omega
        have hx1lt : x1 < a + 2 := by
          cases hm1 : c.hasM1 <;> simp [hm1] at hx1 <;> omega
        have hx2lt : x2 < d + 1 := by omega
        refine ⟨⟨⟨((x1, x2), c), ⟨hx1lt, hx2lt⟩, rfl⟩, ⟨hmd, ?_⟩, ha'⟩, rfl⟩
        cases hqc : c.hasQ
        · exact Or.inl rfl
        · simp only [hqc, ↓reduceIte, Finset.mem_singleton] at hx2
          exact Or.inr hx2
    rw [heq, Finset.card_map, Finset.card_product, Finset.card_range]
    cases c.hasQ <;> simp [Nat.mul_comm]
  rw [hcount]
  change (Core.all.map (fun c : Core =>
    (if c.hasQ then 1 else d + 1) * (a + 1 + (if c.hasM1 then 1 else 0)))).sum = _
  simp [Core.all, Core.hasQ, Core.hasM1]
  ring

/-- Exact ideal count for the symmetric four-part fence `F(k, 2, 2, k)`: `5k² + 14k + 10`. -/
theorem card_orderIdeal_F_k22k (k : ℕ) :
    Fintype.card (OrderIdeal (fencePoset [k, 2, 2, k])) = 5 * k ^ 2 + 14 * k + 10 := by
  rw [card_orderIdeal_F_a22d]
  ring

/-! ## Section 2: General Repaired Hook-Grid Decomposition Lemma -/

private theorem isAdjacentRel_append {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, IsAdjacentRel R l₁ → IsAdjacentRel R l₂ →
      (∀ (h1 : l₁ ≠ []) (h2 : l₂ ≠ []), R (l₁.getLast h1) (l₂.head h2)) →
      IsAdjacentRel R (l₁ ++ l₂)
  | [], _, _, h2, _ => h2
  | [_], [], _, _, _ => trivial
  | [_], _ :: _, _, h2, hbridge => ⟨hbridge (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), h2⟩
  | x :: y :: xs, _, ⟨hxy, hrest⟩, h2, hbridge => by
    refine ⟨hxy, isAdjacentRel_append hrest h2 fun h1' h2' => ?_⟩
    have hlast : (x :: y :: xs).getLast (List.cons_ne_nil _ _) = (y :: xs).getLast h1' :=
      List.getLast_cons h1'
    rw [← hlast]
    exact hbridge (List.cons_ne_nil _ _) h2'

private theorem isAdjacentRel_ofFn {α : Type*} {R : α → α → Prop} :
    ∀ {m : ℕ} (f : Fin m → α),
      (∀ (k : ℕ) (hk : k + 1 < m), R (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)) →
      IsAdjacentRel R (List.ofFn f)
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | m + 2, f, hstep => by
    rw [List.ofFn_succ, List.ofFn_succ]
    refine ⟨hstep 0 (by omega), ?_⟩
    have htail := isAdjacentRel_ofFn (fun i : Fin (m + 1) => f i.succ) fun k hk =>
      hstep (k + 1) (by omega)
    simpa [List.ofFn_succ] using htail

/-- A saturated chain in `W = L(F')` parameterized by `t ∈ {0, ..., q}`. -/
structure WChain (d : ℕ) where
  q : ℕ
  atIdx : (t : ℕ) → t ≤ q → WCoord d
  step : ∀ (t : ℕ) (ht : t + 1 ≤ q), WCoord.CoversW (atIdx t (by omega)) (atIdx (t + 1) ht)
  w1_mono : ∀ (t : ℕ) (ht : t + 1 ≤ q),
    (atIdx t (by omega)).inW1 = true → (atIdx (t + 1) ht).inW1 = true

namespace WChain

/-- Base height of the grid over `c`: `a + 1` if `c_0 ∈ W1` (giving the reviewer's Step 3 extra
hook `i = a + 1` whenever `q ≥ a + 1`), and `a` if `c_0 ∉ W1`. -/
def baseH {d : ℕ} (a : ℕ) (c : WChain d) : ℕ :=
  a + (if (c.atIdx 0 (Nat.zero_le _)).inW1 then 1 else 0)

/-- Height at step `t ≤ c.q`: `a + [c_t ∈ W1]`. -/
def heightAt {d : ℕ} (a : ℕ) (c : WChain d) (t : ℕ) (ht : t ≤ c.q) : ℕ :=
  a + (if (c.atIdx t ht).inW1 then 1 else 0)

theorem baseH_le_heightAt {d : ℕ} (a : ℕ) (c : WChain d) (t : ℕ) (ht : t ≤ c.q) :
    c.baseH a ≤ c.heightAt a t ht := by
  unfold baseH heightAt
  induction t with
  | zero => exact le_rfl
  | succ k ih =>
    have hprev := ih (by omega)
    cases h0 : (c.atIdx 0 (Nat.zero_le _)).inW1
    · simp
    · have hk : (c.atIdx k (by omega)).inW1 = true := by
        simp only [h0, ↓reduceIte] at hprev
        cases hkc : (c.atIdx k (by omega)).inW1 <;> simp [hkc] at hprev ⊢
      have hsucc := c.w1_mono k ht hk
      simp [hsucc]

theorem rank_atIdx {d : ℕ} (c : WChain d) (t : ℕ) (ht : t ≤ c.q) :
    (c.atIdx t ht).rank = (c.atIdx 0 (Nat.zero_le _)).rank + t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [WCoord.rank_of_coversW (c.step k ht), ih (by omega)]
    omega

/-- The **Cover Condition** for hook decomposition over `c`:
whenever `c_t ∈ W1` exceeds the base height `H = c.baseH a`, we have `q - t ≤ H`. -/
def HookCoverCond {d : ℕ} (a : ℕ) (c : WChain d) : Prop :=
  ∀ (t : ℕ) (ht : t ≤ c.q), c.baseH a < c.heightAt a t ht → c.q - t ≤ c.baseH a

/-- Coordinate list for hook `i ≤ min (c.baseH a) c.q`:
vertical leg `(i, 0), ..., (i, q - i)` followed by horizontal leg
`(i + 1, q - i), ..., (heightAt (q - i), q - i)`. -/
def hookCoords {d : ℕ} (a : ℕ) (c : WChain d) (i : ℕ) (hiH : i ≤ c.baseH a) (hiq : i ≤ c.q) :
    List (PeelCoord a d) :=
  let vert : List (PeelCoord a d) :=
    List.ofFn fun (t : Fin (c.q - i + 1)) =>
      have htq : t.val ≤ c.q := by have := t.isLt; omega
      ⟨i, c.atIdx t.val htq, le_trans hiH (c.baseH_le_heightAt a t.val htq)⟩
  let horiz : List (PeelCoord a d) :=
    List.ofFn fun (k : Fin (c.heightAt a (c.q - i) (by omega) - i)) =>
      have hklt : k.val < c.heightAt a (c.q - i) (by omega) - i := k.isLt
      ⟨i + 1 + k.val, c.atIdx (c.q - i) (by omega), by
        have : c.heightAt a (c.q - i) (by omega) =
            a + (if (c.atIdx (c.q - i) (by omega)).inW1 then 1 else 0) := rfl
        omega⟩
  vert ++ horiz

theorem hookCoords_ne_nil {d : ℕ} (a : ℕ) (c : WChain d) (i : ℕ)
    (hiH : i ≤ c.baseH a) (hiq : i ≤ c.q) :
    c.hookCoords a i hiH hiq ≠ [] := by
  unfold hookCoords
  intro h
  have h1 := List.append_eq_nil_iff.mp h
  have hlen := congrArg List.length h1.1
  simp at hlen

/-- Hook `i` as a `SaturatedChain (fencePoset [a, 2, 2, d])`. -/
def hookChain {d : ℕ} (a : ℕ) (c : WChain d) (i : ℕ)
    (hiH : i ≤ c.baseH a) (hiq : i ≤ c.q) :
    SaturatedChain (fencePoset [a, 2, 2, d]) where
  elems := (c.hookCoords a i hiH hiq).map PeelCoord.toIdeal
  nonempty := fun h => c.hookCoords_ne_nil a i hiH hiq (List.map_eq_nil_iff.mp h)
  isChain := by
    unfold hookCoords
    rw [List.map_append, List.map_ofFn, List.map_ofFn]
    refine isAdjacentRel_append ?_ ?_ ?_
    · refine isAdjacentRel_ofFn _ fun k hk => ?_
      exact PeelCoord.covers_of_coversW rfl (c.step k (by omega))
    · refine isAdjacentRel_ofFn _ fun k _ => ?_
      exact PeelCoord.covers_of_inc_aPrime rfl (by dsimp; omega)
    · intro hne1 hne2
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      have hlen1 : (List.ofFn (fun (t : Fin (c.q - i + 1)) =>
          PeelCoord.toIdeal ⟨i, c.atIdx t.val (by have := t.isLt; omega),
            le_trans hiH (c.baseH_le_heightAt a t.val (by have := t.isLt; omega))⟩)).length =
          c.q - i + 1 := List.length_ofFn
      have h1 : (List.ofFn (fun (t : Fin (c.q - i + 1)) =>
          PeelCoord.toIdeal ⟨i, c.atIdx t.val (by have := t.isLt; omega),
            le_trans hiH (c.baseH_le_heightAt a t.val (by have := t.isLt; omega))⟩))[
          (List.ofFn (fun (t : Fin (c.q - i + 1)) =>
            PeelCoord.toIdeal ⟨i, c.atIdx t.val (by have := t.isLt; omega),
              le_trans hiH (c.baseH_le_heightAt a t.val (by have := t.isLt; omega))⟩)).length - 1]'(by omega) =
          PeelCoord.toIdeal ⟨i, c.atIdx (c.q - i) (by omega),
            le_trans hiH (c.baseH_le_heightAt a (c.q - i) (by omega))⟩ := by
        rw [List.getElem_ofFn]
        congr 1
        apply PeelCoord.ext
        · rfl
        · dsimp only
          congr 1
          omega
      simp only [Function.comp_def] at hne1 hne2 ⊢
      rw [h1, List.getElem_ofFn]
      exact PeelCoord.covers_of_inc_aPrime rfl rfl

theorem hookChain_botRank {d : ℕ} (a : ℕ) (c : WChain d) (i : ℕ)
    (hiH : i ≤ c.baseH a) (hiq : i ≤ c.q) :
    (c.hookChain a i hiH hiq).botRank = i + (c.atIdx 0 (Nat.zero_le _)).rank := by
  unfold SaturatedChain.botRank SaturatedChain.bot hookChain hookCoords
  rw [List.head_eq_getElem_zero]
  simp only [List.map_append, List.map_ofFn]
  have hpos : 0 < (List.ofFn (PeelCoord.toIdeal ∘ fun (t : Fin (c.q - i + 1)) =>
      (⟨i, c.atIdx t.val (by have := t.isLt; omega),
        le_trans hiH (c.baseH_le_heightAt a t.val (by have := t.isLt; omega))⟩ : PeelCoord a d))).length := by
    rw [List.length_ofFn]; omega
  rw [List.getElem_append_left hpos, List.getElem_ofFn]
  simp only [Function.comp_apply, PeelCoord.toIdeal_rank, PeelCoord.rank]

theorem hookChain_topRank {d : ℕ} (a : ℕ) (c : WChain d) (i : ℕ)
    (hiH : i ≤ c.baseH a) (hiq : i ≤ c.q) :
    (c.hookChain a i hiH hiq).topRank =
      c.heightAt a (c.q - i) (by omega) + (c.atIdx (c.q - i) (by omega)).rank := by
  have hle : i ≤ c.heightAt a (c.q - i) (by omega) :=
    le_trans hiH (c.baseH_le_heightAt a (c.q - i) (by omega))
  unfold SaturatedChain.topRank SaturatedChain.top hookChain hookCoords
  rw [List.getLast_eq_getElem]
  simp only [List.map_append, List.map_ofFn]
  set L1 := List.ofFn (PeelCoord.toIdeal ∘ fun (t : Fin (c.q - i + 1)) =>
    (⟨i, c.atIdx t.val (by have := t.isLt; omega),
      le_trans hiH (c.baseH_le_heightAt a t.val (by have := t.isLt; omega))⟩ : PeelCoord a d))
  set L2 := List.ofFn (PeelCoord.toIdeal ∘ fun (k : Fin (c.heightAt a (c.q - i) (by omega) - i)) =>
    (⟨i + 1 + k.val, c.atIdx (c.q - i) (by omega), by
      have hklt := k.isLt
      have : c.heightAt a (c.q - i) (by omega) =
        a + (if (c.atIdx (c.q - i) (by omega)).inW1 then 1 else 0) := rfl
      omega⟩ : PeelCoord a d))
  have hL1 : L1.length = c.q - i + 1 := List.length_ofFn
  have hL2 : L2.length = c.heightAt a (c.q - i) (by omega) - i := List.length_ofFn
  by_cases hhor : c.heightAt a (c.q - i) (by omega) - i = 0
  · have heqi : i = c.heightAt a (c.q - i) (by omega) := by omega
    have hlt : (L1 ++ L2).length - 1 < L1.length := by rw [List.length_append, hL1, hL2, hhor]; omega
    rw [List.getElem_append_left hlt]
    have hget : L1[(L1 ++ L2).length - 1]'hlt =
        (PeelCoord.toIdeal ∘ fun (t : Fin (c.q - i + 1)) =>
          (⟨i, c.atIdx t.val (by have := t.isLt; omega),
            le_trans hiH (c.baseH_le_heightAt a t.val (by have := t.isLt; omega))⟩ : PeelCoord a d))
          ⟨(L1 ++ L2).length - 1, by rw [← hL1]; exact hlt⟩ := by
      dsimp only [L1]
      exact List.getElem_ofFn (h := hlt)
    rw [hget]
    simp only [Function.comp_apply, PeelCoord.toIdeal_rank, PeelCoord.rank]
    have hidx : (L1 ++ L2).length - 1 = c.q - i := by rw [List.length_append, hL1, hL2, hhor]; omega
    rw [c.rank_atIdx ((L1 ++ L2).length - 1), c.rank_atIdx (c.q - i), hidx]
    omega
  · have hge : L1.length ≤ (L1 ++ L2).length - 1 := by rw [List.length_append, hL1, hL2]; omega
    rw [List.getElem_append_right hge]
    have hlt2 : (L1 ++ L2).length - 1 - L1.length < L2.length := by
      rw [List.length_append, hL1, hL2]; omega
    have hget : L2[(L1 ++ L2).length - 1 - L1.length]'hlt2 =
        (PeelCoord.toIdeal ∘ fun (k : Fin (c.heightAt a (c.q - i) (by omega) - i)) =>
          (⟨i + 1 + k.val, c.atIdx (c.q - i) (by omega), by
            have hklt := k.isLt
            have : c.heightAt a (c.q - i) (by omega) =
              a + (if (c.atIdx (c.q - i) (by omega)).inW1 then 1 else 0) := rfl
            omega⟩ : PeelCoord a d))
          ⟨(L1 ++ L2).length - 1 - L1.length, by rw [← hL2]; exact hlt2⟩ := by
      dsimp only [L2]
      exact List.getElem_ofFn (h := hlt2)
    rw [hget]
    simp only [Function.comp_apply, PeelCoord.toIdeal_rank, PeelCoord.rank]
    have hidx : (L1 ++ L2).length - 1 - L1.length = c.heightAt a (c.q - i) (by omega) - i - 1 := by
      rw [List.length_append, hL1, hL2]; omega
    omega

/-- Exact rank sum of hook `i` over `c`:
`botRank + topRank = heightAt(q - i) + rank(c_0) + rank(c_q)`. -/
theorem hookChain_rank_sum {d : ℕ} (a : ℕ) (c : WChain d) (i : ℕ)
    (hiH : i ≤ c.baseH a) (hiq : i ≤ c.q) :
    (c.hookChain a i hiH hiq).botRank + (c.hookChain a i hiH hiq).topRank =
      c.heightAt a (c.q - i) (by omega) +
        (c.atIdx 0 (Nat.zero_le _)).rank + (c.atIdx c.q le_rfl).rank := by
  rw [c.hookChain_botRank, c.hookChain_topRank, c.rank_atIdx (c.q - i) (by omega),
    c.rank_atIdx c.q le_rfl]
  omega

/-- **Unique Hook-Index Characterization:**
a coordinate `p` belongs to `hookCoords a i` iff `p.w = c_t` for some `t ≤ q` with `min p.a' (q - t) = i`! -/
theorem mem_hookCoords_iff {d : ℕ} (a : ℕ) (c : WChain d) (i : ℕ)
    (hiH : i ≤ c.baseH a) (hiq : i ≤ c.q) (p : PeelCoord a d) :
    p ∈ c.hookCoords a i hiH hiq ↔
      ∃ (t : ℕ) (ht : t ≤ c.q), p.w = c.atIdx t ht ∧ min p.a' (c.q - t) = i := by
  unfold hookCoords
  simp only [List.mem_append, List.mem_ofFn]
  constructor
  · rintro (⟨t, hpeq⟩ | ⟨k, hpeq⟩)
    · have htlt : t.val < c.q - i + 1 := t.isLt
      have htq : t.val ≤ c.q := by omega
      have ha' : p.a' = i := (congrArg PeelCoord.a' hpeq).symm
      have hw : p.w = c.atIdx t.val htq := (congrArg PeelCoord.w hpeq).symm
      refine ⟨t.val, htq, hw, ?_⟩
      omega
    · have ha' : p.a' = i + 1 + k.val := (congrArg PeelCoord.a' hpeq).symm
      have hw : p.w = c.atIdx (c.q - i) (by omega) := (congrArg PeelCoord.w hpeq).symm
      refine ⟨c.q - i, by omega, hw, ?_⟩
      omega
  · rintro ⟨t, ht, hw, hmin⟩
    by_cases hcase : p.a' ≤ c.q - t
    · left
      have hai : p.a' = i := by omega
      refine ⟨⟨t, by omega⟩, ?_⟩
      apply PeelCoord.ext
      · exact hai.symm
      · exact hw.symm
    · right
      have hti : c.q - t = i := by omega
      have hteq : t = c.q - i := by omega
      subst hteq
      have hp_le : p.a' ≤ c.heightAt a (c.q - i) (by omega) := by
        have hpa := p.ha'
        unfold heightAt
        rw [← hw]
        exact hpa
      refine ⟨⟨p.a' - (i + 1), by omega⟩, ?_⟩
      apply PeelCoord.ext
      · dsimp; omega
      · exact hw.symm

/-- All hook chains over `c`: `i = 0, 1, ..., min (c.baseH a) c.q`. -/
def allHooks {d : ℕ} (a : ℕ) (c : WChain d) : List (SaturatedChain (fencePoset [a, 2, 2, d])) :=
  List.ofFn fun (i : Fin (min (c.baseH a) c.q + 1)) =>
    have hlt : i.val < min (c.baseH a) c.q + 1 := i.isLt
    c.hookChain a i.val (by omega) (by omega)

theorem allHooks_pairwise_disjoint {d : ℕ} (a : ℕ) (c : WChain d) :
    (c.allHooks a).Pairwise (fun c₁ c₂ => ∀ I, I ∈ c₁.elems → I ∉ c₂.elems) := by
  have hc_nodup : ∀ (t₁ t₂ : ℕ) (h1 : t₁ ≤ c.q) (h2 : t₂ ≤ c.q),
      c.atIdx t₁ h1 = c.atIdx t₂ h2 → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 heq
    have hr := congrArg WCoord.rank heq
    rw [c.rank_atIdx t₁ h1, c.rank_atIdx t₂ h2] at hr
    omega
  unfold allHooks
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij I hIi hIj
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn] at hIi hIj
  have hIi' : I ∈ (c.hookCoords a i _ _).map PeelCoord.toIdeal := hIi
  have hIj' : I ∈ (c.hookCoords a j _ _).map PeelCoord.toIdeal := hIj
  rcases List.mem_map.mp hIi' with ⟨p₁, hp₁, rfl⟩
  rcases List.mem_map.mp hIj' with ⟨p₂, hp₂, heq⟩
  have hpeq : p₁ = p₂ := (PeelCoord.peelEquiv a d).injective heq.symm
  subst hpeq
  obtain ⟨t₁, ht₁, hw₁, hm₁⟩ := (c.mem_hookCoords_iff a i _ _ p₁).mp hp₁
  obtain ⟨t₂, ht₂, hw₂, hm₂⟩ := (c.mem_hookCoords_iff a j _ _ p₁).mp hp₂
  have ht : t₁ = t₂ := hc_nodup t₁ t₂ ht₁ ht₂ (hw₁.symm.trans hw₂)
  subst ht
  omega

theorem allHooks_covers {d : ℕ} (a : ℕ) (c : WChain d) (hcond : c.HookCoverCond a)
    (p : PeelCoord a d) (t : ℕ) (ht : t ≤ c.q) (hw : p.w = c.atIdx t ht) :
    ∃ ch ∈ c.allHooks a, p.toIdeal ∈ ch.elems := by
  let i := min p.a' (c.q - t)
  have hiq : i ≤ c.q := by omega
  have hiH : i ≤ c.baseH a := by
    by_cases hle : p.a' ≤ c.baseH a
    · omega
    · have hgt : c.baseH a < c.heightAt a t ht := by
        have hpa := p.ha'
        unfold heightAt
        rw [← hw]
        omega
      have hqt := hcond t ht hgt
      omega
  refine ⟨c.hookChain a i hiH hiq, ?_, ?_⟩
  · unfold allHooks
    rw [List.mem_ofFn]
    exact ⟨⟨i, by omega⟩, rfl⟩
  · simp only [hookChain, List.mem_map]
    refine ⟨p, (c.mem_hookCoords_iff a i hiH hiq p).mpr ⟨t, ht, hw, rfl⟩, rfl⟩

theorem allHooks_mem_w {d : ℕ} (a : ℕ) (c : WChain d)
    {ch : SaturatedChain (fencePoset [a, 2, 2, d])} (hch : ch ∈ c.allHooks a)
    {I : OrderIdeal (fencePoset [a, 2, 2, d])} (hI : I ∈ ch.elems) :
    ∃ (t : ℕ) (ht : t ≤ c.q), (PeelCoord.fromIdeal I).w = c.atIdx t ht := by
  unfold allHooks at hch
  rcases List.mem_ofFn.mp hch with ⟨i, rfl⟩
  have hI' : I ∈ (c.hookCoords a i.val _ _).map PeelCoord.toIdeal := hI
  rcases List.mem_map.mp hI' with ⟨p, hp, rfl⟩
  obtain ⟨t, ht, hw, _⟩ := (c.mem_hookCoords_iff a i.val _ _ p).mp hp
  have hrt : PeelCoord.fromIdeal p.toIdeal = p := (PeelCoord.peelEquiv a d).left_inv p
  rw [hrt]
  exact ⟨t, ht, hw⟩

end WChain

/-! ## Section 3: Explicit `W`-Chain Partitions (`d ≥ 2` and `d = 1`) and Step-3 Repair Witness -/

def chainXAt (d t : ℕ) (_ht : t ≤ d + 4) : WCoord d :=
  if h0 : t ≤ d then ⟨t, Core.cEmpty, h0, by simp [Core.hasQ]⟩
  else if t = d + 1 then ⟨d, Core.cV, le_rfl, by simp [Core.hasQ]⟩
  else if t = d + 2 then ⟨d, Core.cVM1, le_rfl, by simp [Core.hasQ]⟩
  else if t = d + 3 then ⟨d, Core.cVM1M2, le_rfl, by simp [Core.hasQ]⟩
  else ⟨d, Core.cVM1M2Q, le_rfl, fun _ => rfl⟩

/-- Chain `X` for any `d ≥ 1` (length `d + 5`, `q = d + 4`, `u = 0, v = d + 4`, top 3 in `W1`). -/
def chainX (d : ℕ) : WChain d where
  q := d + 4
  atIdx := chainXAt d
  step t ht := by
    unfold chainXAt
    by_cases h0 : t + 1 ≤ d
    · have ht' : t ≤ d := by omega
      simp only [ht', h0, ↓reduceDIte]
      exact Or.inl ⟨rfl, rfl⟩
    · by_cases h1 : t = d
      · subst h1
        have hn1 : ¬ (t + 1 ≤ t) := by omega
        simp only [le_refl, hn1, ↓reduceDIte, ↓reduceIte]
        exact Or.inr ⟨rfl, by simp [Core.hasV, Core.hasM1, Core.hasM2, Core.hasQ, Core.card]⟩
      · by_cases h2 : t = d + 1
        · subst h2
          have hn1 : ¬ (d + 1 ≤ d) := by omega
          have hn2 : ¬ (d + 2 ≤ d) := by omega
          have hn3 : ¬ (d + 1 + 1 = d + 1) := by omega
          simp only [hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte]
          exact Or.inr ⟨rfl, by simp [Core.hasV, Core.hasM1, Core.hasM2, Core.hasQ, Core.card]⟩
        · by_cases h3 : t = d + 2
          · subst h3
            have hn1 : ¬ (d + 2 ≤ d) := by omega
            have hn2 : ¬ (d + 2 = d + 1) := by omega
            have hn3 : ¬ (d + 2 + 1 ≤ d) := by omega
            have hn4 : ¬ (d + 2 + 1 = d + 1) := by omega
            have hn5 : ¬ (d + 2 + 1 = d + 2) := by omega
            simp only [hn1, hn2, hn3, hn4, hn5, ↓reduceDIte, ↓reduceIte]
            exact Or.inr ⟨rfl, by simp [Core.hasV, Core.hasM1, Core.hasM2, Core.hasQ, Core.card]⟩
          · have ht3 : t = d + 3 := by omega
            subst ht3
            have hn1 : ¬ (d + 3 ≤ d) := by omega
            have hn2 : ¬ (d + 3 = d + 1) := by omega
            have hn3 : ¬ (d + 3 = d + 2) := by omega
            have hn4 : ¬ (d + 3 + 1 ≤ d) := by omega
            have hn5 : ¬ (d + 3 + 1 = d + 1) := by omega
            have hn6 : ¬ (d + 3 + 1 = d + 2) := by omega
            have hn7 : ¬ (d + 3 + 1 = d + 3) := by omega
            simp only [hn1, hn2, hn3, hn4, hn5, hn6, hn7, ↓reduceDIte, ↓reduceIte]
            exact Or.inr ⟨rfl, by simp [Core.hasV, Core.hasM1, Core.hasM2, Core.hasQ, Core.card]⟩
  w1_mono t ht hmem := by
    unfold chainXAt WCoord.inW1 at hmem ⊢
    split_ifs at hmem ⊢ <;> simp_all [Core.hasM1] <;> omega

def chainYAt (d : ℕ) (hd : 1 ≤ d) (t : ℕ) (_ht : t ≤ d + 2) : WCoord d :=
  if h0 : t ≤ d - 1 then ⟨t, Core.cV, by omega, by simp [Core.hasQ]⟩
  else if t = d then ⟨d - 1, Core.cVM2, by omega, by simp [Core.hasQ]⟩
  else if t = d + 1 then ⟨d, Core.cVM2, le_rfl, by simp [Core.hasQ]⟩
  else ⟨d, Core.cVM2Q, le_rfl, fun _ => rfl⟩

/-- Chain `Y` for any `d ≥ 1` (length `d + 3`, `q = d + 2`, `u = 1, v = d + 3`, none in `W1`). -/
def chainY (d : ℕ) (hd : 1 ≤ d) : WChain d where
  q := d + 2
  atIdx := chainYAt d hd
  step t ht := by
    unfold chainYAt
    by_cases h0 : t + 1 ≤ d - 1
    · have ht' : t ≤ d - 1 := by omega
      simp only [ht', h0, ↓reduceDIte]
      exact Or.inl ⟨rfl, rfl⟩
    · by_cases h1 : t = d - 1
      · subst h1
        have hle : d - 1 ≤ d - 1 := le_rfl
        have hn1 : ¬ (d - 1 + 1 ≤ d - 1) := by omega
        have heq1 : d - 1 + 1 = d := by omega
        simp only [hle, hn1, ↓reduceDIte]
        simp only [heq1, ↓reduceIte]
        unfold WCoord.CoversW
        right
        exact ⟨rfl, by simp [Core.hasV, Core.hasM1, Core.hasM2, Core.hasQ, Core.card]⟩
      · by_cases h2 : t = d
        · subst h2
          have hn1 : ¬ (t ≤ t - 1) := by omega
          have hn2 : ¬ (t + 1 ≤ t - 1) := by omega
          have hn3 : ¬ (t + 1 = t) := by omega
          simp only [hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte]
          left
          exact ⟨rfl, by dsimp; omega⟩
        · have ht1 : t = d + 1 := by omega
          subst ht1
          have hn1 : ¬ (d + 1 ≤ d - 1) := by omega
          have hn2 : ¬ (d + 1 = d) := by omega
          have hn3 : ¬ (d + 1 + 1 ≤ d - 1) := by omega
          have hn4 : ¬ (d + 1 + 1 = d) := by omega
          have hn5 : ¬ (d + 1 + 1 = d + 1) := by omega
          simp only [hn1, hn2, hn3, hn4, hn5, ↓reduceDIte, ↓reduceIte]
          exact Or.inr ⟨rfl, by simp [Core.hasV, Core.hasM1, Core.hasM2, Core.hasQ, Core.card]⟩
  w1_mono t ht hmem := by
    unfold chainYAt WCoord.inW1 at hmem ⊢
    split_ifs at hmem <;> simp [Core.hasM1] at hmem

def chainZAt (d : ℕ) (hd : 2 ≤ d) (t : ℕ) (_ht : t ≤ d) : WCoord d :=
  if h0 : t ≤ d - 2 then ⟨t, Core.cVM2, by omega, by simp [Core.hasQ]⟩
  else if t = d - 1 then ⟨d - 2, Core.cVM1M2, by omega, by simp [Core.hasQ]⟩
  else ⟨d - 1, Core.cVM1M2, by omega, by simp [Core.hasQ]⟩

/-- Chain `Z` for `d ≥ 2` (length `d + 1`, `q = d`, `u = 2, v = d + 2`, top 2 in `W1`). -/
def chainZ (d : ℕ) (hd : 2 ≤ d) : WChain d where
  q := d
  atIdx := chainZAt d hd
  step t ht := by
    unfold chainZAt
    by_cases h0 : t + 1 ≤ d - 2
    · have ht' : t ≤ d - 2 := by omega
      simp only [ht', h0, ↓reduceDIte]
      exact Or.inl ⟨rfl, rfl⟩
    · by_cases h1 : t = d - 2
      · subst h1
        have hle : d - 2 ≤ d - 2 := le_rfl
        have hn1 : ¬ (d - 2 + 1 ≤ d - 2) := by omega
        have heq1 : d - 2 + 1 = d - 1 := by omega
        simp only [hle, hn1, ↓reduceDIte]
        simp only [heq1, ↓reduceIte]
        unfold WCoord.CoversW
        right
        exact ⟨rfl, by simp [Core.hasV, Core.hasM1, Core.hasM2, Core.hasQ, Core.card]⟩
      · have ht1 : t = d - 1 := by omega
        subst ht1
        have hn1 : ¬ (d - 1 ≤ d - 2) := by omega
        have hn2 : ¬ (d - 1 + 1 ≤ d - 2) := by omega
        have hn3 : ¬ (d - 1 + 1 = d - 1) := by omega
        simp only [hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte]
        unfold WCoord.CoversW
        left
        exact ⟨rfl, by dsimp; omega⟩
  w1_mono t ht hmem := by
    unfold chainZAt WCoord.inW1 at hmem ⊢
    split_ifs at hmem ⊢ <;> simp_all [Core.hasM1] <;> omega

/-- Chain `S1` for `d ≥ 2` (length `d`, `q = d - 1`, `u = 2, v = d + 1`, ALL in `W1`!). -/
def chainS1 (d : ℕ) (hd : 2 ≤ d) : WChain d where
  q := d - 1
  atIdx t ht := ⟨t, Core.cVM1, by omega, by simp [Core.hasQ]⟩
  step _ _ := Or.inl ⟨rfl, rfl⟩
  w1_mono _ _ _ := rfl

/-- Chain `S2` for `d ≥ 3` (length `d - 2`, `q = d - 3`, `u = 3, v = d`, ALL in `W1`!). -/
def chainS2 (d : ℕ) (hd : 3 ≤ d) : WChain d where
  q := d - 3
  atIdx t ht := ⟨t, Core.cVM1M2, by omega, by simp [Core.hasQ]⟩
  step _ _ := Or.inl ⟨rfl, rfl⟩
  w1_mono _ _ _ := rfl

/-- Chain `S` for `d = 1` (length `2`, `q = 1`, `u = 2, v = 3`, ALL in `W1`!). -/
def chainS_d1 : WChain 1 where
  q := 1
  atIdx t _ :=
    if t = 0 then ⟨0, Core.cVM1, by omega, by simp [Core.hasQ]⟩
    else ⟨0, Core.cVM1M2, by omega, by simp [Core.hasQ]⟩
  step t ht := by
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact Or.inr ⟨rfl, by decide⟩
  w1_mono t _ _ := by
    dsimp only [WCoord.inW1]
    split_ifs <;> rfl

/-- **ERRATA #2 Step-3 Gap Witness:** on `S1`, when `d ≥ a + 2`, the coordinate
`(a + 1, (0, Core.cVM1))` lies in `L(F(a, 2, 2, d))` (with hook index `min (a + 1) (d - 1) = a + 1`)
and is therefore missed by every unrepaired hook `i ≤ a`. -/
theorem unrepaired_step3_misses_point (a d : ℕ) (hd : a + 2 ≤ d) :
    let p : PeelCoord a d :=
      ⟨a + 1, ⟨0, Core.cVM1, Nat.zero_le d, by simp [Core.hasQ]⟩, by simp [WCoord.inW1, Core.hasM1]⟩
    ∀ (i : ℕ) (hiH : i ≤ (chainS1 d (by omega)).baseH a) (hiq : i ≤ (chainS1 d (by omega)).q),
      i ≤ a → p ∉ (chainS1 d (by omega)).hookCoords a i hiH hiq := by
  intro p i hiH hiq hia hmem
  obtain ⟨t, ht, hw, hmin⟩ := ((chainS1 d (by omega)).mem_hookCoords_iff a i hiH hiq p).mp hmem
  have ht0 : t = 0 := by
    have hm := congrArg WCoord.m hw
    simpa [p, chainS1] using hm.symm
  subst ht0
  dsimp only [p, chainS1] at hmin
  omega

/-- Generic gluing lemma: given a list of `WChain d` that partition `WCoord d` (disjoint & covering)
and each satisfy `HookCoverCond a` and BCD rank sums, their concatenated `allHooks` form a
`ChainDecomp (fencePoset [a, 2, 2, d])` satisfying `IsBCD` and `IsNCD`. -/
private theorem build_peel_bcd {a d : ℕ} (ws : List (WChain d))
    (hdisj : ws.Pairwise (fun c₁ c₂ =>
      ∀ (t₁ : ℕ) (h1 : t₁ ≤ c₁.q) (t₂ : ℕ) (h2 : t₂ ≤ c₂.q), c₁.atIdx t₁ h1 ≠ c₂.atIdx t₂ h2))
    (hcover : ∀ w : WCoord d, ∃ c ∈ ws, ∃ (t : ℕ) (ht : t ≤ c.q), w = c.atIdx t ht)
    (hcond : ∀ c ∈ ws, c.HookCoverCond a)
    (hbcd : ∀ c ∈ ws, ∀ (i : ℕ) (_hiH : i ≤ c.baseH a) (hiq : i ≤ c.q),
      c.heightAt a (c.q - i) (by omega) + (c.atIdx 0 (Nat.zero_le _)).rank +
        (c.atIdx c.q le_rfl).rank = a + d + 5 ∨
      c.heightAt a (c.q - i) (by omega) + (c.atIdx 0 (Nat.zero_le _)).rank +
        (c.atIdx c.q le_rfl).rank + 1 = a + d + 5) :
    ∃ cd : ChainDecomp (fencePoset [a, 2, 2, d]), IsBCD cd ∧ IsNCD cd := by
  have hpw : (ws.flatMap (fun c => c.allHooks a)).Pairwise
      (fun ch₁ ch₂ => ∀ I, I ∈ ch₁.elems → I ∉ ch₂.elems) := by
    clear hcover hcond hbcd
    induction ws with
    | nil => exact List.Pairwise.nil
    | cons c rest ih =>
      rcases List.pairwise_cons.mp hdisj with ⟨hc_disj, hrest_disj⟩
      simp only [List.flatMap_cons]
      rw [List.pairwise_append]
      refine ⟨c.allHooks_pairwise_disjoint a, ih hrest_disj, ?_⟩
      intro ch₁ hch₁ ch₂ hch₂ I hI₁ hI₂
      rcases List.mem_flatMap.mp hch₂ with ⟨c₂, hc₂, hch₂'⟩
      obtain ⟨t₁, ht₁, hw₁⟩ := c.allHooks_mem_w a hch₁ hI₁
      obtain ⟨t₂, ht₂, hw₂⟩ := c₂.allHooks_mem_w a hch₂' hI₂
      exact hc_disj c₂ hc₂ t₁ ht₁ t₂ ht₂ (hw₁.symm.trans hw₂)
  let cd : ChainDecomp (fencePoset [a, 2, 2, d]) :=
    { chains := ws.flatMap (fun c => c.allHooks a)
      pairwise_disjoint := hpw
      covers_all := fun I => by
        let p := PeelCoord.fromIdeal I
        obtain ⟨c, hc, t, ht, hw⟩ := hcover p.w
        obtain ⟨ch, hch, hmem⟩ := c.allHooks_covers a (hcond c hc) p t ht hw
        have hIeq : p.toIdeal = I := (PeelCoord.peelEquiv a d).right_inv I
        exact ⟨ch, List.mem_flatMap.mpr ⟨c, hc, hch⟩, hIeq ▸ hmem⟩ }
  have hcd_bcd : IsBCD cd := by
    intro ch hch
    rcases List.mem_flatMap.mp hch with ⟨c, hc, hch'⟩
    unfold WChain.allHooks at hch'
    rcases List.mem_ofFn.mp hch' with ⟨i, rfl⟩
    have hlt : i.val < min (c.baseH a) c.q + 1 := i.isLt
    have hcard : Fintype.card (Fin (([a, 2, 2, d] : List ℕ).sum + 1)) = a + d + 5 := by
      rw [Fintype.card_fin, sum_a22d]
    rw [hcard, c.hookChain_rank_sum]
    exact hbcd c hc i.val (by omega) (by omega)
  exact ⟨cd, hcd_bcd, hcd_bcd.isNCD⟩

private theorem chainX_cond (a d : ℕ) (ha : 2 ≤ a) : (chainX d).HookCoverCond a := by
  intro t ht hlt
  have h0 : ((chainX d).atIdx 0 (Nat.zero_le _)).inW1 = false := by
    simp [chainX, chainXAt, WCoord.inW1, Core.hasM1]
  have hbase : (chainX d).baseH a = a := by simp [WChain.baseH, h0]
  rw [hbase] at hlt ⊢
  unfold WChain.heightAt at hlt
  have hw1 : ((chainX d).atIdx t ht).inW1 = true := by
    cases h : ((chainX d).atIdx t ht).inW1 <;> simp [h] at hlt ⊢
  dsimp only [chainX, chainXAt, WCoord.inW1] at hw1 ⊢
  split_ifs at hw1 <;> simp [Core.hasM1] at hw1 <;> omega

private theorem chainY_cond (a d : ℕ) (hd : 1 ≤ d) : (chainY d hd).HookCoverCond a := by
  intro t ht hlt
  have h0 : ((chainY d hd).atIdx 0 (Nat.zero_le _)).inW1 = false := by
    simp [chainY, chainYAt, WCoord.inW1, Core.hasM1]
  have hw1 : ((chainY d hd).atIdx t ht).inW1 = false := by
    dsimp only [chainY, chainYAt, WCoord.inW1]; split_ifs <;> rfl
  simp [WChain.baseH, WChain.heightAt, h0, hw1] at hlt

private theorem chainZ_cond (a d : ℕ) (ha : 2 ≤ a) (hd : 2 ≤ d) : (chainZ d hd).HookCoverCond a := by
  intro t ht hlt
  have h0 : ((chainZ d hd).atIdx 0 (Nat.zero_le _)).inW1 = false := by
    simp [chainZ, chainZAt, WCoord.inW1, Core.hasM1]
  have hbase : (chainZ d hd).baseH a = a := by simp [WChain.baseH, h0]
  rw [hbase] at hlt ⊢
  unfold WChain.heightAt at hlt
  have hw1 : ((chainZ d hd).atIdx t ht).inW1 = true := by
    cases h : ((chainZ d hd).atIdx t ht).inW1 <;> simp [h] at hlt ⊢
  dsimp only [chainZ, chainZAt, WCoord.inW1] at hw1 ⊢
  split_ifs at hw1 <;> simp [Core.hasM1] at hw1 <;> omega

private theorem chainX_bcd (a d i : ℕ) (hiq : i ≤ (chainX d).q) :
    (chainX d).heightAt a ((chainX d).q - i) (by omega) +
      ((chainX d).atIdx 0 (Nat.zero_le _)).rank + ((chainX d).atIdx (chainX d).q le_rfl).rank = a + d + 5 ∨
    (chainX d).heightAt a ((chainX d).q - i) (by omega) +
      ((chainX d).atIdx 0 (Nat.zero_le _)).rank + ((chainX d).atIdx (chainX d).q le_rfl).rank + 1 = a + d + 5 := by
  have h0 : ((chainX d).atIdx 0 (Nat.zero_le _)).rank = 0 := by
    simp [chainX, chainXAt, WCoord.rank, Core.card]
  have hq : ((chainX d).atIdx (chainX d).q le_rfl).rank = d + 4 := by
    have hn1 : ¬ (d + 4 ≤ d) := by omega
    have hn2 : ¬ (d + 4 = d + 1) := by omega
    have hn3 : ¬ (d + 4 = d + 2) := by omega
    have hn4 : ¬ (d + 4 = d + 3) := by omega
    simp only [chainX, chainXAt, hn1, hn2, hn3, hn4, ↓reduceDIte, ↓reduceIte, WCoord.rank, Core.card]
  rw [h0, hq]; unfold WChain.heightAt
  cases ((chainX d).atIdx ((chainX d).q - i) (by omega)).inW1 <;> simp <;> omega

private theorem chainY_bcd (a d : ℕ) (hd : 1 ≤ d) (i : ℕ) (hiq : i ≤ (chainY d hd).q) :
    (chainY d hd).heightAt a ((chainY d hd).q - i) (by omega) +
      ((chainY d hd).atIdx 0 (Nat.zero_le _)).rank + ((chainY d hd).atIdx (chainY d hd).q le_rfl).rank = a + d + 5 ∨
    (chainY d hd).heightAt a ((chainY d hd).q - i) (by omega) +
      ((chainY d hd).atIdx 0 (Nat.zero_le _)).rank + ((chainY d hd).atIdx (chainY d hd).q le_rfl).rank + 1 = a + d + 5 := by
  have h0 : ((chainY d hd).atIdx 0 (Nat.zero_le _)).rank = 1 := by
    simp [chainY, chainYAt, WCoord.rank, Core.card]
  have hq : ((chainY d hd).atIdx (chainY d hd).q le_rfl).rank = d + 3 := by
    have hn1 : ¬ (d + 2 ≤ d - 1) := by omega
    have hn2 : ¬ (d + 2 = d) := by omega
    have hn3 : ¬ (d + 2 = d + 1) := by omega
    simp only [chainY, chainYAt, hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte, WCoord.rank, Core.card]
  have hw1 : ((chainY d hd).atIdx ((chainY d hd).q - i) (by omega)).inW1 = false := by
    dsimp only [chainY, chainYAt, WCoord.inW1]; split_ifs <;> rfl
  rw [h0, hq]; unfold WChain.heightAt; rw [hw1]; right; simp; omega

private theorem chainZ_bcd (a d : ℕ) (hd : 2 ≤ d) (i : ℕ) (hiq : i ≤ (chainZ d hd).q) :
    (chainZ d hd).heightAt a ((chainZ d hd).q - i) (by omega) +
      ((chainZ d hd).atIdx 0 (Nat.zero_le _)).rank + ((chainZ d hd).atIdx (chainZ d hd).q le_rfl).rank = a + d + 5 ∨
    (chainZ d hd).heightAt a ((chainZ d hd).q - i) (by omega) +
      ((chainZ d hd).atIdx 0 (Nat.zero_le _)).rank + ((chainZ d hd).atIdx (chainZ d hd).q le_rfl).rank + 1 = a + d + 5 := by
  have h0 : ((chainZ d hd).atIdx 0 (Nat.zero_le _)).rank = 2 := by
    simp [chainZ, chainZAt, WCoord.rank, Core.card]
  have hq : ((chainZ d hd).atIdx (chainZ d hd).q le_rfl).rank = d + 2 := by
    have hn1 : ¬ (d ≤ d - 2) := by omega
    have hn2 : ¬ (d = d - 1) := by omega
    simp only [chainZ, chainZAt, hn1, hn2, ↓reduceDIte, ↓reduceIte, WCoord.rank, Core.card]
    omega
  rw [h0, hq]; unfold WChain.heightAt
  cases ((chainZ d hd).atIdx ((chainZ d hd).q - i) (by omega)).inW1 <;> simp <;> omega

private theorem disj_XY (d : ℕ) (hd : 1 ≤ d) (t₁ : ℕ) (h1 : t₁ ≤ (chainX d).q)
    (t₂ : ℕ) (h2 : t₂ ≤ (chainY d hd).q) :
    (chainX d).atIdx t₁ h1 ≠ (chainY d hd).atIdx t₂ h2 := by
  intro heq
  dsimp only [chainX, chainY, chainXAt, chainYAt] at heq h1 h2
  split_ifs at heq <;> simp only [WCoord.mk.injEq] at heq <;>
    first | exact Core.noConfusion heq.2 | omega

private theorem disj_XZ (d : ℕ) (hd : 2 ≤ d) (t₁ : ℕ) (h1 : t₁ ≤ (chainX d).q)
    (t₂ : ℕ) (h2 : t₂ ≤ (chainZ d hd).q) :
    (chainX d).atIdx t₁ h1 ≠ (chainZ d hd).atIdx t₂ h2 := by
  intro heq
  dsimp only [chainX, chainZ, chainXAt, chainZAt] at heq h1 h2
  split_ifs at heq <;> simp only [WCoord.mk.injEq] at heq <;>
    first | exact Core.noConfusion heq.2 | omega

private theorem disj_XS1 (d : ℕ) (hd : 2 ≤ d) (t₁ : ℕ) (h1 : t₁ ≤ (chainX d).q)
    (t₂ : ℕ) (h2 : t₂ ≤ (chainS1 d hd).q) :
    (chainX d).atIdx t₁ h1 ≠ (chainS1 d hd).atIdx t₂ h2 := by
  intro heq
  dsimp only [chainX, chainS1, chainXAt] at heq h1 h2
  split_ifs at heq <;> simp only [WCoord.mk.injEq] at heq <;>
    first | exact Core.noConfusion heq.2 | omega

private theorem disj_YZ (d : ℕ) (hd : 2 ≤ d) (t₁ : ℕ) (h1 : t₁ ≤ (chainY d (by omega)).q)
    (t₂ : ℕ) (h2 : t₂ ≤ (chainZ d hd).q) :
    (chainY d (by omega)).atIdx t₁ h1 ≠ (chainZ d hd).atIdx t₂ h2 := by
  intro heq
  dsimp only [chainY, chainZ, chainYAt, chainZAt] at heq h1 h2
  split_ifs at heq <;> simp only [WCoord.mk.injEq] at heq <;>
    first | exact Core.noConfusion heq.2 | omega

private theorem disj_YS1 (d : ℕ) (hd : 2 ≤ d) (t₁ : ℕ) (h1 : t₁ ≤ (chainY d (by omega)).q)
    (t₂ : ℕ) (h2 : t₂ ≤ (chainS1 d hd).q) :
    (chainY d (by omega)).atIdx t₁ h1 ≠ (chainS1 d hd).atIdx t₂ h2 := by
  intro heq
  dsimp only [chainY, chainS1, chainYAt] at heq
  split_ifs at heq <;> cases heq

private theorem disj_ZS1 (d : ℕ) (hd : 2 ≤ d) (t₁ : ℕ) (h1 : t₁ ≤ (chainZ d hd).q)
    (t₂ : ℕ) (h2 : t₂ ≤ (chainS1 d hd).q) :
    (chainZ d hd).atIdx t₁ h1 ≠ (chainS1 d hd).atIdx t₂ h2 := by
  intro heq
  dsimp only [chainZ, chainS1, chainZAt] at heq
  split_ifs at heq <;> cases heq

private theorem cover_ge3 (d : ℕ) (h3 : 3 ≤ d) (w : WCoord d) :
    ∃ c ∈ [chainX d, chainY d (by omega), chainZ d (by omega), chainS1 d (by omega), chainS2 d h3],
      ∃ (t : ℕ) (ht : t ≤ c.q), w = c.atIdx t ht := by
  rcases w with ⟨m, core, hm, hQ⟩
  cases core
  · refine ⟨chainX d, List.mem_cons_self .., m, by dsimp [chainX]; omega, ?_⟩
    apply WCoord.ext <;> simp [chainX, chainXAt, hm]
  · by_cases hmd : m = d
    · subst m
      refine ⟨chainX d, List.mem_cons_self .., d + 1, by dsimp [chainX]; omega, ?_⟩
      have hn1 : ¬ (d + 1 ≤ d) := by omega
      apply WCoord.ext <;> simp [chainX, chainXAt, hn1]
    · refine ⟨chainY d (by omega), by simp, m, by dsimp [chainY]; omega, ?_⟩
      have hle : m ≤ d - 1 := by omega
      apply WCoord.ext <;> simp [chainY, chainYAt, hle]
  · by_cases hmd : m = d
    · subst m
      refine ⟨chainX d, List.mem_cons_self .., d + 2, by dsimp [chainX]; omega, ?_⟩
      have hn1 : ¬ (d + 2 ≤ d) := by omega
      apply WCoord.ext <;> simp [chainX, chainXAt, hn1]
    · refine ⟨chainS1 d (by omega), by simp, m, by dsimp [chainS1]; omega, ?_⟩
      apply WCoord.ext <;> simp [chainS1]
  · by_cases h1 : m ≤ d - 2
    · refine ⟨chainZ d (by omega), by simp, m, by dsimp [chainZ]; omega, ?_⟩
      apply WCoord.ext <;> simp [chainZ, chainZAt, h1]
    · by_cases h2 : m = d - 1
      · refine ⟨chainY d (by omega), by simp, d, by dsimp [chainY]; omega, ?_⟩
        have hn1 : ¬ (d ≤ d - 1) := by omega
        apply WCoord.ext <;> simp [chainY, chainYAt, hn1, h2]
      · have hmd : m = d := by omega
        subst m
        refine ⟨chainY d (by omega), by simp, d + 1, by dsimp [chainY]; omega, ?_⟩
        have hn1 : ¬ (d + 1 ≤ d - 1) := by omega
        apply WCoord.ext <;> simp [chainY, chainYAt, hn1]
  · by_cases h1 : m ≤ d - 3
    · refine ⟨chainS2 d h3, by simp, m, by dsimp [chainS2]; omega, ?_⟩
      apply WCoord.ext <;> simp [chainS2]
    · by_cases h2 : m = d - 2
      · refine ⟨chainZ d (by omega), by simp, d - 1, by dsimp [chainZ]; omega, ?_⟩
        have hn1 : ¬ (d - 1 ≤ d - 2) := by omega
        apply WCoord.ext <;> simp [chainZ, chainZAt, hn1, h2]
      · by_cases h3' : m = d - 1
        · refine ⟨chainZ d (by omega), by simp, d, by dsimp [chainZ]; omega, ?_⟩
          have hn1 : ¬ (d ≤ d - 2) := by omega
          have hn2 : ¬ (d = d - 1) := by omega
          apply WCoord.ext <;> simp [chainZ, chainZAt, hn1, hn2, h3']
        · have hmd : m = d := by omega
          subst m
          refine ⟨chainX d, List.mem_cons_self .., d + 3, by dsimp [chainX]; omega, ?_⟩
          have hn1 : ¬ (d + 3 ≤ d) := by omega
          apply WCoord.ext <;> simp [chainX, chainXAt, hn1]
  · have hmd : m = d := hQ rfl
    subst m
    refine ⟨chainY d (by omega), by simp, d + 2, by dsimp [chainY]; omega, ?_⟩
    have hn1 : ¬ (d + 2 ≤ d - 1) := by omega
    apply WCoord.ext <;> simp [chainY, chainYAt, hn1]
  · have hmd : m = d := hQ rfl
    subst m
    refine ⟨chainX d, List.mem_cons_self .., d + 4, by dsimp [chainX]; omega, ?_⟩
    have hn1 : ¬ (d + 4 ≤ d) := by omega
    apply WCoord.ext <;> simp [chainX, chainXAt, hn1]

private theorem cover_eq2 (w : WCoord 2) :
    ∃ c ∈ [chainX 2, chainY 2 (by omega), chainZ 2 le_rfl, chainS1 2 le_rfl],
      ∃ (t : ℕ) (ht : t ≤ c.q), w = c.atIdx t ht := by
  rcases w with ⟨m, core, hm, hQ⟩
  cases core
  · refine ⟨chainX 2, List.mem_cons_self .., m, by dsimp [chainX]; omega, ?_⟩
    apply WCoord.ext <;> simp [chainX, chainXAt, hm]
  · by_cases hmd : m = 2
    · subst hmd
      refine ⟨chainX 2, List.mem_cons_self .., 3, by dsimp [chainX]; omega, ?_⟩
      apply WCoord.ext <;> simp [chainX, chainXAt]
    · refine ⟨chainY 2 (by omega), by simp, m, by dsimp [chainY]; omega, ?_⟩
      have hle : m ≤ 1 := by omega
      apply WCoord.ext <;> simp [chainY, chainYAt, hle]
  · by_cases hmd : m = 2
    · subst hmd
      refine ⟨chainX 2, List.mem_cons_self .., 4, by dsimp [chainX]; omega, ?_⟩
      apply WCoord.ext <;> simp [chainX, chainXAt]
    · refine ⟨chainS1 2 le_rfl, by simp, m, by dsimp [chainS1]; omega, ?_⟩
      apply WCoord.ext <;> simp [chainS1]
  · by_cases h1 : m = 0
    · subst h1
      refine ⟨chainZ 2 le_rfl, by simp, 0, by dsimp [chainZ]; omega, ?_⟩
      apply WCoord.ext <;> simp [chainZ, chainZAt]
    · by_cases h2 : m = 1
      · subst h2
        refine ⟨chainY 2 (by omega), by simp, 2, by dsimp [chainY]; omega, ?_⟩
        apply WCoord.ext <;> simp [chainY, chainYAt]
      · have hmd : m = 2 := by omega
        subst hmd
        refine ⟨chainY 2 (by omega), by simp, 3, by dsimp [chainY]; omega, ?_⟩
        apply WCoord.ext <;> simp [chainY, chainYAt]
  · by_cases h1 : m = 0
    · subst h1
      refine ⟨chainZ 2 le_rfl, by simp, 1, by dsimp [chainZ]; omega, ?_⟩
      apply WCoord.ext <;> simp [chainZ, chainZAt]
    · by_cases h2 : m = 1
      · subst h2
        refine ⟨chainZ 2 le_rfl, by simp, 2, by dsimp [chainZ]; omega, ?_⟩
        apply WCoord.ext <;> simp [chainZ, chainZAt]
      · have hmd : m = 2 := by omega
        subst hmd
        refine ⟨chainX 2, List.mem_cons_self .., 5, by dsimp [chainX]; omega, ?_⟩
        apply WCoord.ext <;> simp [chainX, chainXAt]
  · have hmd : m = 2 := hQ rfl
    subst hmd
    refine ⟨chainY 2 (by omega), by simp, 4, by dsimp [chainY]; omega, ?_⟩
    apply WCoord.ext <;> simp [chainY, chainYAt]
  · have hmd : m = 2 := hQ rfl
    subst hmd
    refine ⟨chainX 2, List.mem_cons_self .., 6, by dsimp [chainX]; omega, ?_⟩
    apply WCoord.ext <;> simp [chainX, chainXAt]

/-- Unconditional repaired peel BCD for all `a ≥ 2, d ≥ 2`. -/
theorem exists_bcd_F_a22d_ge2 (a d : ℕ) (ha : 2 ≤ a) (hd : 2 ≤ d) :
    ∃ cd : ChainDecomp (fencePoset [a, 2, 2, d]), IsBCD cd ∧ IsNCD cd := by
  by_cases h3 : 3 ≤ d
  · refine build_peel_bcd [chainX d, chainY d (by omega), chainZ d hd, chainS1 d hd, chainS2 d h3]
      ?_ (cover_ge3 d h3) ?_ ?_
    · have hXS2 : ∀ t₁ (h1 : t₁ ≤ (chainX d).q) t₂ (h2 : t₂ ≤ (chainS2 d h3).q),
          (chainX d).atIdx t₁ h1 ≠ (chainS2 d h3).atIdx t₂ h2 := by
        intro t₁ h1 t₂ h2 heq
        dsimp only [chainX, chainS2, chainXAt] at heq h1 h2
        split_ifs at heq <;> simp only [WCoord.mk.injEq] at heq <;>
          first | exact Core.noConfusion heq.2 | omega
      have hYS2 : ∀ t₁ (h1 : t₁ ≤ (chainY d (by omega)).q) t₂ (h2 : t₂ ≤ (chainS2 d h3).q),
          (chainY d (by omega)).atIdx t₁ h1 ≠ (chainS2 d h3).atIdx t₂ h2 := by
        intro t₁ h1 t₂ h2 heq
        dsimp only [chainY, chainS2, chainYAt] at heq
        split_ifs at heq <;> cases heq
      have hZS2 : ∀ t₁ (h1 : t₁ ≤ (chainZ d hd).q) t₂ (h2 : t₂ ≤ (chainS2 d h3).q),
          (chainZ d hd).atIdx t₁ h1 ≠ (chainS2 d h3).atIdx t₂ h2 := by
        intro t₁ h1 t₂ h2 heq
        have hm := congrArg WCoord.m heq; have hc := congrArg WCoord.core heq
        dsimp only [chainZ, chainS2, chainZAt] at hm hc h1 h2
        split_ifs at hm hc <;> simp_all <;> omega
      have hS1S2 : ∀ t₁ (h1 : t₁ ≤ (chainS1 d hd).q) t₂ (h2 : t₂ ≤ (chainS2 d h3).q),
          (chainS1 d hd).atIdx t₁ h1 ≠ (chainS2 d h3).atIdx t₂ h2 := by
        intro t₁ h1 t₂ h2 heq
        have hc := congrArg WCoord.core heq
        simp [chainS1, chainS2] at hc
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
      exact ⟨⟨disj_XY d (by omega), disj_XZ d hd, disj_XS1 d hd, hXS2⟩,
        ⟨disj_YZ d hd, disj_YS1 d hd, hYS2⟩, ⟨disj_ZS1 d hd, hZS2⟩, hS1S2⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact chainX_cond a d ha
      · exact chainY_cond a d (by omega)
      · exact chainZ_cond a d ha hd
      · intro t ht hlt; simp [WChain.baseH, WChain.heightAt, chainS1, WCoord.inW1, Core.hasM1] at hlt
      · intro t ht hlt; simp [WChain.baseH, WChain.heightAt, chainS2, WCoord.inW1, Core.hasM1] at hlt
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · intro i _ hiq; exact chainX_bcd a d i hiq
      · intro i _ hiq; exact chainY_bcd a d (by omega) i hiq
      · intro i _ hiq; exact chainZ_bcd a d hd i hiq
      · intro i _ hiq
        right; simp only [WChain.heightAt, chainS1, WCoord.inW1, Core.hasM1, ↓reduceIte,
          WCoord.rank, Core.card]; omega
      · intro i _ hiq
        right; simp only [WChain.heightAt, chainS2, WCoord.inW1, Core.hasM1, ↓reduceIte,
          WCoord.rank, Core.card]; omega
  · have hd2 : d = 2 := by omega
    subst hd2
    refine build_peel_bcd [chainX 2, chainY 2 (by omega), chainZ 2 le_rfl, chainS1 2 le_rfl]
      ?_ cover_eq2 ?_ ?_
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
      exact ⟨⟨disj_XY 2 (by omega), disj_XZ 2 le_rfl, disj_XS1 2 le_rfl⟩,
        ⟨disj_YZ 2 le_rfl, disj_YS1 2 le_rfl⟩, disj_ZS1 2 le_rfl⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact chainX_cond a 2 ha
      · exact chainY_cond a 2 (by omega)
      · exact chainZ_cond a 2 ha le_rfl
      · intro t ht hlt; simp [WChain.baseH, WChain.heightAt, chainS1, WCoord.inW1, Core.hasM1] at hlt
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · intro i _ hiq; exact chainX_bcd a 2 i hiq
      · intro i _ hiq; exact chainY_bcd a 2 (by omega) i hiq
      · intro i _ hiq; exact chainZ_bcd a 2 le_rfl i hiq
      · intro i _ hiq
        right; simp only [WChain.heightAt, chainS1, WCoord.inW1, Core.hasM1, ↓reduceIte,
          WCoord.rank, Core.card]

/-- Unconditional repaired peel BCD for `a ≥ 2, d = 1`. -/
theorem exists_bcd_F_a221 (a : ℕ) (ha : 2 ≤ a) :
    ∃ cd : ChainDecomp (fencePoset [a, 2, 2, 1]), IsBCD cd ∧ IsNCD cd := by
  let cX := chainX 1
  let cY := chainY 1 le_rfl
  let cS := chainS_d1
  refine build_peel_bcd [cX, cY, cS] ?_ ?_ ?_ ?_
  · have hXS : ∀ t₁ (h1 : t₁ ≤ cX.q) t₂ (h2 : t₂ ≤ cS.q), cX.atIdx t₁ h1 ≠ cS.atIdx t₂ h2 := by
      intro t₁ h1 t₂ h2 heq
      dsimp only [cX, cS, chainX, chainS_d1, chainXAt] at heq h1 h2
      split_ifs at heq <;> simp only [WCoord.mk.injEq] at heq <;>
        first | exact Core.noConfusion heq.2 | omega
    have hYS : ∀ t₁ (h1 : t₁ ≤ cY.q) t₂ (h2 : t₂ ≤ cS.q), cY.atIdx t₁ h1 ≠ cS.atIdx t₂ h2 := by
      intro t₁ h1 t₂ h2 heq
      dsimp only [cY, cS, chainY, chainS_d1, chainYAt] at heq
      split_ifs at heq <;> cases heq
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
    exact ⟨⟨disj_XY 1 le_rfl, hXS⟩, hYS⟩
  · intro w
    rcases w with ⟨m, core, hm, hQ⟩
    cases core
    · refine ⟨cX, List.mem_cons_self .., m, by dsimp [cX, chainX]; omega, ?_⟩
      apply WCoord.ext <;> simp [cX, chainX, chainXAt, hm]
    · have hcase : m = 0 ∨ m = 1 := by omega
      rcases hcase with rfl | rfl
      · refine ⟨cY, by simp, 0, by dsimp [cY, chainY]; omega, ?_⟩
        apply WCoord.ext <;> simp [cY, chainY, chainYAt]
      · refine ⟨cX, List.mem_cons_self .., 2, by dsimp [cX, chainX]; omega, ?_⟩
        apply WCoord.ext <;> simp [cX, chainX, chainXAt]
    · have hcase : m = 0 ∨ m = 1 := by omega
      rcases hcase with rfl | rfl
      · refine ⟨cS, by simp, 0, by dsimp [cS, chainS_d1]; omega, ?_⟩
        apply WCoord.ext <;> simp [cS, chainS_d1]
      · refine ⟨cX, List.mem_cons_self .., 3, by dsimp [cX, chainX]; omega, ?_⟩
        apply WCoord.ext <;> simp [cX, chainX, chainXAt]
    · have hcase : m = 0 ∨ m = 1 := by omega
      rcases hcase with rfl | rfl
      · refine ⟨cY, by simp, 1, by dsimp [cY, chainY]; omega, ?_⟩
        apply WCoord.ext <;> simp [cY, chainY, chainYAt]
      · refine ⟨cY, by simp, 2, by dsimp [cY, chainY]; omega, ?_⟩
        apply WCoord.ext <;> simp [cY, chainY, chainYAt]
    · have hcase : m = 0 ∨ m = 1 := by omega
      rcases hcase with rfl | rfl
      · refine ⟨cS, by simp, 1, by dsimp [cS, chainS_d1]; omega, ?_⟩
        apply WCoord.ext <;> simp [cS, chainS_d1]
      · refine ⟨cX, List.mem_cons_self .., 4, by dsimp [cX, chainX]; omega, ?_⟩
        apply WCoord.ext <;> simp [cX, chainX, chainXAt]
    · have hm1 : m = 1 := hQ rfl
      subst hm1
      refine ⟨cY, by simp, 3, by dsimp [cY, chainY]; omega, ?_⟩
      apply WCoord.ext <;> simp [cY, chainY, chainYAt]
    · have hm1 : m = 1 := hQ rfl
      subst hm1
      refine ⟨cX, List.mem_cons_self .., 5, by dsimp [cX, chainX]; omega, ?_⟩
      apply WCoord.ext <;> simp [cX, chainX, chainXAt]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact chainX_cond a 1 ha
    · exact chainY_cond a 1 le_rfl
    · intro t ht hlt
      have h0 : (cS.atIdx 0 (Nat.zero_le _)).inW1 = true := rfl
      have h1 : (cS.atIdx t ht).inW1 = true := by
        dsimp only [cS, chainS_d1, WCoord.inW1]; split_ifs <;> rfl
      simp [WChain.baseH, WChain.heightAt, h0, h1] at hlt
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · intro i _ hiq; exact chainX_bcd a 1 i hiq
    · intro i _ hiq; exact chainY_bcd a 1 le_rfl i hiq
    · intro i _ hiq
      have h0 : (cS.atIdx 0 (Nat.zero_le _)).rank = 2 := by simp [cS, chainS_d1, WCoord.rank, Core.card]
      have hq : (cS.atIdx cS.q le_rfl).rank = 3 := by simp [cS, chainS_d1, WCoord.rank, Core.card]
      have hw1 : (cS.atIdx (cS.q - i) (by omega)).inW1 = true := by
        dsimp only [cS, chainS_d1, WCoord.inW1]; split_ifs <;> rfl
      rw [h0, hq]; unfold WChain.heightAt; rw [hw1]; left; simp only [↓reduceIte]

/-! ## Section 4: Base Case `F(1, 2, 2, 1)`, Reversal for `a = 1, d ≥ 2`, & Headline Theorem -/

private def mkP11 (a' m : ℕ) (c : Core)
    (hm : m ≤ 1 := by decide)
    (hQ : c.hasQ = true → m = 1 := by decide)
    (ha' : a' ≤ 1 + (if c.hasM1 then 1 else 0) := by decide) : PeelCoord 1 1 :=
  ⟨a', ⟨m, c, hm, hQ⟩, ha'⟩

private def chains1221Raw : List (List (PeelCoord 1 1)) :=
  [ [ mkP11 0 0 .cEmpty, mkP11 1 0 .cEmpty, mkP11 1 0 .cV, mkP11 1 0 .cVM1,
      mkP11 2 0 .cVM1, mkP11 2 0 .cVM1M2, mkP11 2 1 .cVM1M2, mkP11 2 1 .cVM1M2Q ],
    [ mkP11 0 0 .cV, mkP11 0 0 .cVM1, mkP11 0 0 .cVM1M2,
      mkP11 1 0 .cVM1M2, mkP11 1 1 .cVM1M2, mkP11 1 1 .cVM1M2Q ],
    [ mkP11 0 1 .cEmpty, mkP11 1 1 .cEmpty, mkP11 1 1 .cV, mkP11 1 1 .cVM1, mkP11 2 1 .cVM1 ],
    [ mkP11 0 0 .cVM2, mkP11 1 0 .cVM2, mkP11 1 1 .cVM2, mkP11 1 1 .cVM2Q ],
    [ mkP11 0 1 .cV, mkP11 0 1 .cVM1, mkP11 0 1 .cVM1M2, mkP11 0 1 .cVM1M2Q ],
    [ mkP11 0 1 .cVM2, mkP11 0 1 .cVM2Q ] ]

private def peelStepBool (p₁ p₂ : PeelCoord 1 1) : Bool :=
  (decide (p₁.w = p₂.w) && decide (p₂.a' = p₁.a' + 1)) ||
  (decide (p₁.a' = p₂.a') &&
    ((decide (p₁.w.core = p₂.w.core) && decide (p₂.w.m = p₁.w.m + 1)) ||
     (decide (p₁.w.m = p₂.w.m) &&
      (!p₁.w.core.hasV || p₂.w.core.hasV) &&
      (!p₁.w.core.hasM1 || p₂.w.core.hasM1) &&
      (!p₁.w.core.hasM2 || p₂.w.core.hasM2) &&
      (!p₁.w.core.hasQ || p₂.w.core.hasQ) &&
      decide (p₂.w.core.card = p₁.w.core.card + 1))))

private theorem covers_of_peelStepBool {p₁ p₂ : PeelCoord 1 1} (h : peelStepBool p₁ p₂ = true) :
    Covers (fencePoset [1, 2, 2, 1]) p₁.toIdeal p₂.toIdeal := by
  unfold peelStepBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨hw, ha⟩ | ⟨ha, ⟨hcore, hm⟩ | ⟨⟨⟨⟨⟨hm, hV⟩, hM1⟩, hM2⟩, hQ⟩, hcard⟩⟩
  · exact PeelCoord.covers_of_inc_aPrime hw ha
  · exact PeelCoord.covers_of_coversW ha (Or.inl ⟨hcore, hm⟩)
  · refine PeelCoord.covers_of_coversW ha (Or.inr ⟨hm, ?_, ?_, ?_, ?_, hcard⟩)
    · intro h'; rcases hV with hbad | ok; rw [h'] at hbad; exact Bool.noConfusion hbad; exact ok
    · intro h'; rcases hM1 with hbad | ok; rw [h'] at hbad; exact Bool.noConfusion hbad; exact ok
    · intro h'; rcases hM2 with hbad | ok; rw [h'] at hbad; exact Bool.noConfusion hbad; exact ok
    · intro h'; rcases hQ with hbad | ok; rw [h'] at hbad; exact Bool.noConfusion hbad; exact ok

private def adjBool {α : Type*} (R : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => R a b && adjBool R (b :: rest)

private theorem isAdjacentRel_of_adjBool {l : List (PeelCoord 1 1)}
    (h : adjBool peelStepBool l = true) :
    IsAdjacentRel (Covers (fencePoset [1, 2, 2, 1])) (l.map PeelCoord.toIdeal) := by
  match l with
  | [] => trivial
  | [_] => trivial
  | a :: b :: rest =>
    simp only [adjBool, Bool.and_eq_true] at h
    exact ⟨covers_of_peelStepBool h.1, isAdjacentRel_of_adjBool h.2⟩

private theorem chains1221Raw_valid :
    chains1221Raw.all (fun c => decide (c ≠ []) && adjBool peelStepBool c) = true := by
  decide +kernel

private theorem chains1221Raw_nodup :
    chains1221Raw.flatten.Nodup := by
  decide +kernel

private theorem chains1221Raw_bcd_sums :
    chains1221Raw.all (fun c =>
      match c.head?, c.getLast? with
      | some a, some b => decide (a.rank + b.rank = 7 ∨ a.rank + b.rank + 1 = 7)
      | _, _ => false) = true := by
  decide +kernel

private theorem chains1221Raw_covers_coord (p : PeelCoord 1 1) :
    p ∈ chains1221Raw.flatten := by
  rcases p with ⟨a', ⟨m, c, hm, hQ⟩, ha'⟩
  have ha_cases : a' = 0 ∨ a' = 1 ∨ a' = 2 := by
    cases hc : c <;> simp [WCoord.inW1, Core.hasM1, hc] at ha' <;> omega
  have hm_cases : m = 0 ∨ m = 1 := by omega
  have hflat : ∀ (a0 m0 : ℕ) (c0 : Core) (hm0 : m0 ≤ 1) (hQ0 : c0.hasQ = true → m0 = 1)
      (ha0 : a0 ≤ 1 + (if c0.hasM1 then 1 else 0)),
      (chains1221Raw.flatten.any (fun q => decide (q.a' = a0 ∧ q.w.m = m0 ∧ q.w.core = c0)) = true) →
      (⟨a0, ⟨m0, c0, hm0, hQ0⟩, ha0⟩ : PeelCoord 1 1) ∈ chains1221Raw.flatten := by
    intro a0 m0 c0 hm0 hQ0 ha0 hany
    rcases List.any_eq_true.mp hany with ⟨q, hqmem, hqeq⟩
    rcases decide_eq_true_eq.mp hqeq with ⟨h1, h2, h3⟩
    have hpeq : q = ⟨a0, ⟨m0, c0, hm0, hQ0⟩, ha0⟩ := by
      apply PeelCoord.ext
      · exact h1
      · apply WCoord.ext <;> assumption
    rwa [← hpeq]
  cases c <;> rcases hm_cases with rfl | rfl <;> rcases ha_cases with rfl | rfl | rfl <;>
    first
    | (exact hflat _ _ _ hm hQ ha' (by decide +kernel))
    | (simp [WCoord.inW1, Core.hasM1, Core.hasQ] at hQ ha')

/-- Explicit 6-chain nested BCD for the base case `F(1, 2, 2, 1)` (`n = 7`, `29` ideals). -/
theorem exists_bcd_F_1221 :
    ∃ cd : ChainDecomp (fencePoset [1, 2, 2, 1]), IsBCD cd ∧ IsNCD cd := by
  have hall := List.all_eq_true.mp chains1221Raw_valid
  let mkChain : (x : { c // c ∈ chains1221Raw }) → SaturatedChain (fencePoset [1, 2, 2, 1]) :=
    fun ⟨c, hc⟩ =>
      have hv := Bool.and_eq_true_iff.mp (hall c hc)
      { elems := c.map PeelCoord.toIdeal
        nonempty := fun h => (decide_eq_true_eq.mp hv.1) (List.map_eq_nil_iff.mp h)
        isChain := isAdjacentRel_of_adjBool hv.2 }
  let cs := chains1221Raw.attach.map mkChain
  have hpw_raw : chains1221Raw.Pairwise (fun c₁ c₂ => ∀ p, p ∈ c₁ → p ∉ c₂) := by
    have hnd := chains1221Raw_nodup
    clear hall mkChain cs
    generalize chains1221Raw = ls at hnd
    induction ls with
    | nil => exact List.Pairwise.nil
    | cons c rest ih =>
      simp only [List.flatten_cons] at hnd
      rw [List.nodup_append] at hnd
      rw [List.pairwise_cons]
      refine ⟨?_, ih hnd.2.1⟩
      intro c₂ hc₂ p hp1 hp2
      exact hnd.2.2 p hp1 p (List.mem_flatten.mpr ⟨c₂, hc₂, hp2⟩) rfl
  have hpw : cs.Pairwise (fun c₁ c₂ => ∀ I, I ∈ c₁.elems → I ∉ c₂.elems) := by
    unfold cs
    rw [List.pairwise_map]
    have hpw_att : chains1221Raw.attach.Pairwise (fun x y => ∀ p, p ∈ x.1 → p ∉ y.1) := by
      have h1 : (chains1221Raw.attach.map Subtype.val).Pairwise
          (fun c₁ c₂ => ∀ p, p ∈ c₁ → p ∉ c₂) := by
        simpa using hpw_raw
      exact List.pairwise_map.mp h1
    refine hpw_att.imp fun {x y} hxy I hIx hIy => ?_
    simp only [mkChain, List.mem_map] at hIx hIy
    rcases hIx with ⟨p₁, hp₁, rfl⟩
    rcases hIy with ⟨p₂, hp₂, heq⟩
    have hpeq : p₁ = p₂ :=
      (PeelCoord.peelEquiv 1 1).injective (show (PeelCoord.peelEquiv 1 1) p₁ = (PeelCoord.peelEquiv 1 1) p₂ from heq.symm)
    subst hpeq
    exact hxy p₁ hp₁ hp₂
  let cd : ChainDecomp (fencePoset [1, 2, 2, 1]) :=
    { chains := cs
      pairwise_disjoint := hpw
      covers_all := fun I => by
        let p := PeelCoord.fromIdeal I
        obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp (chains1221Raw_covers_coord p)
        refine ⟨mkChain ⟨c, hc⟩, List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        simp only [mkChain, List.mem_map]
        exact ⟨p, hpc, (PeelCoord.peelEquiv 1 1).right_inv I⟩ }
  have hbcd : IsBCD cd := by
    intro ch hch
    rcases List.mem_map.mp hch with ⟨⟨c, hc⟩, _, rfl⟩
    have hsum_ok := List.all_eq_true.mp chains1221Raw_bcd_sums c hc
    have hne : c ≠ [] := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (hall c hc)).1
    have hhd : c.head? = some (c.head hne) := List.head?_eq_some_head hne
    have htl : c.getLast? = some (c.getLast hne) := List.getLast?_eq_some_getLast hne
    rw [hhd, htl] at hsum_ok
    have hsum7 : (c.head hne).rank + (c.getLast hne).rank = 7 ∨
        (c.head hne).rank + (c.getLast hne).rank + 1 = 7 := decide_eq_true_eq.mp hsum_ok
    have hcard : Fintype.card (Fin (([1, 2, 2, 1] : List ℕ).sum + 1)) = 7 := by decide
    have hbot : (mkChain ⟨c, hc⟩).botRank = (c.head hne).rank := by
      unfold SaturatedChain.botRank SaturatedChain.bot mkChain
      rw [List.head_map, PeelCoord.toIdeal_rank]
    have htop : (mkChain ⟨c, hc⟩).topRank = (c.getLast hne).rank := by
      unfold SaturatedChain.topRank SaturatedChain.top mkChain
      rw [List.getLast_map, PeelCoord.toIdeal_rank]
    rw [hcard, hbot, htop]
    exact hsum7
  exact ⟨cd, hbcd, hbcd.isNCD⟩

/-- **Headline All-`(a, d)` Repaired Peel Nested-BCD Theorem (all `(a, d)` family):**
every four-part fence `F(a, 2, 2, d)` (`a ≥ 1, d ≥ 1`) admits a bottom-interlacing, nested
chain decomposition (BCD and NCD), settling Conjecture 1.5 unconditionally for the entire
infinite two-parameter family. -/
theorem exists_bcd_and_ncd_F_a22d (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    ∃ cd : ChainDecomp (fencePoset [a, 2, 2, d]), IsBCD cd ∧ IsNCD cd := by
  by_cases ha2 : 2 ≤ a
  · by_cases hd2 : 2 ≤ d
    · exact exists_bcd_F_a22d_ge2 a d ha2 hd2
    · have hd1 : d = 1 := by omega
      subst hd1
      exact exists_bcd_F_a221 a ha2
  · have ha1 : a = 1 := by omega
    subst ha1
    by_cases hd2 : 2 ≤ d
    · obtain ⟨cd, hbcd, hncd⟩ := exists_bcd_F_a221 d hd2
      have hrev : ([1, 2, 2, d] : List ℕ) = ([d, 2, 2, 1] : List ℕ).reverse := by simp
      rw [hrev]
      let iso := fencePosetReverseIso [d, 2, 2, 1] (by simp)
      exact ⟨iso.mapChainDecomp cd, iso.mapChainDecomp_isBCD hbcd, iso.mapChainDecomp_isNCD hncd⟩
    · have hd1 : d = 1 := by omega
      subst hd1
      exact exists_bcd_F_1221

/-- **Symmetric Four-Part Family Corollary (all `(a, d)` family):**
every fence `F(k, 2, 2, k)` (`k ≥ 1`) admits a nested BCD. -/
theorem exists_bcd_and_ncd_F_k22k (k : ℕ) (hk : 1 ≤ k) :
    ∃ cd : ChainDecomp (fencePoset [k, 2, 2, k]), IsBCD cd ∧ IsNCD cd :=
  exists_bcd_and_ncd_F_a22d k k hk hk

end FenceLexCounterexample
