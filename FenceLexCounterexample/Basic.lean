/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Relation
public import Mathlib.Order.Cover
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Tactic
import FenceLexCounterexample.MaxLeanChunks.WitM2N11_08 -- serialize CI lake build RAM

/-!
# Fence Posets `F(α)`, Distributive Lattices `L(α)`, Chain Decompositions, & Symmetry Lemma

Foundational definitions and unconditional structural theorems for `FenceLexCounterexample`:

1. Bundled finite decidable posets `FinPoset V` (grounded directly in Mathlib's `PartialOrder V`)
   and poset isomorphisms `PosetIso P Q`.
2. Compositions `α : List ℕ` (`IsComposition α`) and rising-first fence posets `fencePoset α`
   on `Fin (α.sum + 1)` (`x₀ < x₁ < ... < x_{α₀} > ...`), proved equivalent to the reflexive-
   transitive closure of adjacent Hasse cover edges (`fenceLe_iff_reflTransGen`), together with
   the even-length reversal isomorphism `fencePosetReverseIso`.
3. Birkhoff distributive lattice of order ideals `OrderIdeal P`, rank (`I.rank = I.carrier.card`),
   covering relation `Covers P I J` (proved equivalent to single-element insertion and `CovBy`),
   and symmetric rank sequences (`HasSymmetricRanks P`).
4. Saturated chains (`SaturatedChain P`), chain decompositions (`ChainDecomp P`), exact predicates
   `IsSCD`, `IsBCD`, `IsTCD`, `IsNCD` (with zero `ℕ`-subtraction underflow), unconditional nesting
   implications (`IsBCD.isNCD`, `IsTCD.isNCD`, `IsSCD.isNCD`), and the general **Symmetry Lemma**
   (`isBCD_iff_isSCD_of_symmetric_ranks`, `isTCD_iff_isSCD_of_symmetric_ranks`).
5. Linear extensions `IsLinearExtension P L` and their adjacent-edge characterization on fences.
-/

@[expose] public section

namespace FenceLexCounterexample

open Finset

/-! ## Section 1: Bundled Finite Decidable Posets and Poset Isomorphisms -/

/-- A bundled partial order on `V` with decidable `≤` and `<`, avoiding typeclass diamonds
when comparing multiple posets on the same carrier `Fin n`. -/
structure FinPoset (V : Type*) where
  order : PartialOrder V
  decLe : @DecidableRel V V order.le
  decLt : @DecidableRel V V order.lt

namespace FinPoset

variable {V : Type*}

/-- Weak inequality `x ≤_P y` in a bundled poset `P`. -/
def le (P : FinPoset V) (x y : V) : Prop :=
  @LE.le V P.order.toLE x y

/-- Strict inequality `x <_P y` in a bundled poset `P`. -/
def lt (P : FinPoset V) (x y : V) : Prop :=
  @LT.lt V P.order.toLT x y

instance instDecidableLe (P : FinPoset V) (x y : V) : Decidable (P.le x y) :=
  P.decLe x y

instance instDecidableLt (P : FinPoset V) (x y : V) : Decidable (P.lt x y) :=
  P.decLt x y

theorem le_refl (P : FinPoset V) (x : V) : P.le x x :=
  P.order.le_refl x

theorem le_trans (P : FinPoset V) {x y z : V} (hxy : P.le x y) (hyz : P.le y z) : P.le x z :=
  P.order.le_trans x y z hxy hyz

theorem le_antisymm (P : FinPoset V) {x y : V} (hxy : P.le x y) (hyx : P.le y x) : x = y :=
  P.order.le_antisymm x y hxy hyx

theorem lt_iff_le_not_ge (P : FinPoset V) (x y : V) : P.lt x y ↔ P.le x y ∧ ¬ P.le y x :=
  P.order.lt_iff_le_not_ge x y

theorem le_of_lt (P : FinPoset V) {x y : V} (h : P.lt x y) : P.le x y :=
  ((P.lt_iff_le_not_ge x y).mp h).1

theorem lt_of_le_of_ne (P : FinPoset V) {x y : V} (hxy : P.le x y) (hne : x ≠ y) : P.lt x y := by
  rw [P.lt_iff_le_not_ge]
  exact ⟨hxy, fun hyx => hne (P.le_antisymm hxy hyx)⟩

theorem lt_irrefl (P : FinPoset V) (x : V) : ¬ P.lt x x := by
  rw [P.lt_iff_le_not_ge]
  intro h
  exact h.2 h.1

theorem ne_of_lt (P : FinPoset V) {x y : V} (h : P.lt x y) : x ≠ y := by
  intro heq
  subst heq
  exact P.lt_irrefl x h

theorem lt_trans (P : FinPoset V) {x y z : V} (hxy : P.lt x y) (hyz : P.lt y z) : P.lt x z := by
  have h1 := (P.lt_iff_le_not_ge x y).mp hxy
  have h2 := (P.lt_iff_le_not_ge y z).mp hyz
  rw [P.lt_iff_le_not_ge]
  exact ⟨P.le_trans h1.1 h2.1, fun hzx => h1.2 (P.le_trans h2.1 hzx)⟩

end FinPoset

/-- Order isomorphism between two bundled posets `P` and `Q`. -/
structure PosetIso {V W : Type*} (P : FinPoset V) (Q : FinPoset W) where
  toEquiv : V ≃ W
  map_rel_iff' : ∀ x y : V, Q.le (toEquiv x) (toEquiv y) ↔ P.le x y

namespace PosetIso

variable {V W U : Type*} {P : FinPoset V} {Q : FinPoset W} {R : FinPoset U}

theorem map_rel_iff (e : PosetIso P Q) (x y : V) :
    Q.le (e.toEquiv x) (e.toEquiv y) ↔ P.le x y :=
  e.map_rel_iff' x y

theorem map_lt_iff (e : PosetIso P Q) (x y : V) :
    Q.lt (e.toEquiv x) (e.toEquiv y) ↔ P.lt x y := by
  rw [Q.lt_iff_le_not_ge, P.lt_iff_le_not_ge, e.map_rel_iff, e.map_rel_iff]

def refl (P : FinPoset V) : PosetIso P P where
  toEquiv := Equiv.refl V
  map_rel_iff' _ _ := Iff.rfl

def symm (e : PosetIso P Q) : PosetIso Q P where
  toEquiv := e.toEquiv.symm
  map_rel_iff' x y := by
    have h := e.map_rel_iff (e.toEquiv.symm x) (e.toEquiv.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

def trans (e₁ : PosetIso P Q) (e₂ : PosetIso Q R) : PosetIso P R where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_rel_iff' x y := by
    simp only [Equiv.trans_apply]
    exact (e₂.map_rel_iff _ _).trans (e₁.map_rel_iff _ _)

end PosetIso

/-! ## Section 2: Compositions and Rising-First Fence Posets `F(α)` -/

/-- A composition is a list of positive natural numbers. -/
def IsComposition (α : List ℕ) : Prop :=
  ∀ a ∈ α, 1 ≤ a

/-- Edge orientation sequence for a fence starting with direction `up` (`true` = rising `i < i+1`,
`false` = falling `i > i+1`), alternating direction at each part of `α`. -/
def fenceEdgeDirsAux : List ℕ → Bool → List Bool
  | [], _ => []
  | a :: rest, up => List.replicate a up ++ fenceEdgeDirsAux rest (!up)

/-- Rising-first edge orientation list of `F(α)`, of length `α.sum`. -/
def fenceEdgeDirs (α : List ℕ) : List Bool :=
  fenceEdgeDirsAux α true

theorem fenceEdgeDirsAux_length (α : List ℕ) (up : Bool) :
    (fenceEdgeDirsAux α up).length = α.sum := by
  induction α generalizing up with
  | nil => simp [fenceEdgeDirsAux]
  | cons a rest ih => simp [fenceEdgeDirsAux, ih]

theorem fenceEdgeDirs_length (α : List ℕ) :
    (fenceEdgeDirs α).length = α.sum :=
  fenceEdgeDirsAux_length α true

/-- Orientation of edge `(k, k + 1)` in `F(α)`: `true` if rising (`k < k + 1`),
`false` if falling (`k + 1 < k`). -/
def fenceEdgeUp (α : List ℕ) (k : ℕ) : Bool :=
  ((fenceEdgeDirs α)[k]?).getD false

/-- Boolean decision procedure for the partial order on `F(α)`. -/
def fenceLeBool (α : List ℕ) (u v : Fin (α.sum + 1)) : Bool :=
  (decide (u.val ≤ v.val) &&
      (List.range (v.val - u.val)).all (fun d => fenceEdgeUp α (u.val + d))) ||
  (decide (v.val ≤ u.val) &&
      (List.range (u.val - v.val)).all (fun d => !fenceEdgeUp α (v.val + d)))

/-- Explicit path characterization of the partial order on the rising-first fence `F(α)`:
`u ≤ v` iff all path edges between `u` and `v` point from `u` toward `v`. -/
def fenceLe (α : List ℕ) (u v : Fin (α.sum + 1)) : Prop :=
  (u.val ≤ v.val ∧ ∀ k : ℕ, u.val ≤ k → k < v.val → fenceEdgeUp α k = true) ∨
  (v.val ≤ u.val ∧ ∀ k : ℕ, v.val ≤ k → k < u.val → fenceEdgeUp α k = false)

theorem fenceLe_iff_fenceLeBool (α : List ℕ) (u v : Fin (α.sum + 1)) :
    fenceLe α u v ↔ fenceLeBool α u v = true := by
  unfold fenceLe fenceLeBool
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true']
  constructor
  · rintro (⟨huv, hup⟩ | ⟨hvu, hdn⟩)
    · left
      refine ⟨huv, fun d hd => hup (u.val + d) (by omega) (by omega)⟩
    · right
      refine ⟨hvu, fun d hd => hdn (v.val + d) (by omega) (by omega)⟩
  · rintro (⟨huv, hup⟩ | ⟨hvu, hdn⟩)
    · left
      refine ⟨huv, fun k h1 h2 => ?_⟩
      have h := hup (k - u.val) (by omega)
      have hk : u.val + (k - u.val) = k := by omega
      rwa [hk] at h
    · right
      refine ⟨hvu, fun k h1 h2 => ?_⟩
      have h := hdn (k - v.val) (by omega)
      have hk : v.val + (k - v.val) = k := by omega
      rwa [hk] at h

instance instDecidableFenceLe (α : List ℕ) (u v : Fin (α.sum + 1)) :
    Decidable (fenceLe α u v) :=
  decidable_of_iff (fenceLeBool α u v = true) (fenceLe_iff_fenceLeBool α u v).symm

theorem fenceLe_refl (α : List ℕ) (u : Fin (α.sum + 1)) : fenceLe α u u := by
  left
  exact ⟨le_rfl, fun k h1 h2 => by omega⟩

theorem fenceLe_antisymm (α : List ℕ) {u v : Fin (α.sum + 1)}
    (huv : fenceLe α u v) (hvu : fenceLe α v u) : u = v := by
  rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
  · rcases huv with ⟨_, hup⟩ | ⟨hbad, _⟩
    · rcases hvu with ⟨hbad, _⟩ | ⟨_, hdn⟩
      · omega
      · have h1 := hup u.val le_rfl hlt
        have h2 := hdn u.val le_rfl hlt
        rw [h1] at h2
        exact Bool.noConfusion h2
    · omega
  · exact Fin.ext heq
  · rcases hvu with ⟨_, hup⟩ | ⟨hbad, _⟩
    · rcases huv with ⟨hbad, _⟩ | ⟨_, hdn⟩
      · omega
      · have h1 := hup v.val le_rfl hgt
        have h2 := hdn v.val le_rfl hgt
        rw [h1] at h2
        exact Bool.noConfusion h2
    · omega

theorem fenceLe_trans (α : List ℕ) {u v w : Fin (α.sum + 1)}
    (huv : fenceLe α u v) (hvw : fenceLe α v w) : fenceLe α u w := by
  rcases huv with ⟨h1, hup1⟩ | ⟨h1, hdn1⟩
  · rcases hvw with ⟨h2, hup2⟩ | ⟨h2, hdn2⟩
    · left
      refine ⟨le_trans h1 h2, fun k hk1 hk2 => ?_⟩
      by_cases hkv : k < v.val
      · exact hup1 k hk1 hkv
      · exact hup2 k (by omega) hk2
    · by_cases heq1 : u.val = v.val
      · have : u = v := Fin.ext heq1
        subst this
        right
        exact ⟨h2, hdn2⟩
      · by_cases heq2 : w.val = v.val
        · have : w = v := Fin.ext heq2
          subst this
          left
          exact ⟨h1, hup1⟩
        · have hupv := hup1 (v.val - 1) (by omega) (by omega)
          have hdnv := hdn2 (v.val - 1) (by omega) (by omega)
          rw [hupv] at hdnv
          exact Bool.noConfusion hdnv
  · rcases hvw with ⟨h2, hup2⟩ | ⟨h2, hdn2⟩
    · by_cases heq1 : v.val = u.val
      · have : v = u := Fin.ext heq1
        subst this
        left
        exact ⟨h2, hup2⟩
      · by_cases heq2 : v.val = w.val
        · have : v = w := Fin.ext heq2
          subst this
          right
          exact ⟨h1, hdn1⟩
        · have hdnv := hdn1 v.val le_rfl (by omega)
          have hupv := hup2 v.val le_rfl (by omega)
          rw [hupv] at hdnv
          exact Bool.noConfusion hdnv
    · right
      refine ⟨le_trans h2 h1, fun k hk1 hk2 => ?_⟩
      by_cases hkv : k < v.val
      · exact hdn2 k hk1 hkv
      · exact hdn1 k (by omega) hk2

/-- The `PartialOrder` structure on `Fin (α.sum + 1)` for the rising-first fence `F(α)`. -/
@[instance_reducible]
def fencePartialOrder (α : List ℕ) : PartialOrder (Fin (α.sum + 1)) where
  le := fenceLe α
  lt u v := fenceLe α u v ∧ ¬ fenceLe α v u
  le_refl := fenceLe_refl α
  le_trans _ _ _ := fenceLe_trans α
  le_antisymm _ _ := fenceLe_antisymm α
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- The rising-first fence poset `F(α)` on `Fin (α.sum + 1)` as a bundled `FinPoset`. -/
def fencePoset (α : List ℕ) : FinPoset (Fin (α.sum + 1)) where
  order := fencePartialOrder α
  decLe := instDecidableFenceLe α
  decLt u v :=
    letI := instDecidableFenceLe α u v
    letI := instDecidableFenceLe α v u
    inferInstanceAs (Decidable (fenceLe α u v ∧ ¬ fenceLe α v u))

/-- Adjacent Hasse covering edge `u ⋖ v` in the fence `F(α)`. -/
def fenceCoverEdge (α : List ℕ) (u v : Fin (α.sum + 1)) : Prop :=
  (v.val = u.val + 1 ∧ fenceEdgeUp α u.val = true) ∨
  (u.val = v.val + 1 ∧ fenceEdgeUp α v.val = false)

theorem fenceLe_of_coverEdge {α : List ℕ} {u v : Fin (α.sum + 1)}
    (h : fenceCoverEdge α u v) : (fencePoset α).le u v := by
  rcases h with ⟨hv, hup⟩ | ⟨hu, hdn⟩
  · left
    refine ⟨by omega, fun k h1 h2 => ?_⟩
    have hk : k = u.val := by omega
    subst hk
    exact hup
  · right
    refine ⟨by omega, fun k h1 h2 => ?_⟩
    have hk : k = v.val := by omega
    subst hk
    exact hdn

/-- The partial order on `F(α)` is exactly the reflexive-transitive closure of its
adjacent rising/falling Hasse cover edges. -/
theorem fenceLe_iff_reflTransGen (α : List ℕ) (u v : Fin (α.sum + 1)) :
    (fencePoset α).le u v ↔ Relation.ReflTransGen (fenceCoverEdge α) u v := by
  constructor
  · intro huv
    rcases huv with ⟨hle, hup⟩ | ⟨hle, hdn⟩
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, v.val = u.val + d := ⟨v.val - u.val, by omega⟩
      induction d generalizing v with
      | zero =>
        have : u = v := Fin.ext (by omega)
        subst this
        exact Relation.ReflTransGen.refl
      | succ d ih =>
        have hvlt : v.val < α.sum + 1 := v.isLt
        let mid : Fin (α.sum + 1) := ⟨u.val + d, by omega⟩
        have hmid : Relation.ReflTransGen (fenceCoverEdge α) u mid :=
          ih mid (by simp [mid]) (fun k hk1 hk2 => hup k hk1 (by simp [mid] at hk2; omega)) (by simp [mid])
        have hstep : fenceCoverEdge α mid v := by
          left
          exact ⟨by simp [mid]; omega, hup (u.val + d) (by omega) (by omega)⟩
        exact Relation.ReflTransGen.tail hmid hstep
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, u.val = v.val + d := ⟨u.val - v.val, by omega⟩
      induction d generalizing u with
      | zero =>
        have : u = v := Fin.ext (by omega)
        subst this
        exact Relation.ReflTransGen.refl
      | succ d ih =>
        have hult : u.val < α.sum + 1 := u.isLt
        let mid : Fin (α.sum + 1) := ⟨v.val + d, by omega⟩
        have hstep : fenceCoverEdge α u mid := by
          right
          exact ⟨by simp [mid]; omega, hdn (v.val + d) (by omega) (by omega)⟩
        have hmid : Relation.ReflTransGen (fenceCoverEdge α) mid v :=
          ih mid (by simp [mid]) (fun k hk1 hk2 => hdn k hk1 (by simp [mid] at hk2; omega)) (by simp [mid])
        exact Relation.ReflTransGen.head hstep hmid
  · intro hrt
    induction hrt with
    | refl => exact (fencePoset α).le_refl u
    | tail _ hstep ih => exact (fencePoset α).le_trans ih (fenceLe_of_coverEdge hstep)

theorem fenceEdgeDirsAux_append (α β : List ℕ) (up : Bool) :
    fenceEdgeDirsAux (α ++ β) up =
      fenceEdgeDirsAux α up ++ fenceEdgeDirsAux β (if α.length % 2 = 0 then up else !up) := by
  induction α generalizing up with
  | nil => simp [fenceEdgeDirsAux]
  | cons a rest ih =>
    simp only [List.cons_append, fenceEdgeDirsAux, ih, List.append_assoc, List.length_cons]
    congr 2
    by_cases h : rest.length % 2 = 0
    · have h1 : (rest.length + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (rest.length + 1) % 2 = 0 := by omega
      simp [h, h1]

theorem fenceEdgeDirsAux_reverse_map_not (α : List ℕ) (up : Bool) :
    (fenceEdgeDirsAux α up).reverse.map (! ·) =
      fenceEdgeDirsAux α.reverse (if α.length % 2 = 0 then up else !up) := by
  induction α generalizing up with
  | nil => simp [fenceEdgeDirsAux]
  | cons a rest ih =>
    simp only [fenceEdgeDirsAux, List.reverse_append, List.map_append, List.reverse_replicate,
      List.map_replicate, List.reverse_cons, fenceEdgeDirsAux_append, List.length_reverse,
      List.length_cons, ih]
    congr 1
    · by_cases h : rest.length % 2 = 0
      · have h1 : (rest.length + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (rest.length + 1) % 2 = 0 := by omega
        simp [h, h1]
    · simp only [List.append_nil]
      by_cases h : rest.length % 2 = 0
      · have h1 : (rest.length + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (rest.length + 1) % 2 = 0 := by omega
        simp [h, h1]

theorem fenceEdgeUp_reverse_of_even (α : List ℕ) (heven : α.length % 2 = 0)
    (k : ℕ) (hk : k < α.sum) :
    fenceEdgeUp α.reverse (α.sum - 1 - k) = !fenceEdgeUp α k := by
  unfold fenceEdgeUp fenceEdgeDirs
  have hrev := fenceEdgeDirsAux_reverse_map_not α true
  simp only [heven, ↓reduceIte] at hrev
  have hlen : (fenceEdgeDirsAux α true).length = α.sum := fenceEdgeDirsAux_length α true
  have hidx1 : k < (fenceEdgeDirsAux α true).length := by omega
  have hidx2 : α.sum - 1 - k < (fenceEdgeDirsAux α.reverse true).length := by
    rw [fenceEdgeDirsAux_length, List.sum_reverse]
    omega
  rw [List.getElem?_eq_getElem hidx2, List.getElem?_eq_getElem hidx1]
  simp only [Option.getD_some]
  have hget : (fenceEdgeDirsAux α.reverse true)[α.sum - 1 - k]'hidx2 =
      ((fenceEdgeDirsAux α true).reverse.map (! ·))[α.sum - 1 - k]'(by rw [hrev]; exact hidx2) := by
    simp [hrev]
  rw [hget, List.getElem_map, List.getElem_reverse]
  congr 2
  omega

/-- Reversing the composition of any even-length fence gives an order isomorphism
`F(α) ≃o F(α.reverse)` via `i ↦ α.sum - i`. -/
def fencePosetReverseIso (α : List ℕ) (heven : α.length % 2 = 0) :
    PosetIso (fencePoset α) (fencePoset α.reverse) where
  toEquiv :=
    { toFun := fun i => ⟨α.sum - i.val, by rw [List.sum_reverse]; omega⟩
      invFun := fun j => ⟨α.sum - j.val, by omega⟩
      left_inv := fun i => by ext; dsimp; omega
      right_inv := fun j => by
        ext; dsimp
        have hj : j.val < α.sum + 1 := by simpa [List.sum_reverse] using j.isLt
        omega }
  map_rel_iff' u v := by
    change fenceLe α.reverse ⟨α.sum - u.val, _⟩ ⟨α.sum - v.val, _⟩ ↔ fenceLe α u v
    unfold fenceLe
    dsimp only
    constructor
    · rintro (⟨hle, hup⟩ | ⟨hle, hdn⟩)
      · right
        refine ⟨by omega, fun k hk1 hk2 => ?_⟩
        have h := hup (α.sum - 1 - k) (by omega) (by omega)
        rw [fenceEdgeUp_reverse_of_even α heven k (by omega)] at h
        cases hc : fenceEdgeUp α k <;> simp [hc] at h ⊢
      · left
        refine ⟨by omega, fun k hk1 hk2 => ?_⟩
        have h := hdn (α.sum - 1 - k) (by omega) (by omega)
        rw [fenceEdgeUp_reverse_of_even α heven k (by omega)] at h
        cases hc : fenceEdgeUp α k <;> simp [hc] at h ⊢
    · rintro (⟨hle, hup⟩ | ⟨hle, hdn⟩)
      · right
        refine ⟨by omega, fun k hk1 hk2 => ?_⟩
        have hk : α.sum - 1 - k < α.sum := by omega
        have heq : α.sum - 1 - (α.sum - 1 - k) = k := by omega
        have hr := fenceEdgeUp_reverse_of_even α heven (α.sum - 1 - k) hk
        rw [heq] at hr
        rw [hr, hup (α.sum - 1 - k) (by omega) (by omega)]
        rfl
      · left
        refine ⟨by omega, fun k hk1 hk2 => ?_⟩
        have hk : α.sum - 1 - k < α.sum := by omega
        have heq : α.sum - 1 - (α.sum - 1 - k) = k := by omega
        have hr := fenceEdgeUp_reverse_of_even α heven (α.sum - 1 - k) hk
        rw [heq] at hr
        rw [hr, hdn (α.sum - 1 - k) (by omega) (by omega)]
        rfl

/-! ## Section 3: Order Ideals, Birkhoff Distributive Lattice `L(P)`, Rank, & Covers -/

/-- An order ideal (down-set) of a bundled poset `P`. -/
structure OrderIdeal {V : Type*} (P : FinPoset V) where
  carrier : Finset V
  isLower : ∀ ⦃x y : V⦄, y ∈ carrier → P.le x y → x ∈ carrier

namespace OrderIdeal

variable {V : Type*} {P : FinPoset V}

theorem ext {I J : OrderIdeal P} (h : I.carrier = J.carrier) : I = J :=
  @OrderIdeal.casesOn V P (fun I' => ∀ _ : I'.carrier = J.carrier, I' = J) I
    (fun c1 h1 =>
      @OrderIdeal.casesOn V P (fun J' => ∀ _ : c1 = J'.carrier, OrderIdeal.mk c1 h1 = J') J
        (fun c2 h2 hc =>
          @Eq.ndrec (Finset V) c1
            (fun c => ∀ h2' : ∀ ⦃x y : V⦄, y ∈ c → P.le x y → x ∈ c,
              OrderIdeal.mk c1 h1 = OrderIdeal.mk c h2')
            (fun _ => rfl) c2 hc h2))
    h

attribute [ext] OrderIdeal.ext

instance : Membership V (OrderIdeal P) := ⟨fun I x => x ∈ I.carrier⟩

@[simp]
theorem mem_carrier {I : OrderIdeal P} {x : V} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

theorem ext_mem {I J : OrderIdeal P} (h : ∀ x : V, x ∈ I ↔ x ∈ J) : I = J := by
  ext x
  exact h x

instance [DecidableEq V] (I : OrderIdeal P) (x : V) : Decidable (x ∈ I) :=
  inferInstanceAs (Decidable (x ∈ I.carrier))

instance [DecidableEq V] : DecidableEq (OrderIdeal P) := fun I J =>
  if h : I.carrier = J.carrier then
    isTrue (OrderIdeal.ext h)
  else
    isFalse (fun heq => h (congrArg OrderIdeal.carrier heq))

/-- Rank (grading level) of an order ideal in `L(P)`, equal to its cardinality `|I|`. -/
def rank (I : OrderIdeal P) : ℕ := I.carrier.card

theorem rank_le_card [Fintype V] (I : OrderIdeal P) : I.rank ≤ Fintype.card V :=
  Finset.card_le_univ I.carrier

/-- Bottom element `∅` of `L(P)`. -/
def bot (P : FinPoset V) : OrderIdeal P where
  carrier := ∅
  isLower _ _ hy := absurd hy (Finset.notMem_empty _)

/-- Top element `V` of `L(P)`. -/
def top (P : FinPoset V) [Fintype V] : OrderIdeal P where
  carrier := Finset.univ
  isLower _ _ _ _ := Finset.mem_univ _

@[simp]
theorem rank_bot (P : FinPoset V) : (OrderIdeal.bot P).rank = 0 :=
  Finset.card_empty

@[simp]
theorem rank_top (P : FinPoset V) [Fintype V] : (OrderIdeal.top P).rank = Fintype.card V :=
  Finset.card_univ

/-- Inclusion partial order and distributive lattice operations on `OrderIdeal P`. -/
instance [DecidableEq V] : DistribLattice (OrderIdeal P) where
  le I J := I.carrier ⊆ J.carrier
  lt I J := I.carrier ⊂ J.carrier
  le_refl I := Finset.Subset.refl I.carrier
  le_trans _ _ _ h1 h2 := Finset.Subset.trans h1 h2
  le_antisymm _ _ h1 h2 := OrderIdeal.ext (Finset.Subset.antisymm h1 h2)
  lt_iff_le_not_ge _ _ := Finset.ssubset_iff_subset_ne.trans (by
    constructor
    · rintro ⟨hsub, hne⟩
      exact ⟨hsub, fun hback => hne (Finset.Subset.antisymm hsub hback)⟩
    · rintro ⟨hsub, hnot⟩
      exact ⟨hsub, fun heq => hnot (by rw [heq])⟩)
  sup I J :=
    { carrier := I.carrier ∪ J.carrier
      isLower := fun x y hy hxy => by
        rcases Finset.mem_union.mp hy with hI | hJ
        · exact Finset.mem_union_left _ (I.isLower hI hxy)
        · exact Finset.mem_union_right _ (J.isLower hJ hxy) }
  le_sup_left I J := Finset.subset_union_left
  le_sup_right I J := Finset.subset_union_right
  sup_le _ _ _ h1 h2 := Finset.union_subset h1 h2
  inf I J :=
    { carrier := I.carrier ∩ J.carrier
      isLower := fun x y hy hxy => by
        rcases Finset.mem_inter.mp hy with ⟨hI, hJ⟩
        exact Finset.mem_inter.mpr ⟨I.isLower hI hxy, J.isLower hJ hxy⟩ }
  inf_le_left I J := Finset.inter_subset_left
  inf_le_right I J := Finset.inter_subset_right
  le_inf _ _ _ h1 h2 := Finset.subset_inter h1 h2
  le_sup_inf I J K := by
    change (I.carrier ∪ J.carrier) ∩ (I.carrier ∪ K.carrier) ⊆ I.carrier ∪ (J.carrier ∩ K.carrier)
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    rcases Finset.mem_union.mp h1 with hI | hJ
    · exact Finset.mem_union_left _ hI
    · rcases Finset.mem_union.mp h2 with hI | hK
      · exact Finset.mem_union_left _ hI
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hJ, hK⟩)

instance instFintype [Fintype V] [DecidableEq V] : Fintype (OrderIdeal P) :=
  Fintype.ofEquiv
    { s : Finset V // ∀ x : V, ∀ y : V, y ∈ s → P.le x y → x ∈ s }
    { toFun := fun ⟨s, hs⟩ => ⟨s, fun _ _ hy hxy => hs _ _ hy hxy⟩
      invFun := fun I => ⟨I.carrier, fun _ _ hy hxy => I.isLower hy hxy⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

end OrderIdeal

/-- A subset of `Fin (α.sum + 1)` is an order ideal of `fencePoset α` iff it is downward-closed
along every adjacent cover edge. -/
theorem fence_isLower_iff_coverEdges (α : List ℕ) (s : Finset (Fin (α.sum + 1))) :
    (∀ ⦃x y : Fin (α.sum + 1)⦄, y ∈ s → (fencePoset α).le x y → x ∈ s) ↔
    (∀ u v : Fin (α.sum + 1), fenceCoverEdge α u v → v ∈ s → u ∈ s) := by
  constructor
  · intro h u v hedge hv
    exact h hv (fenceLe_of_coverEdge hedge)
  · intro h x y hy hxy
    have hrt := (fenceLe_iff_reflTransGen α x y).mp hxy
    clear hxy
    induction hrt with
    | refl => exact hy
    | tail _ hstep ih => exact ih (h _ _ hstep hy)

/-- Adjacent-index characterization of order ideals of a rising-first fence `F(α)`. -/
theorem fence_isLower_iff_adj (α : List ℕ) (s : Finset (Fin (α.sum + 1))) :
    (∀ ⦃x y : Fin (α.sum + 1)⦄, y ∈ s → (fencePoset α).le x y → x ∈ s) ↔
    (∀ i : ℕ, (hi : i < α.sum) →
      if fenceEdgeUp α i then
        (⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (α.sum + 1)) ∈ s → (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (α.sum + 1)) ∈ s
      else
        (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (α.sum + 1)) ∈ s → (⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (α.sum + 1)) ∈ s) := by
  rw [fence_isLower_iff_coverEdges]
  constructor
  · intro h i hi
    cases hc : fenceEdgeUp α i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro hmem
      exact h ⟨i + 1, by omega⟩ ⟨i, by omega⟩ (Or.inr ⟨rfl, hc⟩) hmem
    · simp only [↓reduceIte]
      intro hmem
      exact h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Or.inl ⟨rfl, hc⟩) hmem
  · intro h u v hedge hv
    rcases hedge with ⟨hvval, hup⟩ | ⟨huval, hdn⟩
    · have hi : u.val < α.sum := by omega
      have h' := h u.val hi
      rw [hup] at h'
      simp only [↓reduceIte] at h'
      have hv' : (⟨u.val + 1, by omega⟩ : Fin (α.sum + 1)) = v := Fin.ext hvval.symm
      rw [hv'] at h'
      exact h' hv
    · have hi : v.val < α.sum := by omega
      have h' := h v.val hi
      rw [hdn] at h'
      simp only [Bool.false_eq_true, ↓reduceIte] at h'
      have hu' : (⟨v.val + 1, by omega⟩ : Fin (α.sum + 1)) = u := Fin.ext huval.symm
      rw [hu'] at h'
      exact h' hv

/-- Hasse covering relation `I ⋖ J` in `L(P)`: `I ⊆ J` and `|J| = |I| + 1`. -/
def Covers {V : Type*} (P : FinPoset V) (I J : OrderIdeal P) : Prop :=
  I.carrier ⊆ J.carrier ∧ J.rank = I.rank + 1

instance instDecidableCovers {V : Type*} [DecidableEq V] (P : FinPoset V) (I J : OrderIdeal P) :
    Decidable (Covers P I J) :=
  inferInstanceAs (Decidable (I.carrier ⊆ J.carrier ∧ J.rank = I.rank + 1))

theorem covers_iff_exists_insert {V : Type*} [DecidableEq V] {P : FinPoset V}
    {I J : OrderIdeal P} :
    Covers P I J ↔ ∃ x : V, x ∉ I.carrier ∧ J.carrier = insert x I.carrier := by
  constructor
  · rintro ⟨hsub, hcard⟩
    have hdiff_card : (J.carrier \ I.carrier).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      unfold OrderIdeal.rank at hcard
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff_card
    have hxmem : x ∈ J.carrier \ I.carrier := by rw [hx]; exact Finset.mem_singleton_self x
    rcases Finset.mem_sdiff.mp hxmem with ⟨hxJ, hxI⟩
    refine ⟨x, hxI, ?_⟩
    ext y
    simp only [Finset.mem_insert]
    constructor
    · intro hyJ
      by_cases hyI : y ∈ I.carrier
      · exact Or.inr hyI
      · have hy : y ∈ J.carrier \ I.carrier := Finset.mem_sdiff.mpr ⟨hyJ, hyI⟩
        rw [hx, Finset.mem_singleton] at hy
        exact Or.inl hy
    · rintro (rfl | hyI)
      · exact hxJ
      · exact hsub hyI
  · rintro ⟨x, hxI, hJ⟩
    refine ⟨?_, ?_⟩
    · rw [hJ]; exact Finset.subset_insert x I.carrier
    · unfold OrderIdeal.rank
      rw [hJ, Finset.card_insert_of_notMem hxI]

theorem covers_iff_covBy {V : Type*} [DecidableEq V] {P : FinPoset V}
    {I J : OrderIdeal P} :
    Covers P I J ↔ I ⋖ J := by
  constructor
  · intro hcov
    refine ⟨?_, ?_⟩
    · show I.carrier ⊂ J.carrier
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hcov.1, fun heq => ?_⟩
      have hcard := hcov.2
      unfold OrderIdeal.rank at hcard
      rw [heq] at hcard
      omega
    · intro K hIK hKJ
      have h1 : I.carrier.card < K.carrier.card := Finset.card_lt_card hIK
      have h2 : K.carrier.card < J.carrier.card := Finset.card_lt_card hKJ
      have hcard := hcov.2
      unfold OrderIdeal.rank at hcard
      omega
  · intro hcov
    have hlt : I.carrier ⊂ J.carrier := hcov.1
    have hsub : I.carrier ⊆ J.carrier := hlt.1
    have hdiff_ne : (J.carrier \ I.carrier).Nonempty := Finset.sdiff_nonempty.mpr (by
      intro hJI
      exact (Finset.ssubset_iff_subset_ne.mp hlt).2 (Finset.Subset.antisymm hsub hJI))
    -- Pick a P-minimal element x ∈ J \ I so that I ∪ {x} is an order ideal strictly between I and J
    have hex_min : ∃ x ∈ J.carrier \ I.carrier,
        ∀ y ∈ J.carrier \ I.carrier, P.le y x → y = x := by
      let _ : PartialOrder V := P.order
      obtain ⟨x, hxmem, hxmin⟩ := Finset.exists_minimal hdiff_ne
      refine ⟨x, hxmem, fun y hy hyx => P.le_antisymm hyx (hxmin hy hyx)⟩
    obtain ⟨x, hxmem, hxmin⟩ := hex_min
    rcases Finset.mem_sdiff.mp hxmem with ⟨hxJ, hxI⟩
    let K : OrderIdeal P :=
      { carrier := insert x I.carrier
        isLower := fun y z hz hyz => by
          rcases Finset.mem_insert.mp hz with hzx | hzI
          · rw [hzx] at hyz
            by_cases hyI : y ∈ I.carrier
            · exact Finset.mem_insert_of_mem hyI
            · have hyJ : y ∈ J.carrier := J.isLower hxJ hyz
              have hyx : y = x := hxmin y (Finset.mem_sdiff.mpr ⟨hyJ, hyI⟩) hyz
              exact Finset.mem_insert.mpr (Or.inl hyx)
          · exact Finset.mem_insert_of_mem (I.isLower hzI hyz) }
    have hIK : I < K := by
      show I.carrier ⊂ insert x I.carrier
      exact Finset.ssubset_insert hxI
    have hKJ_sub : K.carrier ⊆ J.carrier := Finset.insert_subset hxJ hsub
    have hKJ_eq : K = J := by
      by_contra hne
      have hKJ : K < J := by
        show K.carrier ⊂ J.carrier
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hKJ_sub, fun heq => hne (OrderIdeal.ext heq)⟩
      exact hcov.2 hIK hKJ
    rw [covers_iff_exists_insert]
    exact ⟨x, hxI, congrArg OrderIdeal.carrier hKJ_eq.symm⟩

/-- Number of order ideals of `P` at rank `r`. -/
def rankCount {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun I : OrderIdeal P => I.rank = r)).card

/-- A poset `P` has symmetric rank counts if `L(P)` has equally many ideals at ranks `r` and `n - r`. -/
def HasSymmetricRanks {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) : Prop :=
  ∀ r : ℕ, r ≤ Fintype.card V → rankCount P r = rankCount P (Fintype.card V - r)

/-! ## Section 4: Saturated Chains, Chain Decompositions (`SCD`/`BCD`/`TCD`/`NCD`), & Symmetry Lemma -/

/-- Adjacent relation predicate on a list: `R` holds between every consecutive pair. -/
def IsAdjacentRel {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ IsAdjacentRel R (b :: rest)

theorem isAdjacentRel_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} (hf : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List α}, IsAdjacentRel R l → IsAdjacentRel S (l.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: _, ⟨hab, hrest⟩ => ⟨hf a b hab, isAdjacentRel_map hf hrest⟩

/-- A nonempty saturated chain in `L(P)`: consecutive ideals are related by `Covers P`. -/
structure SaturatedChain {V : Type*} (P : FinPoset V) where
  elems : List (OrderIdeal P)
  nonempty : elems ≠ []
  isChain : IsAdjacentRel (Covers P) elems

namespace SaturatedChain

variable {V : Type*} {P : FinPoset V}

/-- Bottom ideal of a saturated chain. -/
def bot (c : SaturatedChain P) : OrderIdeal P :=
  c.elems.head c.nonempty

/-- Top ideal of a saturated chain. -/
def top (c : SaturatedChain P) : OrderIdeal P :=
  c.elems.getLast c.nonempty

/-- Bottom rank of a saturated chain. -/
def botRank (c : SaturatedChain P) : ℕ :=
  c.bot.rank

/-- Top rank of a saturated chain. -/
def topRank (c : SaturatedChain P) : ℕ :=
  c.top.rank

private theorem list_rank_getElem :
    ∀ (l : List (OrderIdeal P)) (hne : l ≠ []) (_hc : IsAdjacentRel (Covers P) l)
      (i : ℕ) (hi : i < l.length),
      (l[i]'hi).rank = (l.head hne).rank + i
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, i, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp
  | a :: b :: rest, _, ⟨hab, hrest⟩, i, hi => by
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < (b :: rest).length := by simp at hi ⊢; omega
      have ih := list_rank_getElem (b :: rest) (List.cons_ne_nil b rest) hrest j hj
      simp only [List.getElem_cons_succ, List.head_cons] at ih ⊢
      rw [ih, hab.2]
      omega

theorem rank_getElem (c : SaturatedChain P) (i : ℕ) (hi : i < c.elems.length) :
    (c.elems[i]'hi).rank = c.botRank + i :=
  list_rank_getElem c.elems c.nonempty c.isChain i hi

theorem topRank_add_one (c : SaturatedChain P) :
    c.topRank + 1 = c.botRank + c.elems.length := by
  have hlen : 0 < c.elems.length := List.length_pos_of_ne_nil c.nonempty
  have hlast : c.top = c.elems[c.elems.length - 1]'(by omega) :=
    List.getLast_eq_getElem c.nonempty
  unfold topRank
  rw [hlast, c.rank_getElem (c.elems.length - 1) (by omega)]
  omega

theorem botRank_le_topRank (c : SaturatedChain P) : c.botRank ≤ c.topRank := by
  have hlen : 0 < c.elems.length := List.length_pos_of_ne_nil c.nonempty
  have := c.topRank_add_one
  omega

theorem nodup (c : SaturatedChain P) : c.elems.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hr : (c.elems[i.val]'i.isLt).rank = (c.elems[j.val]'j.isLt).rank :=
    congrArg OrderIdeal.rank hij
  rw [c.rank_getElem i.val i.isLt, c.rank_getElem j.val j.isLt] at hr
  exact Fin.ext (by omega)

/-- Exact centered-rank sum over a saturated chain:
`∑ I ∈ c, (2 * rank(I) - n) = |c| * (botRank(c) + topRank(c) - n)`. -/
theorem sum_centered_rank (c : SaturatedChain P) (n : ℕ) :
    (c.elems.map (fun I => (2 * (I.rank : ℤ) - (n : ℤ)))).sum =
      (c.elems.length : ℤ) * ((c.botRank : ℤ) + (c.topRank : ℤ) - (n : ℤ)) := by
  have haux : ∀ (l : List (OrderIdeal P)) (hne : l ≠ []) (hc : IsAdjacentRel (Covers P) l),
      (l.map (fun I => (2 * (I.rank : ℤ) - (n : ℤ)))).sum =
        (l.length : ℤ) * (((l.head hne).rank : ℤ) + ((l.getLast hne).rank : ℤ) - (n : ℤ)) := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons a rest ih =>
      intro _ hc
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.length_singleton, Nat.cast_one, one_mul, List.head_cons, List.getLast_singleton]
        ring
      | cons b tl =>
        rcases hc with ⟨hab, hrest⟩
        have hne' : b :: tl ≠ [] := List.cons_ne_nil b tl
        have hih := ih hne' hrest
        have htop_step : ((b :: tl).getLast hne').rank + 1 = b.rank + (b :: tl).length := by
          let c' : SaturatedChain P := ⟨b :: tl, hne', hrest⟩
          exact c'.topRank_add_one
        have hlast_eq : (a :: b :: tl).getLast (List.cons_ne_nil a _) = (b :: tl).getLast hne' :=
          List.getLast_cons hne'
        rw [List.map_cons, List.sum_cons, hih]
        simp only [List.head_cons, hlast_eq, List.length_cons]
        have hab2 : (b.rank : ℤ) = (a.rank : ℤ) + 1 := by exact_mod_cast hab.2
        have htopZ : (((b :: tl).getLast hne').rank : ℤ) + 1 =
            (b.rank : ℤ) + ((tl.length : ℤ) + 1) := by
          have : ((b :: tl).length : ℤ) = (tl.length : ℤ) + 1 := by simp
          rw [← this]
          exact_mod_cast htop_step
        push_cast
        nlinarith
  exact haux c.elems c.nonempty c.isChain

end SaturatedChain

/-- A chain decomposition (partition into pairwise-disjoint saturated chains) of `L(P)`. -/
structure ChainDecomp {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) where
  chains : List (SaturatedChain P)
  pairwise_disjoint : chains.Pairwise (fun c₁ c₂ => ∀ I : OrderIdeal P, I ∈ c₁.elems → I ∉ c₂.elems)
  covers_all : ∀ I : OrderIdeal P, ∃ c ∈ chains, I ∈ c.elems

section ChainDecompPredicates

variable {V : Type*} [Fintype V] [DecidableEq V] {P : FinPoset V}

/-- Symmetric Chain Decomposition (SCD): every chain satisfies `botRank + topRank = n`. -/
def IsSCD (cd : ChainDecomp P) : Prop :=
  ∀ c ∈ cd.chains, c.botRank + c.topRank = Fintype.card V

/-- Bottom-interlacing Chain Decomposition (BCD): every chain satisfies
`botRank + topRank ∈ {n - 1, n}`, stated without `ℕ`-subtraction underflow. -/
def IsBCD (cd : ChainDecomp P) : Prop :=
  ∀ c ∈ cd.chains,
    c.botRank + c.topRank = Fintype.card V ∨
    c.botRank + c.topRank + 1 = Fintype.card V

/-- Top-interlacing Chain Decomposition (TCD): every chain satisfies
`botRank + topRank ∈ {n, n + 1}`. -/
def IsTCD (cd : ChainDecomp P) : Prop :=
  ∀ c ∈ cd.chains,
    c.botRank + c.topRank = Fintype.card V ∨
    c.botRank + c.topRank = Fintype.card V + 1

/-- Two saturated chains are nested if one chain's rank interval contains the other's. -/
def IsNestedPair (c₁ c₂ : SaturatedChain P) : Prop :=
  (c₁.botRank ≤ c₂.botRank ∧ c₂.topRank ≤ c₁.topRank) ∨
  (c₂.botRank ≤ c₁.botRank ∧ c₁.topRank ≤ c₂.topRank)

/-- Nested Chain Decomposition (NCD): every pair of chains has nested rank intervals. -/
def IsNCD (cd : ChainDecomp P) : Prop :=
  ∀ c₁ ∈ cd.chains, ∀ c₂ ∈ cd.chains, IsNestedPair c₁ c₂

theorem IsSCD.isBCD {cd : ChainDecomp P} (h : IsSCD cd) : IsBCD cd :=
  fun c hc => Or.inl (h c hc)

theorem IsSCD.isTCD {cd : ChainDecomp P} (h : IsSCD cd) : IsTCD cd :=
  fun c hc => Or.inl (h c hc)

/-- Every BCD is automatically a nested chain decomposition (NCD). -/
theorem IsBCD.isNCD {cd : ChainDecomp P} (h : IsBCD cd) : IsNCD cd := by
  intro c₁ hc₁ c₂ hc₂
  unfold IsNestedPair
  have h1 := h c₁ hc₁
  have h2 := h c₂ hc₂
  omega

/-- Every TCD is automatically a nested chain decomposition (NCD). -/
theorem IsTCD.isNCD {cd : ChainDecomp P} (h : IsTCD cd) : IsNCD cd := by
  intro c₁ hc₁ c₂ hc₂
  unfold IsNestedPair
  have h1 := h c₁ hc₁
  have h2 := h c₂ hc₂
  omega

/-- Every SCD is automatically a nested chain decomposition (NCD). -/
theorem IsSCD.isNCD {cd : ChainDecomp P} (h : IsSCD cd) : IsNCD cd :=
  h.isBCD.isNCD

theorem ChainDecomp.flatten_nodup (cd : ChainDecomp P) :
    (cd.chains.flatMap SaturatedChain.elems).Nodup := by
  have haux : ∀ (cs : List (SaturatedChain P)),
      cs.Pairwise (fun c₁ c₂ => ∀ I : OrderIdeal P, I ∈ c₁.elems → I ∉ c₂.elems) →
      (cs.flatMap SaturatedChain.elems).Nodup := by
    intro cs
    induction cs with
    | nil => intro _; simp
    | cons c rest ih =>
      intro hp
      rcases List.pairwise_cons.mp hp with ⟨hdisj, hrest⟩
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨c.nodup, ih hrest, ?_⟩
      intro I hIc J hJrest heq
      subst heq
      rcases List.mem_flatMap.mp hJrest with ⟨c₂, hc₂, hIc₂⟩
      exact hdisj c₂ hc₂ I hIc hIc₂
  exact haux cd.chains cd.pairwise_disjoint

theorem ChainDecomp.flatten_toFinset_eq_univ (cd : ChainDecomp P) :
    (cd.chains.flatMap SaturatedChain.elems).toFinset = Finset.univ := by
  ext I
  simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_univ, iff_true]
  exact cd.covers_all I

/-- Partitioning `L(P)` into chains equates the global centered-rank sum to the sum over chains. -/
theorem sum_centered_rank_chainDecomp (cd : ChainDecomp P) :
    (∑ I : OrderIdeal P, (2 * (I.rank : ℤ) - (Fintype.card V : ℤ))) =
      (cd.chains.map (fun c =>
        (c.elems.length : ℤ) * ((c.botRank : ℤ) + (c.topRank : ℤ) - (Fintype.card V : ℤ)))).sum := by
  let f : OrderIdeal P → ℤ := fun I => 2 * (I.rank : ℤ) - (Fintype.card V : ℤ)
  have h1 : (∑ I : OrderIdeal P, f I) = ((cd.chains.flatMap SaturatedChain.elems).map f).sum := by
    rw [← cd.flatten_toFinset_eq_univ, List.sum_toFinset f cd.flatten_nodup]
  have hflat : ∀ (ls : List (SaturatedChain P)),
      ((ls.flatMap SaturatedChain.elems).map f).sum =
        (ls.map (fun c => (c.elems.map f).sum)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons c rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [h1, hflat]
  congr 1
  refine List.map_congr_left ?_
  intro c _
  exact c.sum_centered_rank (Fintype.card V)

/-- For any finite poset with symmetric rank counts, the global centered-rank sum vanishes. -/
theorem sum_centered_rank_eq_zero_of_symmetric_ranks (hsym : HasSymmetricRanks P) :
    (∑ I : OrderIdeal P, (2 * (I.rank : ℤ) - (Fintype.card V : ℤ))) = 0 := by
  set n := Fintype.card V
  let g : ℕ → ℤ := fun r => (rankCount P r : ℤ) * (2 * (r : ℤ) - (n : ℤ))
  have hgroup : (∑ I : OrderIdeal P, (2 * (I.rank : ℤ) - (n : ℤ))) =
      ∑ r ∈ Finset.range (n + 1), g r := by
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (OrderIdeal P)))
      (t := Finset.range (n + 1))
      (g := OrderIdeal.rank)
      (f := fun I : OrderIdeal P => (2 * (I.rank : ℤ) - (n : ℤ)))
      (fun I _ => Finset.mem_range.mpr (Nat.lt_succ_of_le I.rank_le_card))
    rw [← hfiber]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∑ I ∈ Finset.univ.filter (fun I : OrderIdeal P => I.rank = r),
        (2 * (I.rank : ℤ) - (n : ℤ)) =
        ∑ _I ∈ Finset.univ.filter (fun I : OrderIdeal P => I.rank = r),
        (2 * (r : ℤ) - (n : ℤ)) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      have hr : I.rank = r := (Finset.mem_filter.mp hI).2
      rw [hr]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hgroup]
  have hrefl : ∑ r ∈ Finset.range (n + 1), g (n - r) = ∑ r ∈ Finset.range (n + 1), g r := by
    have h := Finset.sum_range_reflect g (n + 1)
    simpa [Nat.add_sub_add_right] using h
  have hpair : ∑ r ∈ Finset.range (n + 1), (g r + g (n - r)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrc : rankCount P r = rankCount P (n - r) := hsym r hrle
    have hsub : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Nat.cast_sub hrle
    dsimp only [g]
    rw [← hrc, hsub]
    ring
  rw [Finset.sum_add_distrib, hrefl] at hpair
  linarith

private theorem list_sum_eq_zero_of_nonpos :
    ∀ {l : List ℤ}, (∀ x ∈ l, x ≤ 0) → l.sum = 0 → ∀ x ∈ l, x = 0
  | [], _, _, _, hx => absurd hx (List.not_mem_nil)
  | a :: rest, hle, hsum, x, hx => by
    have ha : a ≤ 0 := hle a (List.mem_cons_self ..)
    have hrest_le : ∀ y ∈ rest, y ≤ 0 := fun y hy => hle y (List.mem_cons_of_mem a hy)
    have hrest_sum : rest.sum ≤ 0 := by
      clear ha hsum hx hle x
      induction rest with
      | nil => simp
      | cons b tl ih =>
        have hb : b ≤ 0 := hrest_le b (List.mem_cons_self ..)
        have htl : tl.sum ≤ 0 := ih (fun y hy => hrest_le y (List.mem_cons_of_mem b hy))
        simp only [List.sum_cons]
        linarith
    simp only [List.sum_cons] at hsum
    have ha0 : a = 0 := by linarith
    have hrest0 : rest.sum = 0 := by linarith
    rcases List.mem_cons.mp hx with rfl | hxrest
    · exact ha0
    · exact list_sum_eq_zero_of_nonpos hrest_le hrest0 x hxrest

private theorem list_sum_eq_zero_of_nonneg :
    ∀ {l : List ℤ}, (∀ x ∈ l, 0 ≤ x) → l.sum = 0 → ∀ x ∈ l, x = 0
  | [], _, _, _, hx => absurd hx (List.not_mem_nil)
  | a :: rest, hge, hsum, x, hx => by
    have ha : 0 ≤ a := hge a (List.mem_cons_self ..)
    have hrest_ge : ∀ y ∈ rest, 0 ≤ y := fun y hy => hge y (List.mem_cons_of_mem a hy)
    have hrest_sum : 0 ≤ rest.sum := by
      clear ha hsum hx hge x
      induction rest with
      | nil => simp
      | cons b tl ih =>
        have hb : 0 ≤ b := hrest_ge b (List.mem_cons_self ..)
        have htl : 0 ≤ tl.sum := ih (fun y hy => hrest_ge y (List.mem_cons_of_mem b hy))
        simp only [List.sum_cons]
        linarith
    simp only [List.sum_cons] at hsum
    have ha0 : a = 0 := by linarith
    have hrest0 : rest.sum = 0 := by linarith
    rcases List.mem_cons.mp hx with rfl | hxrest
    · exact ha0
    · exact list_sum_eq_zero_of_nonneg hrest_ge hrest0 x hxrest

/-- **General Symmetry Lemma (BCD = SCD):** On any finite poset with symmetric rank counts,
a chain decomposition is a BCD if and only if it is an SCD. -/
theorem isBCD_iff_isSCD_of_symmetric_ranks (hsym : HasSymmetricRanks P) (cd : ChainDecomp P) :
    IsBCD cd ↔ IsSCD cd := by
  refine ⟨fun hbcd => ?_, IsSCD.isBCD⟩
  have hsum : (cd.chains.map (fun c =>
      (c.elems.length : ℤ) * ((c.botRank : ℤ) + (c.topRank : ℤ) - (Fintype.card V : ℤ)))).sum = 0 := by
    rw [← sum_centered_rank_chainDecomp cd, sum_centered_rank_eq_zero_of_symmetric_ranks hsym]
  have hnonpos : ∀ x ∈ cd.chains.map (fun c =>
      (c.elems.length : ℤ) * ((c.botRank : ℤ) + (c.topRank : ℤ) - (Fintype.card V : ℤ))), x ≤ 0 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    have hc_bcd := hbcd c hc
    have hlen : (0 : ℤ) ≤ (c.elems.length : ℤ) := Nat.cast_nonneg _
    have hdiff : (c.botRank : ℤ) + (c.topRank : ℤ) - (Fintype.card V : ℤ) ≤ 0 := by omega
    exact mul_nonpos_of_nonneg_of_nonpos hlen hdiff
  intro c hc
  have hzero := list_sum_eq_zero_of_nonpos hnonpos hsum _ (List.mem_map_of_mem hc)
  have hlen_ne : (c.elems.length : ℤ) ≠ 0 := by
    have hpos : 0 < c.elems.length := List.length_pos_of_ne_nil c.nonempty
    omega
  rcases mul_eq_zero.mp hzero with hbad | hdiff
  · exact absurd hbad hlen_ne
  · omega

/-- **General Symmetry Lemma (TCD = SCD):** On any finite poset with symmetric rank counts,
a chain decomposition is a TCD if and only if it is an SCD. -/
theorem isTCD_iff_isSCD_of_symmetric_ranks (hsym : HasSymmetricRanks P) (cd : ChainDecomp P) :
    IsTCD cd ↔ IsSCD cd := by
  refine ⟨fun htcd => ?_, IsSCD.isTCD⟩
  have hsum : (cd.chains.map (fun c =>
      (c.elems.length : ℤ) * ((c.botRank : ℤ) + (c.topRank : ℤ) - (Fintype.card V : ℤ)))).sum = 0 := by
    rw [← sum_centered_rank_chainDecomp cd, sum_centered_rank_eq_zero_of_symmetric_ranks hsym]
  have hnonneg : ∀ x ∈ cd.chains.map (fun c =>
      (c.elems.length : ℤ) * ((c.botRank : ℤ) + (c.topRank : ℤ) - (Fintype.card V : ℤ))), 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    have hc_tcd := htcd c hc
    have hlen : (0 : ℤ) ≤ (c.elems.length : ℤ) := Nat.cast_nonneg _
    have hdiff : 0 ≤ (c.botRank : ℤ) + (c.topRank : ℤ) - (Fintype.card V : ℤ) := by omega
    exact mul_nonneg hlen hdiff
  intro c hc
  have hzero := list_sum_eq_zero_of_nonneg hnonneg hsum _ (List.mem_map_of_mem hc)
  have hlen_ne : (c.elems.length : ℤ) ≠ 0 := by
    have hpos : 0 < c.elems.length := List.length_pos_of_ne_nil c.nonempty
    omega
  rcases mul_eq_zero.mp hzero with hbad | hdiff
  · exact absurd hbad hlen_ne
  · omega

private theorem list_filter_length_le_of_imp {α : Type*} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => le_rfl
  | a :: rest, himp => by
    have hrest := list_filter_length_le_of_imp (l := rest)
      (fun x hx => himp x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      cases hq : q a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    · have hq : q a = true := himp a (List.mem_cons_self ..) hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
      omega

private theorem list_filter_length_lt_of_imp_witness {α : Type*} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
      (∃ x ∈ l, q x = true ∧ p x = false) →
      (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: rest, himp, ⟨x, hx, hqx, hpx⟩ => by
    rcases List.mem_cons.mp hx with rfl | hxrest
    · have hrest := list_filter_length_le_of_imp (l := rest)
        (fun y hy => himp y (List.mem_cons_of_mem x hy))
      simp only [List.filter_cons, hpx, hqx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hrest := list_filter_length_lt_of_imp_witness (l := rest)
        (fun y hy => himp y (List.mem_cons_of_mem a hy)) ⟨x, hxrest, hqx, hpx⟩
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
        cases hq : q a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      · have hq : q a = true := himp a (List.mem_cons_self ..) hp
        simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
        omega

private theorem list_exists_min_nat {α : Type*} (f : α → ℕ) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f x ≤ f y
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, List.mem_cons_self .., fun y hy => by
      rcases List.mem_singleton.mp hy with rfl; exact le_rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm, hmin⟩ := list_exists_min_nat f (l := b :: rest) (List.cons_ne_nil _ _)
    by_cases hle : f a ≤ f m
    · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyrest
      · exact le_rfl
      · exact le_trans hle (hmin y hyrest)
    · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyrest
      · omega
      · exact hmin y hyrest

omit [Fintype V] [DecidableEq V] in
theorem SaturatedChain.filter_rank_length (c : SaturatedChain P) (r : ℕ) :
    (c.elems.filter (fun I => decide (I.rank = r))).length =
      if c.botRank ≤ r ∧ r ≤ c.topRank then 1 else 0 := by
  have hle1 : (c.elems.filter (fun I => decide (I.rank = r))).length ≤ 1 := by
    have hnd : (c.elems.filter (fun I => decide (I.rank = r))).Nodup := c.nodup.filter _
    cases hf : c.elems.filter (fun I => decide (I.rank = r)) with
    | nil => simp
    | cons x rest =>
      cases rest with
      | nil => simp
      | cons y tl =>
        rw [hf] at hnd
        have hxmem : x ∈ c.elems.filter (fun I => decide (I.rank = r)) := by rw [hf]; simp
        have hymem : y ∈ c.elems.filter (fun I => decide (I.rank = r)) := by rw [hf]; simp
        have hx := List.mem_filter.mp hxmem
        have hy := List.mem_filter.mp hymem
        have hrx : x.rank = r := decide_eq_true_eq.mp hx.2
        have hry : y.rank = r := decide_eq_true_eq.mp hy.2
        obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx.1
        obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hy.1
        rw [c.rank_getElem ix hix] at hrx
        rw [c.rank_getElem iy hiy] at hry
        have hixy : ix = iy := by omega
        subst hixy
        have hne : c.elems[ix]'hix ≠ c.elems[ix]'hix := by
          have := (List.nodup_cons.mp hnd).1
          exact fun heq => this (by simp [heq])
        exact absurd rfl hne
  split_ifs with hrange
  · have hpos : 0 < (c.elems.filter (fun I => decide (I.rank = r))).length := by
      have htop := c.topRank_add_one
      have hi : r - c.botRank < c.elems.length := by omega
      have hmem : c.elems[r - c.botRank]'hi ∈ c.elems.filter (fun I => decide (I.rank = r)) := by
        rw [List.mem_filter]
        refine ⟨List.getElem_mem hi, decide_eq_true_eq.mpr ?_⟩
        rw [c.rank_getElem (r - c.botRank) hi]
        omega
      exact List.length_pos_of_mem hmem
    omega
  · cases hf : c.elems.filter (fun I => decide (I.rank = r)) with
    | nil => rfl
    | cons x rest =>
      exfalso
      have hxmem : x ∈ c.elems.filter (fun I => decide (I.rank = r)) := by rw [hf]; simp
      have hx := List.mem_filter.mp hxmem
      have hrx : x.rank = r := decide_eq_true_eq.mp hx.2
      obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx.1
      rw [c.rank_getElem ix hix] at hrx
      have htop := c.topRank_add_one
      exact hrange ⟨by omega, by omega⟩

theorem ChainDecomp.rankCount_eq_filter_chains (cd : ChainDecomp P) (r : ℕ) :
    rankCount P r =
      (cd.chains.filter (fun c => decide (c.botRank ≤ r ∧ r ≤ c.topRank))).length := by
  unfold rankCount
  have h1 : (Finset.univ.filter (fun I : OrderIdeal P => I.rank = r)).card =
      ((cd.chains.flatMap SaturatedChain.elems).filter (fun I => decide (I.rank = r))).length := by
    have hfin : (Finset.univ.filter (fun I : OrderIdeal P => I.rank = r)) =
        ((cd.chains.flatMap SaturatedChain.elems).filter (fun I => decide (I.rank = r))).toFinset := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
        List.mem_flatMap, decide_eq_true_eq]
      exact ⟨fun hr => ⟨cd.covers_all I, hr⟩, fun h => h.2⟩
    rw [hfin, List.toFinset_card_of_nodup (cd.flatten_nodup.filter _)]
  rw [h1]
  have haux : ∀ (ls : List (SaturatedChain P)),
      ((ls.flatMap SaturatedChain.elems).filter (fun I => decide (I.rank = r))).length =
        (ls.filter (fun c => decide (c.botRank ≤ r ∧ r ≤ c.topRank))).length := by
    intro ls
    induction ls with
    | nil => simp
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, ih,
        c.filter_rank_length r, List.filter_cons]
      by_cases h : c.botRank ≤ r ∧ r ≤ c.topRank
      · simp [h, Nat.add_comm]
      · simp [h]
  exact haux cd.chains

/-- **General Symmetry Lemma (NCD = SCD under symmetric unimodal peak):** On any finite poset
with symmetric rank counts and a unique maximum rank count at `m` (`2 * m = |V|`), a chain
decomposition is a nested chain decomposition (NCD) if and only if it is an SCD. -/
theorem isNCD_iff_isSCD_of_symmetric_peak (hsym : HasSymmetricRanks P) (m : ℕ)
    (h2m : 2 * m = Fintype.card V)
    (hpeak : ∀ r ≤ Fintype.card V, r ≠ m → rankCount P r < rankCount P m)
    (cd : ChainDecomp P) :
    IsNCD cd ↔ IsSCD cd := by
  refine ⟨fun hncd => ?_, IsSCD.isNCD⟩
  set n := Fintype.card V
  have hne : cd.chains ≠ [] := by
    obtain ⟨c, hc, _⟩ := cd.covers_all (OrderIdeal.bot P)
    exact List.ne_nil_of_mem hc
  obtain ⟨cmin, hcmin, hmin⟩ := list_exists_min_nat (fun c : SaturatedChain P => c.topRank - c.botRank) hne
  have hnest_all : ∀ c ∈ cd.chains, c.botRank ≤ cmin.botRank ∧ cmin.topRank ≤ c.topRank := by
    intro c hc
    have hle := hmin c hc
    have hcb := c.botRank_le_topRank
    have hmb := cmin.botRank_le_topRank
    rcases hncd c hc cmin hcmin with h1 | h2
    · exact h1
    · exact ⟨by omega, by omega⟩
  set astar := cmin.botRank
  have hastar_le : astar ≤ n := cmin.bot.rank_le_card
  have hrc_astar : rankCount P astar = cd.chains.length := by
    rw [cd.rankCount_eq_filter_chains astar]
    have hfilt : cd.chains.filter (fun c => decide (c.botRank ≤ astar ∧ astar ≤ c.topRank)) = cd.chains := by
      refine List.filter_eq_self.mpr fun c hc => decide_eq_true_eq.mpr ?_
      have hn := hnest_all c hc
      have hmb := cmin.botRank_le_topRank
      exact ⟨hn.1, le_trans hmb hn.2⟩
    rw [hfilt]
  have hrc_m_le : rankCount P m ≤ rankCount P astar := by
    rw [hrc_astar, cd.rankCount_eq_filter_chains m]
    exact List.length_filter_le _ _
  have hastar_eq_m : astar = m := by
    by_contra hne_m
    have hlt := hpeak astar hastar_le hne_m
    omega
  have hall_m : ∀ c ∈ cd.chains, c.botRank ≤ m ∧ m ≤ c.topRank := by
    intro c hc
    have hn := hnest_all c hc
    have hmb := cmin.botRank_le_topRank
    exact ⟨hastar_eq_m ▸ hn.1, le_trans (hastar_eq_m ▸ hmb) hn.2⟩
  have hrc_lo : ∀ r ≤ m, rankCount P r = (cd.chains.filter (fun c => decide (c.botRank ≤ r))).length := by
    intro r hr
    rw [cd.rankCount_eq_filter_chains r]
    congr 1
    refine List.filter_congr fun c hc => ?_
    have hm := hall_m c hc
    have : r ≤ c.topRank := le_trans hr hm.2
    simp [this]
  have hrc_hi : ∀ r ≤ m, rankCount P (n - r) = (cd.chains.filter (fun c => decide (n - r ≤ c.topRank))).length := by
    intro r hr
    rw [cd.rankCount_eq_filter_chains (n - r)]
    congr 1
    refine List.filter_congr fun c hc => ?_
    have hm := hall_m c hc
    have : c.botRank ≤ n - r := by omega
    simp [this]
  intro c₀ hc₀
  have hc₀m := hall_m c₀ hc₀
  have hc₀top : c₀.topRank ≤ n := c₀.top.rank_le_card
  have hnot_lt : ¬ (c₀.topRank < n - c₀.botRank) := by
    intro hlt
    have hlt_len := list_filter_length_lt_of_imp_witness
      (l := cd.chains)
      (p := fun c => decide (n - c₀.botRank ≤ c.topRank))
      (q := fun c => decide (c.botRank ≤ c₀.botRank))
      (fun c hc hp => by
        rw [decide_eq_true_eq] at hp ⊢
        by_contra hgt
        rcases hncd c₀ hc₀ c hc with h1 | h2 <;> omega)
      ⟨c₀, hc₀, decide_eq_true_eq.mpr le_rfl, decide_eq_false (by omega)⟩
    have heq := hsym c₀.botRank (by omega)
    rw [hrc_lo c₀.botRank hc₀m.1, hrc_hi c₀.botRank hc₀m.1] at heq
    omega
  have hnot_gt : ¬ (n - c₀.botRank < c₀.topRank) := by
    intro hgt
    set r := n - c₀.topRank
    have hrm : r ≤ m := by omega
    have hnr : n - r = c₀.topRank := by omega
    have hlt_len := list_filter_length_lt_of_imp_witness
      (l := cd.chains)
      (p := fun c => decide (c.botRank ≤ r))
      (q := fun c => decide (n - r ≤ c.topRank))
      (fun c hc hp => by
        rw [decide_eq_true_eq] at hp ⊢
        by_contra hlt2
        rcases hncd c hc c₀ hc₀ with h1 | h2 <;> omega)
      ⟨c₀, hc₀, decide_eq_true_eq.mpr (by omega), decide_eq_false (by omega)⟩
    have heq := hsym r (by omega)
    rw [hrc_lo r hrm, hrc_hi r hrm] at heq
    omega
  omega

end ChainDecompPredicates

/-! ## Section 5: Poset Isomorphism Transport of Ideals and Chain Decompositions -/

namespace PosetIso

section IdealAndChain

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
variable {P : FinPoset V} {Q : FinPoset W}

/-- Transport an order ideal across a poset isomorphism `e : PosetIso P Q`. -/
def mapIdealFun (e : PosetIso P Q) (I : OrderIdeal P) : OrderIdeal Q where
  carrier := I.carrier.image e.toEquiv
  isLower x y hy hxy := by
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    refine Finset.mem_image.mpr ⟨e.toEquiv.symm x, ?_, Equiv.apply_symm_apply _ _⟩
    have hle : P.le (e.toEquiv.symm x) y' := by
      rw [← e.map_rel_iff, Equiv.apply_symm_apply]
      exact hxy
    exact I.isLower hy' hle

/-- Equivalence of order-ideal lattices induced by a poset isomorphism. -/
def mapIdeal (e : PosetIso P Q) : OrderIdeal P ≃ OrderIdeal Q where
  toFun := e.mapIdealFun
  invFun := e.symm.mapIdealFun
  left_inv I := by
    ext x
    simp only [mapIdealFun, PosetIso.symm, OrderIdeal.mem_carrier, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, hwx⟩
      have : y = x := by simpa using hwx
      rwa [← this]
    · intro hx
      exact ⟨e.toEquiv x, ⟨x, hx, rfl⟩, Equiv.symm_apply_apply _ _⟩
  right_inv J := by
    ext w
    simp only [mapIdealFun, PosetIso.symm, OrderIdeal.mem_carrier, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, hxw⟩
      have : y = w := by simpa using hxw
      rwa [← this]
    · intro hw
      exact ⟨e.toEquiv.symm w, ⟨w, hw, rfl⟩, Equiv.apply_symm_apply _ _⟩

@[simp]
theorem mapIdeal_rank (e : PosetIso P Q) (I : OrderIdeal P) :
    (e.mapIdeal I).rank = I.rank :=
  Finset.card_image_of_injective I.carrier e.toEquiv.injective

theorem mapIdeal_covers (e : PosetIso P Q) {I J : OrderIdeal P} (h : Covers P I J) :
    Covers Q (e.mapIdeal I) (e.mapIdeal J) := by
  refine ⟨Finset.image_subset_image h.1, ?_⟩
  rw [e.mapIdeal_rank, e.mapIdeal_rank]
  exact h.2

/-- Transport a saturated chain across a poset isomorphism. -/
def mapChain (e : PosetIso P Q) (c : SaturatedChain P) : SaturatedChain Q where
  elems := c.elems.map e.mapIdeal
  nonempty := by
    intro h
    exact c.nonempty (List.map_eq_nil_iff.mp h)
  isChain := isAdjacentRel_map (fun _ _ h => e.mapIdeal_covers h) c.isChain

@[simp]
theorem mapChain_botRank (e : PosetIso P Q) (c : SaturatedChain P) :
    (e.mapChain c).botRank = c.botRank := by
  unfold SaturatedChain.botRank SaturatedChain.bot mapChain
  rw [List.head_map]
  exact e.mapIdeal_rank _

@[simp]
theorem mapChain_topRank (e : PosetIso P Q) (c : SaturatedChain P) :
    (e.mapChain c).topRank = c.topRank := by
  unfold SaturatedChain.topRank SaturatedChain.top mapChain
  rw [List.getLast_map]
  exact e.mapIdeal_rank _

end IdealAndChain

section ChainDecompMap

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {P : FinPoset V} {Q : FinPoset W}

/-- Transport a chain decomposition across a poset isomorphism. -/
def mapChainDecomp (e : PosetIso P Q) (cd : ChainDecomp P) : ChainDecomp Q where
  chains := cd.chains.map e.mapChain
  pairwise_disjoint := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ cd.pairwise_disjoint
    intro c₁ c₂ hdisj J hJ₁ hJ₂
    simp only [mapChain, List.mem_map] at hJ₁ hJ₂
    rcases hJ₁ with ⟨I₁, hI₁, rfl⟩
    rcases hJ₂ with ⟨I₂, hI₂, heq⟩
    have hIeq : I₁ = I₂ := e.mapIdeal.injective heq.symm
    subst hIeq
    exact hdisj I₁ hI₁ hI₂
  covers_all J := by
    obtain ⟨c, hc, hmem⟩ := cd.covers_all (e.mapIdeal.symm J)
    refine ⟨e.mapChain c, List.mem_map_of_mem hc, ?_⟩
    simp only [mapChain, List.mem_map]
    exact ⟨e.mapIdeal.symm J, hmem, Equiv.apply_symm_apply _ _⟩

theorem mapChainDecomp_isSCD (e : PosetIso P Q) {cd : ChainDecomp P} (h : IsSCD cd) :
    IsSCD (e.mapChainDecomp cd) := by
  intro c' hc'
  rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
  rw [e.mapChain_botRank, e.mapChain_topRank, ← Fintype.card_congr e.toEquiv]
  exact h c hc

theorem mapChainDecomp_isBCD (e : PosetIso P Q) {cd : ChainDecomp P} (h : IsBCD cd) :
    IsBCD (e.mapChainDecomp cd) := by
  intro c' hc'
  rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
  rw [e.mapChain_botRank, e.mapChain_topRank, ← Fintype.card_congr e.toEquiv]
  exact h c hc

theorem mapChainDecomp_isTCD (e : PosetIso P Q) {cd : ChainDecomp P} (h : IsTCD cd) :
    IsTCD (e.mapChainDecomp cd) := by
  intro c' hc'
  rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
  rw [e.mapChain_botRank, e.mapChain_topRank, ← Fintype.card_congr e.toEquiv]
  exact h c hc

theorem mapChainDecomp_isNCD (e : PosetIso P Q) {cd : ChainDecomp P} (h : IsNCD cd) :
    IsNCD (e.mapChainDecomp cd) := by
  intro c₁' hc₁' c₂' hc₂'
  rcases List.mem_map.mp hc₁' with ⟨c₁, hc₁, rfl⟩
  rcases List.mem_map.mp hc₂' with ⟨c₂, hc₂, rfl⟩
  unfold IsNestedPair
  rw [e.mapChain_botRank, e.mapChain_topRank, e.mapChain_botRank, e.mapChain_topRank]
  exact h c₁ hc₁ c₂ hc₂

end ChainDecompMap

end PosetIso

/-! ## Section 6: Linear Extensions -/

/-- A labeling `L : Fin n ≃ Fin n` (mapping element `x ↦ label(x)`) is a linear extension of `P`
if it is order-preserving: `x ≤_P y → L x ≤ L y`. -/
def IsLinearExtension {n : ℕ} (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) : Prop :=
  ∀ x y : Fin n, P.le x y → L x ≤ L y

instance instDecidableIsLinearExtension {n : ℕ} (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    Decidable (IsLinearExtension P L) :=
  inferInstanceAs (Decidable (∀ x y : Fin n, P.le x y → L x ≤ L y))

theorem isLinearExtension_iff_lt {n : ℕ} (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    IsLinearExtension P L ↔ ∀ x y : Fin n, P.lt x y → L x < L y := by
  constructor
  · intro h x y hlt
    exact lt_of_le_of_ne (h x y (P.le_of_lt hlt))
      (fun heq => P.ne_of_lt hlt (L.injective heq))
  · intro h x y hle
    by_cases hxy : x = y
    · subst hxy; exact le_rfl
    · exact le_of_lt (h x y (P.lt_of_le_of_ne hle hxy))

/-- Adjacent-edge characterization of linear extensions of a fence `F(α)`. -/
theorem isLinearExtension_fence_iff (α : List ℕ) (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) :
    IsLinearExtension (fencePoset α) L ↔
      ∀ i : ℕ, (hi : i < α.sum) →
        if fenceEdgeUp α i then
          L ⟨i, Nat.lt_succ_of_lt hi⟩ < L ⟨i + 1, Nat.succ_lt_succ hi⟩
        else
          L ⟨i + 1, Nat.succ_lt_succ hi⟩ < L ⟨i, Nat.lt_succ_of_lt hi⟩ := by
  constructor
  · intro h i hi
    cases hc : fenceEdgeUp α i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : (fencePoset α).le ⟨i + 1, by omega⟩ ⟨i, by omega⟩ :=
        fenceLe_of_coverEdge (Or.inr ⟨rfl, hc⟩)
      have hne : (⟨i + 1, by omega⟩ : Fin (α.sum + 1)) ≠ ⟨i, by omega⟩ := by
        intro heq; simp [Fin.ext_iff] at heq
      exact lt_of_le_of_ne (h _ _ hle) (fun heq => hne (L.injective heq))
    · simp only [↓reduceIte]
      have hle : (fencePoset α).le ⟨i, by omega⟩ ⟨i + 1, by omega⟩ :=
        fenceLe_of_coverEdge (Or.inl ⟨rfl, hc⟩)
      have hne : (⟨i, by omega⟩ : Fin (α.sum + 1)) ≠ ⟨i + 1, by omega⟩ := by
        intro heq; simp [Fin.ext_iff] at heq
      exact lt_of_le_of_ne (h _ _ hle) (fun heq => hne (L.injective heq))
  · intro h x y hxy
    have hrt := (fenceLe_iff_reflTransGen α x y).mp hxy
    clear hxy
    induction hrt with
    | refl => exact le_rfl
    | @tail u v _ hstep ih =>
      refine le_trans ih ?_
      rcases hstep with ⟨hv, hup⟩ | ⟨hu, hdn⟩
      · have hu' : u.val < α.sum := by have := v.isLt; omega
        have h' := h u.val hu'
        rw [hup] at h'
        simp only [↓reduceIte] at h'
        have hv' : (⟨u.val + 1, by omega⟩ : Fin (α.sum + 1)) = v := Fin.ext hv.symm
        rw [hv'] at h'
        exact le_of_lt h'
      · have hv' : v.val < α.sum := by have := u.isLt; omega
        have h' := h v.val hv'
        rw [hdn] at h'
        simp only [Bool.false_eq_true, ↓reduceIte] at h'
        have hu' : (⟨v.val + 1, by omega⟩ : Fin (α.sum + 1)) = u := Fin.ext hu.symm
        rw [hu'] at h'
        exact le_of_lt h'

end FenceLexCounterexample
