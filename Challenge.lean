/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Relation
public import Mathlib.Order.Cover
public import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic

@[expose] public section

namespace FenceLexCounterexample

open Finset

/-! ## Core Poset, Fence, Ideal Lattice, and Chain Decomposition Definitions -/

structure FinPoset (V : Type*) where
  order : PartialOrder V
  decLe : @DecidableRel V V order.le
  decLt : @DecidableRel V V order.lt

namespace FinPoset
variable {V : Type*}
def le (P : FinPoset V) (x y : V) : Prop := @LE.le V P.order.toLE x y
def lt (P : FinPoset V) (x y : V) : Prop := @LT.lt V P.order.toLT x y
instance instDecidableLe (P : FinPoset V) (x y : V) : Decidable (P.le x y) := P.decLe x y
instance instDecidableLt (P : FinPoset V) (x y : V) : Decidable (P.lt x y) := P.decLt x y
end FinPoset

def IsComposition (α : List ℕ) : Prop := ∀ a ∈ α, 1 ≤ a

def fenceEdgeDirsAux : List ℕ → Bool → List Bool
  | [], _ => []
  | a :: rest, up => List.replicate a up ++ fenceEdgeDirsAux rest (!up)

def fenceEdgeDirs (α : List ℕ) : List Bool := fenceEdgeDirsAux α true

def fenceEdgeUp (α : List ℕ) (k : ℕ) : Bool := ((fenceEdgeDirs α)[k]?).getD false

def fenceLeBool (α : List ℕ) (u v : Fin (α.sum + 1)) : Bool :=
  (decide (u.val ≤ v.val) &&
      (List.range (v.val - u.val)).all (fun d => fenceEdgeUp α (u.val + d))) ||
  (decide (v.val ≤ u.val) &&
      (List.range (u.val - v.val)).all (fun d => !fenceEdgeUp α (v.val + d)))

def fenceLe (α : List ℕ) (u v : Fin (α.sum + 1)) : Prop :=
  (u.val ≤ v.val ∧ ∀ k : ℕ, u.val ≤ k → k < v.val → fenceEdgeUp α k = true) ∨
  (v.val ≤ u.val ∧ ∀ k : ℕ, v.val ≤ k → k < u.val → fenceEdgeUp α k = false)

theorem fenceLe_iff_fenceLeBool (α : List ℕ) (u v : Fin (α.sum + 1)) :
    fenceLe α u v ↔ fenceLeBool α u v = true := by sorry

instance instDecidableFenceLe (α : List ℕ) (u v : Fin (α.sum + 1)) :
    Decidable (fenceLe α u v) :=
  decidable_of_iff (fenceLeBool α u v = true) (fenceLe_iff_fenceLeBool α u v).symm

theorem fenceLe_refl (α : List ℕ) (u : Fin (α.sum + 1)) : fenceLe α u u := by sorry
theorem fenceLe_antisymm (α : List ℕ) {u v : Fin (α.sum + 1)}
    (huv : fenceLe α u v) (hvu : fenceLe α v u) : u = v := by sorry
theorem fenceLe_trans (α : List ℕ) {u v w : Fin (α.sum + 1)}
    (huv : fenceLe α u v) (hvw : fenceLe α v w) : fenceLe α u w := by sorry

@[instance_reducible]
def fencePartialOrder (α : List ℕ) : PartialOrder (Fin (α.sum + 1)) where
  le := fenceLe α
  lt u v := fenceLe α u v ∧ ¬ fenceLe α v u
  le_refl := fenceLe_refl α
  le_trans _ _ _ := fenceLe_trans α
  le_antisymm _ _ := fenceLe_antisymm α
  lt_iff_le_not_ge _ _ := Iff.rfl

def fencePoset (α : List ℕ) : FinPoset (Fin (α.sum + 1)) where
  order := fencePartialOrder α
  decLe := instDecidableFenceLe α
  decLt u v :=
    letI := instDecidableFenceLe α u v
    letI := instDecidableFenceLe α v u
    inferInstanceAs (Decidable (fenceLe α u v ∧ ¬ fenceLe α v u))

def fenceCoverEdge (α : List ℕ) (u v : Fin (α.sum + 1)) : Prop :=
  (v.val = u.val + 1 ∧ fenceEdgeUp α u.val = true) ∨
  (u.val = v.val + 1 ∧ fenceEdgeUp α v.val = false)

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
instance : Membership V (OrderIdeal P) := ⟨fun I x => x ∈ I.carrier⟩
instance [DecidableEq V] (I : OrderIdeal P) (x : V) : Decidable (x ∈ I) :=
  inferInstanceAs (Decidable (x ∈ I.carrier))
instance [DecidableEq V] : DecidableEq (OrderIdeal P) := fun I J =>
  if h : I.carrier = J.carrier then
    isTrue (OrderIdeal.ext h)
  else
    isFalse (fun heq => h (congrArg OrderIdeal.carrier heq))
def rank (I : OrderIdeal P) : ℕ := I.carrier.card
instance instFintype [Fintype V] [DecidableEq V] : Fintype (OrderIdeal P) :=
  Fintype.ofEquiv
    { s : Finset V // ∀ x : V, ∀ y : V, y ∈ s → P.le x y → x ∈ s }
    { toFun := fun ⟨s, hs⟩ => ⟨s, fun _ _ hy hxy => hs _ _ hy hxy⟩
      invFun := fun I => ⟨I.carrier, fun _ _ hy hxy => I.isLower hy hxy⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
end OrderIdeal

def Covers {V : Type*} (P : FinPoset V) (I J : OrderIdeal P) : Prop :=
  I.carrier ⊆ J.carrier ∧ J.rank = I.rank + 1

instance instDecidableCovers {V : Type*} [DecidableEq V] (P : FinPoset V) (I J : OrderIdeal P) :
    Decidable (Covers P I J) :=
  inferInstanceAs (Decidable (I.carrier ⊆ J.carrier ∧ J.rank = I.rank + 1))

def rankCount {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun I : OrderIdeal P => I.rank = r)).card

def HasSymmetricRanks {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) : Prop :=
  ∀ r : ℕ, r ≤ Fintype.card V → rankCount P r = rankCount P (Fintype.card V - r)

def IsAdjacentRel {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ IsAdjacentRel R (b :: rest)

structure SaturatedChain {V : Type*} (P : FinPoset V) where
  elems : List (OrderIdeal P)
  nonempty : elems ≠ []
  isChain : IsAdjacentRel (Covers P) elems

namespace SaturatedChain
variable {V : Type*} {P : FinPoset V}
def bot (c : SaturatedChain P) : OrderIdeal P := c.elems.head c.nonempty
def top (c : SaturatedChain P) : OrderIdeal P := c.elems.getLast c.nonempty
def botRank (c : SaturatedChain P) : ℕ := c.bot.rank
def topRank (c : SaturatedChain P) : ℕ := c.top.rank
end SaturatedChain

structure ChainDecomp {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) where
  chains : List (SaturatedChain P)
  pairwise_disjoint : chains.Pairwise (fun c₁ c₂ => ∀ I : OrderIdeal P, I ∈ c₁.elems → I ∉ c₂.elems)
  covers_all : ∀ I : OrderIdeal P, ∃ c ∈ chains, I ∈ c.elems

section ChainDecompPredicates
variable {V : Type*} [Fintype V] [DecidableEq V] {P : FinPoset V}

def IsSCD (cd : ChainDecomp P) : Prop :=
  ∀ c ∈ cd.chains, c.botRank + c.topRank = Fintype.card V

def IsBCD (cd : ChainDecomp P) : Prop :=
  ∀ c ∈ cd.chains,
    c.botRank + c.topRank = Fintype.card V ∨
    c.botRank + c.topRank + 1 = Fintype.card V

def IsTCD (cd : ChainDecomp P) : Prop :=
  ∀ c ∈ cd.chains,
    c.botRank + c.topRank = Fintype.card V ∨
    c.botRank + c.topRank = Fintype.card V + 1

def IsNestedPair (c₁ c₂ : SaturatedChain P) : Prop :=
  (c₁.botRank ≤ c₂.botRank ∧ c₂.topRank ≤ c₁.topRank) ∨
  (c₂.botRank ≤ c₁.botRank ∧ c₁.topRank ≤ c₂.topRank)

def IsNCD (cd : ChainDecomp P) : Prop :=
  ∀ c₁ ∈ cd.chains, ∀ c₂ ∈ cd.chains, IsNestedPair c₁ c₂

end ChainDecompPredicates

def IsLinearExtension {n : ℕ} (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) : Prop :=
  ∀ x y : Fin n, P.le x y → L x ≤ L y

instance instDecidableIsLinearExtension {n : ℕ} (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    Decidable (IsLinearExtension P L) :=
  inferInstanceAs (Decidable (∀ x y : Fin n, P.le x y → L x ≤ L y))

/-! ## Lexicographic Orderings (Mode 1 & Mode 2) and Greedy LCD -/

inductive LexMode where
  | mode1
  | mode2
  deriving DecidableEq

def listLexLT {α : Type*} [LT α] : List α → List α → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLexLT as bs)

def incLabelSeq {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n)) : List (Fin n) :=
  (s.image L).sort (· ≤ ·)

def zeroOneWord {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n)) : List Bool :=
  List.ofFn (fun p : Fin n => decide (L.symm p ∈ s))

def lexIncLT {n : ℕ} (L : Fin n ≃ Fin n) (s t : Finset (Fin n)) : Prop :=
  listLexLT (incLabelSeq L s) (incLabelSeq L t)

def lexWordLT {n : ℕ} (L : Fin n ≃ Fin n) (s t : Finset (Fin n)) : Prop :=
  listLexLT (zeroOneWord L s) (zeroOneWord L t)

def lexLT {n : ℕ} {P : FinPoset (Fin n)} (mode : LexMode) (L : Fin n ≃ Fin n)
    (I J : OrderIdeal P) : Prop :=
  match mode with
  | .mode1 => lexIncLT L I.carrier J.carrier
  | .mode2 => lexWordLT L I.carrier J.carrier

def lexKey {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n)) : ℕ :=
  ∑ x ∈ s, 2 ^ (n - 1 - (L x).val)

def modeKey {n : ℕ} (mode : LexMode) (L : Fin n ≃ Fin n) (s : Finset (Fin n)) : ℕ :=
  match mode with
  | .mode1 => 2 ^ n - 1 - lexKey L s
  | .mode2 => lexKey L s

section GreedyLCD
variable {n : ℕ} {P : FinPoset (Fin n)}

noncomputable def pickLexMin (mode : LexMode) (L : Fin n ≃ Fin n)
    (S : Finset (OrderIdeal P)) (hS : S.Nonempty) : OrderIdeal P :=
  Classical.choose (Finset.exists_min_image S (fun I => modeKey mode L I.carrier) hS)

theorem pickLexMin_mem (mode : LexMode) (L : Fin n ≃ Fin n)
    (S : Finset (OrderIdeal P)) (hS : S.Nonempty) :
    pickLexMin mode L S hS ∈ S := by sorry

noncomputable def extendChainFuel (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    ℕ → OrderIdeal P → Finset (OrderIdeal P) → List (OrderIdeal P) × Finset (OrderIdeal P)
  | 0, cur, left => ([cur], left)
  | fuel + 1, cur, left =>
    let ups := left.filter (fun J => Covers P cur J)
    if h : ups.Nonempty then
      let nxt := pickLexMin mode L ups h
      let res := extendChainFuel mode P L fuel nxt (left.erase nxt)
      (cur :: res.1, res.2)
    else
      ([cur], left)

noncomputable def extendChain (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (cur : OrderIdeal P) (left : Finset (OrderIdeal P)) :
    List (OrderIdeal P) × Finset (OrderIdeal P) :=
  extendChainFuel mode P L left.card cur left

attribute [irreducible] extendChain

theorem extendChain_spec (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (cur : OrderIdeal P) (left : Finset (OrderIdeal P)) (hcur : cur ∉ left) :
    let res := extendChain mode P L cur left
    res.1 ≠ [] ∧
    res.1.head? = some cur ∧
    IsAdjacentRel (Covers P) res.1 ∧
    res.2 ⊆ left ∧
    (∀ I, I ∈ res.1 → I ∉ res.2) ∧
    (∀ I, I = cur ∨ I ∈ left ↔ I ∈ res.1 ∨ I ∈ res.2) := by sorry

def minRank {V : Type*} {P : FinPoset V} (left : Finset (OrderIdeal P)) (h : left.Nonempty) : ℕ :=
  (left.image OrderIdeal.rank).min' (h.image OrderIdeal.rank)

theorem exists_mem_minRank {V : Type*} {P : FinPoset V} (left : Finset (OrderIdeal P))
    (h : left.Nonempty) :
    (left.filter (fun I => I.rank = minRank left h)).Nonempty := by sorry

noncomputable def lcdAuxFuel (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    ℕ → Finset (OrderIdeal P) → List (SaturatedChain P)
  | 0, _ => []
  | fuel + 1, left =>
    if h : left.Nonempty then
      let r := minRank left h
      let cands := left.filter (fun I => I.rank = r)
      let hcands : cands.Nonempty := exists_mem_minRank left h
      let start := pickLexMin mode L cands hcands
      let res := extendChain mode P L start (left.erase start)
      let ch : SaturatedChain P :=
        ⟨res.1,
         (extendChain_spec mode P L start (left.erase start) (Finset.notMem_erase start left)).1,
         (extendChain_spec mode P L start (left.erase start) (Finset.notMem_erase start left)).2.2.1⟩
      ch :: lcdAuxFuel mode P L fuel res.2
    else
      []

noncomputable def lcdAux (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (left : Finset (OrderIdeal P)) : List (SaturatedChain P) :=
  lcdAuxFuel mode P L left.card left

attribute [irreducible] lcdAux

theorem lcdAux_spec (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (left : Finset (OrderIdeal P)) :
    let cs := lcdAux mode P L left
    cs.Pairwise (fun c₁ c₂ => ∀ I : OrderIdeal P, I ∈ c₁.elems → I ∉ c₂.elems) ∧
    (∀ I : OrderIdeal P, I ∈ left ↔ ∃ c ∈ cs, I ∈ c.elems) := by sorry

noncomputable def lcd (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    ChainDecomp P where
  chains := lcdAux mode P L Finset.univ
  pairwise_disjoint := (lcdAux_spec mode P L Finset.univ).1
  covers_all I := ((lcdAux_spec mode P L Finset.univ).2 I).mp (Finset.mem_univ I)

end GreedyLCD

/-! ## Theorem 1.2 Interlacing Targets and Composition Generators -/

namespace MaxLeanKernel

inductive CDGoal where
  | scd
  | bcd
  | tcd
  deriving DecidableEq

@[inline] def flipBT : CDGoal → CDGoal
  | .scd => .scd
  | .bcd => .tcd
  | .tcd => .bcd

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

def kTheorem12Goal (α : List Nat) : CDGoal :=
  kTheorem12GoalAux α.length α

def kCompsAux : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => [[]]
  | fuel + 1, m + 1 =>
    (List.range (m + 1)).flatMap fun j =>
      let part := j + 1
      (kCompsAux fuel (m + 1 - part)).map (part :: ·)

def kComps (m : Nat) : List (List Nat) :=
  kCompsAux m m

end MaxLeanKernel

open MaxLeanKernel

def SatisfiesGoal {V : Type*} [Fintype V] [DecidableEq V] {P : FinPoset V}
    (g : CDGoal) (cd : ChainDecomp P) : Prop :=
  CDGoal.casesOn g (IsSCD cd) (IsBCD cd) (IsTCD cd)

def HasBottomInterlacingRanks {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) : Prop :=
  let n := Fintype.card V
  (∀ k : ℕ, 2 * k < n → rankCount P (n - k) ≤ rankCount P k) ∧
  (∀ k : ℕ, 2 * k + 1 < n → rankCount P k ≤ rankCount P (n - 1 - k))

def HasTopInterlacingRanks {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) : Prop :=
  let n := Fintype.card V
  (∀ k : ℕ, 2 * k < n → rankCount P k ≤ rankCount P (n - k)) ∧
  (∀ k : ℕ, 2 * k + 1 < n → rankCount P (n - k) ≤ rankCount P (k + 1))

def HasGoalInterlacing {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) (g : CDGoal) : Prop :=
  CDGoal.casesOn g (HasSymmetricRanks P) (HasBottomInterlacingRanks P) (HasTopInterlacingRanks P)

/-! ## Named Fence Posets, Explicit Labelings, and Census Lists -/

def headAlpha : List ℕ := [2, 1, 1, 1, 1, 1, 2]
abbrev headFence : FinPoset (Fin 10) := fencePoset headAlpha
def headRankSeq : List ℕ := [1, 4, 8, 13, 17, 19, 17, 13, 8, 4, 1]

def mkEquivFromLists {n : ℕ} (fwd inv : List (Fin n))
    (hl : (List.finRange n).all (fun e => decide (inv.getD (fwd.getD e.val e).val (fwd.getD e.val e) = e)) = true)
    (hr : (List.finRange n).all (fun i => decide (fwd.getD (inv.getD i.val i).val (inv.getD i.val i) = i)) = true) :
    Fin n ≃ Fin n where
  toFun e := fwd.getD e.val e
  invFun i := inv.getD i.val i
  left_inv e := decide_eq_true_eq.mp (List.all_eq_true.mp hl e (List.mem_finRange e))
  right_inv i := decide_eq_true_eq.mp (List.all_eq_true.mp hr i (List.mem_finRange i))

def headWitnessLabeling : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists
    [(0 : Fin 10), 1, 2, 6, 3, 9, 4, 5, 7, 8]
    [(0 : Fin 10), 1, 2, 4, 6, 7, 3, 8, 9, 5]
    rfl rfl

def headFirstExt : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists
    [(0 : Fin 10), 1, 3, 2, 5, 4, 7, 6, 8, 9]
    [(0 : Fin 10), 1, 3, 2, 5, 4, 7, 6, 8, 9]
    rfl rfl

def headBestExt : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists
    [(0 : Fin 10), 1, 3, 2, 7, 5, 6, 4, 8, 9]
    [(0 : Fin 10), 1, 3, 2, 7, 5, 6, 4, 8, 9]
    rfl rfl

def f3223Alpha : List ℕ := [3, 2, 2, 3]
abbrev f3223Fence : FinPoset (Fin 11) := fencePoset f3223Alpha

def f3223Mode2Labeling : Fin 11 ≃ Fin 11 :=
  mkEquivFromLists
    [(0 : Fin 11), 1, 2, 6, 5, 3, 8, 10, 9, 7, 4]
    [(0 : Fin 11), 1, 2, 5, 10, 4, 3, 9, 6, 8, 7]
    rfl rfl

def f3223R3Labeling : Fin 11 ≃ Fin 11 :=
  mkEquivFromLists
    [(0 : Fin 11), 1, 2, 3, 8, 4, 10, 5, 9, 6, 7]
    [(0 : Fin 11), 1, 2, 3, 5, 7, 9, 10, 4, 8, 6]
    rfl rfl

def f111Alpha : List ℕ := [1, 1, 1]
abbrev f111Fence : FinPoset (Fin 4) := fencePoset f111Alpha
def f241Alpha : List ℕ := [2, 4, 1]
abbrev f241Fence : FinPoset (Fin 8) := fencePoset f241Alpha

def esExt241 : Fin 8 ≃ Fin 8 :=
  mkEquivFromLists
    [(5 : Fin 8), 6, 7, 4, 3, 2, 0, 1]
    [(6 : Fin 8), 7, 5, 4, 3, 0, 1, 2]
    rfl rfl

def f311113Alpha : List ℕ := [3, 1, 1, 1, 1, 3]
abbrev f311113Fence : FinPoset (Fin 11) := fencePoset f311113Alpha

def allCompsN2_10 : List (List ℕ) :=
  ((List.range 9).map (· + 1)).flatMap kComps

def mode2FailsN10 : List (List ℕ) :=
  [ [1, 2, 1, 2, 1], [1, 2, 1, 3, 1], [1, 3, 1, 2, 1], [1, 2, 1, 4, 1], [1, 4, 1, 2, 1],
    [1, 3, 1, 3, 1], [1, 2, 3, 2, 1], [2, 2, 1, 2, 2], [1, 1, 1, 3, 1, 1, 1],
    [1, 1, 1, 2, 1, 2, 1], [1, 2, 1, 2, 1, 1, 1], [1, 2, 1, 1, 1, 2, 1], [2, 1, 1, 1, 1, 1, 2] ]

def mode1FailsN11 : List (List ℕ) :=
  [ [1, 1, 1, 1, 1, 2, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1, 1, 1], [1, 1, 1, 2, 2, 2, 1],
    [1, 1, 2, 1, 1, 1, 1, 1, 1], [1, 1, 2, 3, 1, 1, 1], [1, 1, 3, 3, 2],
    [1, 2, 1, 1, 1, 1, 2, 1], [1, 2, 1, 1, 2, 2, 1], [1, 2, 1, 3, 1, 1, 1],
    [1, 2, 2, 1, 1, 2, 1], [1, 2, 2, 2, 1, 1, 1], [3, 1, 1, 1, 1, 3], [3, 2, 2, 3] ]

def mode2FailsN11 : List (List ℕ) :=
  [ [1, 1, 1, 2, 1, 1, 1, 1, 1], [1, 1, 1, 2, 1, 3, 1], [1, 1, 1, 2, 3, 1, 1],
    [1, 1, 1, 3, 1, 2, 1], [1, 1, 1, 3, 2, 1, 1], [1, 1, 1, 4, 1, 1, 1],
    [1, 2, 1, 1, 1, 3, 1], [1, 2, 1, 1, 2, 2, 1], [1, 2, 1, 2, 1, 1, 2],
    [1, 2, 1, 2, 1, 2, 1], [1, 2, 1, 3, 1, 1, 1], [1, 2, 1, 5, 1],
    [1, 2, 2, 1, 1, 2, 1], [1, 2, 3, 1, 1, 1, 1], [1, 2, 3, 3, 1],
    [1, 2, 4, 2, 1], [1, 3, 1, 1, 1, 2, 1], [1, 3, 1, 2, 1, 1, 1],
    [1, 3, 1, 4, 1], [1, 3, 3, 2, 1], [1, 4, 1, 3, 1], [1, 5, 1, 2, 1],
    [2, 1, 1, 2, 1, 1, 2], [2, 2, 1, 1, 1, 1, 2], [2, 2, 1, 2, 1, 1, 1],
    [2, 2, 1, 3, 2], [2, 3, 1, 2, 2] ]

def headOffCenterCount (cd : ChainDecomp headFence) : ℕ :=
  (cd.chains.filter fun c => decide (c.botRank + c.topRank ≠ 10)).length

def headFirstOffIs18 (cd : ChainDecomp headFence) : Bool :=
  match cd.chains.find? (fun c => decide (c.botRank + c.topRank ≠ 10)) with
  | some c => decide (c.botRank = 1 ∧ c.topRank = 8)
  | none => false

def headOffHistExpected : List ℕ :=
  [0, 0, 22, 20, 102, 133, 349, 446, 767, 1027, 1428, 1702, 1925, 2049, 2004, 1714, 1247, 824, 436, 193, 55, 7, 1]

def headChainHistExpected : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1098, 3472, 5160, 3961, 1957, 687, 110, 6]

/-! ## Compared Theorems: Headline Results, Census, Diagnostics, and Structural Lemmas -/

theorem headFence_refutation_mode1 (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    ¬ IsSCD (lcd .mode1 headFence L) ∧ ¬ IsBCD (lcd .mode1 headFence L) ∧
    ¬ IsTCD (lcd .mode1 headFence L) ∧ ¬ IsNCD (lcd .mode1 headFence L) := by sorry

theorem headFence_refutation_mode2 (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    ¬ IsSCD (lcd .mode2 headFence L) ∧ ¬ IsBCD (lcd .mode2 headFence L) ∧
    ¬ IsTCD (lcd .mode2 headFence L) ∧ ¬ IsNCD (lcd .mode2 headFence L) := by sorry

theorem headWitness_not_linearExtension :
    ¬ IsLinearExtension headFence headWitnessLabeling := by sorry

theorem headWitness_mode1_scd_ncd :
    IsSCD (lcd .mode1 headFence headWitnessLabeling) ∧
    IsNCD (lcd .mode1 headFence headWitnessLabeling) ∧
    (lcd .mode1 headFence headWitnessLabeling).chains.length = 19 := by sorry

theorem exists_bcd_and_ncd_F_a22d (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    ∃ cd : ChainDecomp (fencePoset [a, 2, 2, d]), IsBCD cd ∧ IsNCD cd := by sorry

theorem exists_bcd_and_ncd_F_k22k (k : ℕ) (hk : 1 ≤ k) :
    ∃ cd : ChainDecomp (fencePoset [k, 2, 2, k]), IsBCD cd ∧ IsNCD cd := by sorry

theorem exists_bcd_F_a22d_ge2 (a d : ℕ) (ha : 2 ≤ a) (hd : 2 ≤ d) :
    ∃ cd : ChainDecomp (fencePoset [a, 2, 2, d]), IsBCD cd ∧ IsNCD cd := by sorry

theorem exists_bcd_F_a221 (a : ℕ) (ha : 2 ≤ a) :
    ∃ cd : ChainDecomp (fencePoset [a, 2, 2, 1]), IsBCD cd ∧ IsNCD cd := by sorry

theorem exists_bcd_F_1221 :
    ∃ cd : ChainDecomp (fencePoset [1, 2, 2, 1]), IsBCD cd ∧ IsNCD cd := by sorry

theorem card_orderIdeal_F_a22d (a d : ℕ) :
    Fintype.card (OrderIdeal (fencePoset [a, 2, 2, d])) = 5 * a * d + 7 * a + 7 * d + 10 := by sorry

theorem card_orderIdeal_F_k22k (k : ℕ) :
    Fintype.card (OrderIdeal (fencePoset [k, 2, 2, k])) = 5 * k ^ 2 + 14 * k + 10 := by sorry

theorem lexIncLT_iff_lexWordLT_rev_of_card_eq {n : ℕ} (L : Fin n ≃ Fin n)
    {s t : Finset (Fin n)} (hcard : s.card = t.card) :
    lexIncLT L s t ↔ lexWordLT L t s := by sorry

section SymmetricRankCollapse
variable {V : Type*} [Fintype V] [DecidableEq V] {P : FinPoset V}

theorem isBCD_iff_isSCD_of_symmetric_ranks (hsym : HasSymmetricRanks P) (cd : ChainDecomp P) :
    IsBCD cd ↔ IsSCD cd := by sorry

theorem isTCD_iff_isSCD_of_symmetric_ranks (hsym : HasSymmetricRanks P) (cd : ChainDecomp P) :
    IsTCD cd ↔ IsSCD cd := by sorry

theorem isNCD_iff_isSCD_of_symmetric_peak (hsym : HasSymmetricRanks P) (m : ℕ)
    (h2m : 2 * m = Fintype.card V)
    (hpeak : ∀ r ≤ Fintype.card V, r ≠ m → rankCount P r < rankCount P m)
    (cd : ChainDecomp P) :
    IsNCD cd ↔ IsSCD cd := by sorry

end SymmetricRankCollapse

theorem f3223_refutation_mode1 (L : Fin 11 ≃ Fin 11) (hL : IsLinearExtension f3223Fence L) :
    ¬ IsBCD (lcd .mode1 f3223Fence L) := by sorry

theorem f3223_mode2_bcd_count :
    (by
      classical
      exact Fintype.card { L : Fin 11 ≃ Fin 11 //
        IsLinearExtension f3223Fence L ∧ IsBCD (lcd .mode2 f3223Fence L) }) = 598 := by sorry

theorem f3223Mode2_isLinearExtension :
    IsLinearExtension f3223Fence f3223Mode2Labeling := by sorry

theorem f3223Mode2_bcd_ncd :
    IsBCD (lcd .mode2 f3223Fence f3223Mode2Labeling) ∧
    IsNCD (lcd .mode2 f3223Fence f3223Mode2Labeling) ∧
    (lcd .mode2 f3223Fence f3223Mode2Labeling).chains.length = 16 := by sorry

theorem f3223R3_not_linearExtension :
    ¬ IsLinearExtension f3223Fence f3223R3Labeling := by sorry

theorem f3223R3_mode1_bcd_ncd :
    IsBCD (lcd .mode1 f3223Fence f3223R3Labeling) ∧
    IsNCD (lcd .mode1 f3223Fence f3223R3Labeling) ∧
    (lcd .mode1 f3223Fence f3223R3Labeling).chains.length = 16 := by sorry

theorem card_orderIdeal_f3223 : Fintype.card (OrderIdeal f3223Fence) = 97 := by sorry

theorem rankCount_f3223 (r : ℕ) (hr : r ≤ 11) :
    rankCount f3223Fence r = ([1, 3, 7, 12, 15, 16, 15, 12, 8, 5, 2, 1] : List ℕ).getD r 0 := by sorry

theorem card_linearExtension_f3223 :
    Fintype.card { L : Fin 11 ≃ Fin 11 // IsLinearExtension f3223Fence L } = 12000 := by sorry

theorem paper_prop_f3223_sep :
    Fintype.card (OrderIdeal f3223Fence) = 97 ∧
    Fintype.card { L : Fin 11 ≃ Fin 11 // IsLinearExtension f3223Fence L } = 12000 ∧
    (∀ L : Fin 11 ≃ Fin 11, IsLinearExtension f3223Fence L → ¬ IsBCD (lcd .mode1 f3223Fence L)) ∧
    ((by
      classical
      exact Fintype.card { L : Fin 11 ≃ Fin 11 //
        IsLinearExtension f3223Fence L ∧ IsBCD (lcd .mode2 f3223Fence L) }) = 598) ∧
    IsLinearExtension f3223Fence f3223Mode2Labeling ∧
    IsBCD (lcd .mode2 f3223Fence f3223Mode2Labeling) ∧
    IsNCD (lcd .mode2 f3223Fence f3223Mode2Labeling) ∧
    (lcd .mode2 f3223Fence f3223Mode2Labeling).chains.length = 16 := by sorry

theorem census_counts_n2_10 :
    allCompsN2_10.length = 511 ∧
    mode2FailsN10.length = 13 ∧
    (mode2FailsN10.filter fun α => decide (α.sum + 1 ≤ 7)).length = 0 ∧
    (mode2FailsN10.filter fun α => decide (α.sum + 1 = 8)).length = 1 ∧
    (mode2FailsN10.filter fun α => decide (α.sum + 1 = 9)).length = 2 ∧
    (mode2FailsN10.filter fun α => decide (α.sum + 1 = 10)).length = 10 := by sorry

theorem card_orderIdeal_f12121 : Fintype.card (OrderIdeal (fencePoset [1, 2, 1, 2, 1])) = 45 := by sorry

theorem census_mode1_n2_10 (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a)
    (hge : 1 ≤ α.sum) (hle : α.sum ≤ 9) :
    (∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L)) ↔
    α ≠ [2, 1, 1, 1, 1, 1, 2] := by sorry

theorem census_mode2_n2_10 (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a)
    (hge : 1 ≤ α.sum) (hle : α.sum ≤ 9) :
    (∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L)) ↔
    α ∉ mode2FailsN10 := by sorry

theorem m2f01_refutation_mode2 (L : Fin 8 ≃ Fin 8)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 2, 1]) L) := by sorry
theorem m2f02_refutation_mode2 (L : Fin 9 ≃ Fin 9)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 3, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 3, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 3, 1]) L) := by sorry
theorem m2f03_refutation_mode2 (L : Fin 9 ≃ Fin 9)
    (hL : IsLinearExtension (fencePoset [1, 3, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 3, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 3, 1, 2, 1]) L) := by sorry
theorem m2f04_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 4, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 4, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 4, 1]) L) := by sorry
theorem m2f05_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 4, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 4, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 4, 1, 2, 1]) L) := by sorry
theorem m2f06_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 3, 1, 3, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 3, 1, 3, 1]) (lcd .mode2 (fencePoset [1, 3, 1, 3, 1]) L) := by sorry
theorem m2f07_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 2, 3, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 3, 2, 1]) (lcd .mode2 (fencePoset [1, 2, 3, 2, 1]) L) := by sorry
theorem m2f08_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [2, 2, 1, 2, 2]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [2, 2, 1, 2, 2]) (lcd .mode2 (fencePoset [2, 2, 1, 2, 2]) L) := by sorry
theorem m2f09_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 1, 1, 3, 1, 1, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 1, 1, 3, 1, 1, 1]) (lcd .mode2 (fencePoset [1, 1, 1, 3, 1, 1, 1]) L) := by sorry
theorem m2f10_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 1, 1, 2, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 1, 1, 2, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 1, 1, 2, 1, 2, 1]) L) := by sorry
theorem m2f11_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 2, 1, 1, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 2, 1, 1, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 2, 1, 1, 1]) L) := by sorry
theorem m2f12_refutation_mode2 (L : Fin 10 ≃ Fin 10)
    (hL : IsLinearExtension (fencePoset [1, 2, 1, 1, 1, 2, 1]) L) :
    ¬ SatisfiesGoal (kTheorem12Goal [1, 2, 1, 1, 1, 2, 1]) (lcd .mode2 (fencePoset [1, 2, 1, 1, 1, 2, 1]) L) := by sorry

theorem headFence_mode1_diagnostics :
    (∀ j < 23,
      (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
        headOffCenterCount (lcd .mode1 headFence L.1) = j).card =
      headOffHistExpected.getD j 0) ∧
    (∀ j < 27,
      (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
        (lcd .mode1 headFence L.1).chains.length = j).card =
      headChainHistExpected.getD j 0) ∧
    (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
      headFirstOffIs18 (lcd .mode1 headFence L.1) = true).card = 7484 := by sorry

theorem headFence_mode1_at_least_two_off_center :
    (∀ L : Fin 10 ≃ Fin 10, IsLinearExtension headFence L →
      2 ≤ headOffCenterCount (lcd .mode1 headFence L)) ∧
    (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
      headOffCenterCount (lcd .mode1 headFence L.1) = 2).card = 22 := by sorry

theorem census_counts_n11 :
    (kComps 10).length = 512 ∧
    mode1FailsN11.length = 13 ∧
    mode2FailsN11.length = 27 := by sorry

theorem census_mode1_n11_passing (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a) (hsum : α.sum = 10)
    (hnot : α ∉ mode1FailsN11) :
    ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L) := by sorry

theorem census_mode2_n11_passing (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a) (hsum : α.sum = 10)
    (hnot : α ∉ mode2FailsN11) :
    ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L) := by sorry

theorem card_orderIdeal_f311113 : Fintype.card (OrderIdeal f311113Fence) = 106 := by sorry

theorem card_linearExtension_f311113 :
    Fintype.card { L : Fin 11 ≃ Fin 11 // IsLinearExtension f311113Fence L } = 19392 := by sorry

theorem f311113_refutation_mode1 (L : Fin 11 ≃ Fin 11) (hL : IsLinearExtension f311113Fence L) :
    ¬ IsBCD (lcd .mode1 f311113Fence L) := by sorry

theorem paper_prop_census_n10_diag :
    (allCompsN2_10.length = 511 ∧
     mode2FailsN10.length = 13 ∧
     (mode2FailsN10.filter fun α => decide (α.sum + 1 ≤ 7)).length = 0 ∧
     (mode2FailsN10.filter fun α => decide (α.sum + 1 = 8)).length = 1 ∧
     (mode2FailsN10.filter fun α => decide (α.sum + 1 = 9)).length = 2 ∧
     (mode2FailsN10.filter fun α => decide (α.sum + 1 = 10)).length = 10) ∧
    Fintype.card (OrderIdeal (fencePoset [1, 2, 1, 2, 1])) = 45 ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → 1 ≤ α.sum → α.sum ≤ 9 →
      ((∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L)) ↔
      α ≠ [2, 1, 1, 1, 1, 1, 2])) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → 1 ≤ α.sum → α.sum ≤ 9 →
      ((∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L)) ↔
      α ∉ mode2FailsN10)) ∧
    ((∀ L : Fin 10 ≃ Fin 10, IsLinearExtension headFence L →
        2 ≤ headOffCenterCount (lcd .mode1 headFence L)) ∧
     (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
        headOffCenterCount (lcd .mode1 headFence L.1) = 2).card = 22) ∧
    ((∀ j < 23,
        (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
          headOffCenterCount (lcd .mode1 headFence L.1) = j).card =
        headOffHistExpected.getD j 0) ∧
     (∀ j < 27,
        (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
          (lcd .mode1 headFence L.1).chains.length = j).card =
        headChainHistExpected.getD j 0) ∧
     (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
        headFirstOffIs18 (lcd .mode1 headFence L.1) = true).card = 7484) ∧
    ((kComps 10).length = 512 ∧
     mode1FailsN11.length = 13 ∧
     mode2FailsN11.length = 27) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → α.sum = 10 → α ∉ mode1FailsN11 →
      ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L)) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → α.sum = 10 → α ∉ mode2FailsN11 →
      ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L)) ∧
    Fintype.card (OrderIdeal f311113Fence) = 106 ∧
    Fintype.card { L : Fin 11 ≃ Fin 11 // IsLinearExtension f311113Fence L } = 19392 ∧
    (∀ L : Fin 11 ≃ Fin 11, IsLinearExtension f311113Fence L → ¬ IsBCD (lcd .mode1 f311113Fence L)) := by sorry

theorem paper_prop_census_n11_partial :
    ((kComps 10).length = 512 ∧
     mode1FailsN11.length = 13 ∧
     mode2FailsN11.length = 27) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → α.sum = 10 → α ∉ mode1FailsN11 →
      ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode1 (fencePoset α) L)) ∧
    (∀ α : List ℕ, (∀ a ∈ α, 1 ≤ a) → α.sum = 10 → α ∉ mode2FailsN11 →
      ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
        IsLinearExtension (fencePoset α) L ∧
        SatisfiesGoal (kTheorem12Goal α) (lcd .mode2 (fencePoset α) L)) ∧
    (∀ L : Fin 11 ≃ Fin 11, IsLinearExtension f3223Fence L → ¬ IsBCD (lcd .mode1 f3223Fence L)) ∧
    (∀ L : Fin 11 ≃ Fin 11, IsLinearExtension f311113Fence L → ¬ IsBCD (lcd .mode1 f311113Fence L)) := by sorry

theorem card_orderIdeal_headFence : Fintype.card (OrderIdeal headFence) = 105 := by sorry

theorem rankCount_headFence (r : ℕ) (hr : r ≤ 10) :
    rankCount headFence r = headRankSeq[r]'(Nat.lt_succ_of_le hr) := by sorry

theorem hasSymmetricRanks_headFence : HasSymmetricRanks headFence := by sorry

theorem headFence_unique_peak (r : ℕ) (hr : r ≤ 10) (hne : r ≠ 5) :
    rankCount headFence r < rankCount headFence 5 := by sorry

theorem headFence_equiv_cd_classes (cd : ChainDecomp headFence) :
    (IsBCD cd ↔ IsSCD cd) ∧ (IsTCD cd ↔ IsSCD cd) ∧ (IsNCD cd ↔ IsSCD cd) := by sorry

theorem card_linearExtension_headFence :
    Fintype.card { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } = 16451 := by sorry

theorem card_orderIdeal_f111 : Fintype.card (OrderIdeal f111Fence) = 8 := by sorry

theorem rankCount_f111 (r : ℕ) (hr : r ≤ 4) :
    rankCount f111Fence r = ([1, 2, 2, 2, 1] : List ℕ).getD r 0 := by sorry

theorem hasSymmetricRanks_f111 : HasSymmetricRanks f111Fence := by sorry

theorem card_linearExtension_f111 :
    Fintype.card { L : Fin 4 ≃ Fin 4 // IsLinearExtension f111Fence L } = 5 := by sorry

theorem card_mode1_scd_f111 :
    (by
      classical
      exact Fintype.card { L : Fin 4 ≃ Fin 4 //
        IsLinearExtension f111Fence L ∧ IsSCD (lcd .mode1 f111Fence L) }) = 2 := by sorry

theorem card_mode2_scd_f111 :
    (by
      classical
      exact Fintype.card { L : Fin 4 ≃ Fin 4 //
        IsLinearExtension f111Fence L ∧ IsSCD (lcd .mode2 f111Fence L) }) = 4 := by sorry

theorem esExt241_isLinearExtension : IsLinearExtension f241Fence esExt241 := by sorry

theorem headFirstExt_isLinearExtension : IsLinearExtension headFence headFirstExt := by sorry

theorem headBestExt_isLinearExtension : IsLinearExtension headFence headBestExt := by sorry

theorem headFirstExt_mode1_summary :
    (lcd .mode1 headFence headFirstExt).chains.length = 19 ∧
    ((lcd .mode1 headFence headFirstExt).chains.filter fun c =>
      decide (c.botRank + c.topRank ≠ 10)).length = 4 := by sorry

theorem headBestExt_mode1_summary :
    let ivs := (lcd .mode1 headFence headBestExt).chains.map fun c => (c.botRank, c.topRank)
    ivs.length = 19 ∧
    (ivs.filter fun p => decide (p.1 + p.2 ≠ 10)).length = 2 ∧
    ivs[16]? = some (4, 5) ∧
    ivs[17]? = some (5, 6) ∧
    (∀ i < 16, match ivs[i]? with | some p => p.1 + p.2 = 10 | none => False) := by sorry

theorem theorem12_interlacing_n2_11 (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a)
    (hge : 1 ≤ α.sum) (hle : α.sum ≤ 10) :
    HasGoalInterlacing (fencePoset α) (kTheorem12Goal α) := by sorry

theorem fenceLe_iff_reflTransGen (α : List ℕ) (u v : Fin (α.sum + 1)) :
    (fencePoset α).le u v ↔ Relation.ReflTransGen (fenceCoverEdge α) u v := by sorry

theorem fence_isLower_iff_coverEdges (α : List ℕ) (s : Finset (Fin (α.sum + 1))) :
    (∀ ⦃x y : Fin (α.sum + 1)⦄, y ∈ s → (fencePoset α).le x y → x ∈ s) ↔
    (∀ u v : Fin (α.sum + 1), fenceCoverEdge α u v → v ∈ s → u ∈ s) := by sorry

theorem fence_isLower_iff_adj (α : List ℕ) (s : Finset (Fin (α.sum + 1))) :
    (∀ ⦃x y : Fin (α.sum + 1)⦄, y ∈ s → (fencePoset α).le x y → x ∈ s) ↔
    (∀ i : ℕ, (hi : i < α.sum) →
      if fenceEdgeUp α i then
        (⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (α.sum + 1)) ∈ s → (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (α.sum + 1)) ∈ s
      else
        (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (α.sum + 1)) ∈ s → (⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (α.sum + 1)) ∈ s) := by sorry

theorem covers_iff_exists_insert {V : Type*} [DecidableEq V] {P : FinPoset V}
    {I J : OrderIdeal P} :
    Covers P I J ↔ ∃ x : V, x ∉ I.carrier ∧ J.carrier = insert x I.carrier := by sorry

theorem lexWordLT_iff_lexKey_lt {n : ℕ} (L : Fin n ≃ Fin n) (s t : Finset (Fin n)) :
    lexWordLT L s t ↔ lexKey L s < lexKey L t := by sorry

theorem lexIncLT_iff_lexKey_gt_of_card_eq {n : ℕ} (L : Fin n ≃ Fin n)
    {s t : Finset (Fin n)} (hcard : s.card = t.card) :
    lexIncLT L s t ↔ lexKey L t < lexKey L s := by sorry

theorem lexIncLT_insert_iff {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n))
    {x₁ x₂ : Fin n} (hx₁ : x₁ ∉ s) (hx₂ : x₂ ∉ s) :
    lexIncLT L (insert x₁ s) (insert x₂ s) ↔ L x₁ < L x₂ := by sorry

theorem lexWordLT_insert_iff {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n))
    {x₁ x₂ : Fin n} (hx₁ : x₁ ∉ s) (hx₂ : x₂ ∉ s) :
    lexWordLT L (insert x₁ s) (insert x₂ s) ↔ L x₂ < L x₁ := by sorry

theorem lexLT_iff_modeKey_lt {n : ℕ} {P : FinPoset (Fin n)} (mode : LexMode)
    (L : Fin n ≃ Fin n) {I J : OrderIdeal P} (hrank : I.rank = J.rank) :
    lexLT mode L I J ↔ modeKey mode L I.carrier < modeKey mode L J.carrier := by sorry

theorem isLinearExtension_iff_lt {n : ℕ} (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    IsLinearExtension P L ↔ ∀ x y : Fin n, P.lt x y → L x < L y := by sorry

theorem isLinearExtension_fence_iff (α : List ℕ) (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) :
    IsLinearExtension (fencePoset α) L ↔
      ∀ i : ℕ, (hi : i < α.sum) →
        if fenceEdgeUp α i then
          L ⟨i, Nat.lt_succ_of_lt hi⟩ < L ⟨i + 1, Nat.succ_lt_succ hi⟩
        else
          L ⟨i + 1, Nat.succ_lt_succ hi⟩ < L ⟨i, Nat.lt_succ_of_lt hi⟩ := by sorry

end FenceLexCounterexample
