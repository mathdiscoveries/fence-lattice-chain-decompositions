/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn

import Mathlib.Tactic
import FenceLexCounterexample.PeelBCDAllAD -- serialize CI lake build RAM

/-!
# Lexicographic Chain Decompositions (`lcd`): Mode 1 (Elizalde–Sagan Printed) & Mode 2 (Genuine 0/1-Word)

Direct formalization of Elizalde–Sagan (arXiv:2201.03044, Section 4.3; *Ann. Comb.*,
DOI 10.1007/s00026-022-00600-8, Question 4.6) and McConville–Sagan–Smyth (arXiv:2008.13232,
Section 6) lexicographic chain decompositions, incorporating `docs/shadow/round20/R20-3/ERRATA.md`:

1. **Mode 1 (`LexMode.mode1`, Elizalde–Sagan printed reading):** subsets of `Fin n` are written as
   increasing sequences of their labels under `L : Fin n ≃ Fin n` (`incLabelSeq L s`) and compared
   lexicographically (`lexIncLT`).
2. **Mode 2 (`LexMode.mode2`, genuine 0/1-word reading):** subsets are written as length-`n` 0/1
   indicator words (`zeroOneWord L s`, with `false = 0 < true = 1`) in label order and compared
   lexicographically (`lexWordLT`).
3. **Exact integer-weight characterization (`lexKey` & `modeKey`):**
   - `lexWordLT_iff_lexKey_lt`: `lexWordLT L s t ↔ lexKey L s < lexKey L t` for all `s, t`.
   - `lexIncLT_iff_lexKey_gt_of_card_eq`: when `|s| = |t|`,
     `lexIncLT L s t ↔ lexKey L t < lexKey L s` (exact reverse of Mode 2 on equal-rank ideals).
   - `lexIncLT_insert_iff` & `lexWordLT_insert_iff`: for covers `I ∪ {x₁}` and `I ∪ {x₂}`,
     Mode 1 picks the smallest label `L x` and Mode 2 picks the largest label `L x`.
4. **Greedy LCD (`lcd mode P L : ChainDecomp P`):** unconditionally proved to partition `OrderIdeal P`
   into pairwise-disjoint saturated chains for every poset `P` on `Fin n`, every `mode`, and every
   labeling `L : Fin n ≃ Fin n`.
5. **Step-wise & early-exit lemmas** plus **poset-isomorphism equivariance** of `lcd`.
-/

@[expose] public section

namespace FenceLexCounterexample

open Finset

/-! ## Section 1: Lexicographic Comparison Orders (Mode 1 & Mode 2) -/

/-- Reading of "lexicographic" on subsets relative to a labeling `L : Fin n ≃ Fin n`:
- `mode1`: Elizalde–Sagan's printed reading (increasing label sequences compared lex);
- `mode2`: genuine 0/1 indicator word reading (`0 < 1`, reversing `mode1` on equal-size sets). -/
inductive LexMode where
  | mode1
  | mode2
  deriving DecidableEq

/-- Standard strict lexicographic order on lists over a type with `<`. -/
def listLexLT {α : Type*} [LT α] : List α → List α → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLexLT as bs)

instance instDecidableListLexLT {α : Type*} [DecidableEq α] [LT α] [DecidableLT α] :
    ∀ l₁ l₂ : List α, Decidable (listLexLT l₁ l₂)
  | [], [] => isFalse id
  | [], _ :: _ => isTrue trivial
  | _ :: _, [] => isFalse id
  | a :: as, b :: bs =>
    letI := instDecidableListLexLT as bs
    inferInstanceAs (Decidable (a < b ∨ (a = b ∧ listLexLT as bs)))

theorem listLexLT_irrefl {α : Type*} [Preorder α] :
    ∀ l : List α, ¬ listLexLT l l
  | [] => id
  | a :: as => by
    rintro (hlt | ⟨_, htail⟩)
    · exact lt_irrefl a hlt
    · exact listLexLT_irrefl as htail

theorem listLexLT_asymm {α : Type*} [Preorder α] :
    ∀ {l₁ l₂ : List α}, listLexLT l₁ l₂ → ¬ listLexLT l₂ l₁
  | [], [], h => False.elim h
  | [], _ :: _, _ => id
  | _ :: _, [], h => False.elim h
  | a :: as, b :: bs, h1 => by
    rintro (hba | ⟨hba_eq, htail2⟩)
    · rcases h1 with hab | ⟨hab_eq, _⟩
      · exact lt_asymm hab hba
      · subst hab_eq; exact lt_irrefl a hba
    · subst hba_eq
      rcases h1 with hab | ⟨_, htail1⟩
      · exact lt_irrefl b hab
      · exact listLexLT_asymm htail1 htail2

theorem listLexLT_map {α β : Type*} [LT α] [LT β] {f : α → β}
    (hinj : Function.Injective f) (hmap : ∀ x y, f x < f y ↔ x < y) :
    ∀ l₁ l₂ : List α, listLexLT (l₁.map f) (l₂.map f) ↔ listLexLT l₁ l₂
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | a :: as, b :: bs => by
    simp only [List.map_cons, listLexLT, hmap, hinj.eq_iff, listLexLT_map hinj hmap]

/-- Increasing sequence of labels of elements in `s` under labeling `L : Fin n ≃ Fin n`. -/
def incLabelSeq {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n)) : List (Fin n) :=
  (s.image L).sort (· ≤ ·)

/-- Length-`n` 0/1 indicator word of `s` under labeling `L : Fin n ≃ Fin n`
(`false` = 0, `true` = 1; position `p` is `true` iff `L.symm p ∈ s`). -/
def zeroOneWord {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n)) : List Bool :=
  List.ofFn (fun p : Fin n => decide (L.symm p ∈ s))

/-- **Mode 1 (Elizalde–Sagan printed reading):** compare subsets as increasing label sequences. -/
def lexIncLT {n : ℕ} (L : Fin n ≃ Fin n) (s t : Finset (Fin n)) : Prop :=
  listLexLT (incLabelSeq L s) (incLabelSeq L t)

/-- **Mode 2 (genuine 0/1-word reading, per `ERRATA.md`):** compare 0/1 words with `0 < 1`. -/
def lexWordLT {n : ℕ} (L : Fin n ≃ Fin n) (s t : Finset (Fin n)) : Prop :=
  listLexLT (zeroOneWord L s) (zeroOneWord L t)

/-- Lexicographic comparison of order ideals under `mode` and labeling `L`. -/
def lexLT {n : ℕ} {P : FinPoset (Fin n)} (mode : LexMode) (L : Fin n ≃ Fin n)
    (I J : OrderIdeal P) : Prop :=
  match mode with
  | .mode1 => lexIncLT L I.carrier J.carrier
  | .mode2 => lexWordLT L I.carrier J.carrier

/-- MSB-first binary value of a `List Bool` (`false = 0`, `true = 1`). -/
def boolListVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + boolListVal bs

theorem boolListVal_lt_two_pow : ∀ xs : List Bool, boolListVal xs < 2 ^ xs.length
  | [] => by simp [boolListVal]
  | b :: bs => by
    have ih := boolListVal_lt_two_pow bs
    have hpow : 2 ^ (b :: bs).length = 2 ^ bs.length + 2 ^ bs.length := by
      simp only [List.length_cons, pow_succ]
      ring
    rw [hpow]
    cases b <;> simp only [boolListVal, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem listLexLT_bool_iff_val_lt :
    ∀ {xs ys : List Bool}, xs.length = ys.length →
      (listLexLT xs ys ↔ boolListVal xs < boolListVal ys)
  | [], [], _ => by simp [listLexLT, boolListVal]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := by simpa using h
    have has := boolListVal_lt_two_pow as
    have hbs := boolListVal_lt_two_pow bs
    cases a <;> cases b
    · simp only [listLexLT, lt_self_iff_false, false_or, true_and, boolListVal, Bool.false_eq_true,
        ↓reduceIte, zero_add]
      exact listLexLT_bool_iff_val_lt hlen
    · simp only [listLexLT, Bool.false_lt_true, true_or, boolListVal, Bool.false_eq_true,
        ↓reduceIte, zero_add, true_iff]
      rw [← hlen]
      omega
    · have hnot : ¬ (true < false) := by decide
      simp only [listLexLT, hnot, Bool.true_eq_false, false_and, or_self,
        boolListVal, ↓reduceIte, Bool.false_eq_true, zero_add, false_iff, not_lt]
      rw [hlen]
      omega
    · simp only [listLexLT, lt_self_iff_false, false_or, true_and, boolListVal, ↓reduceIte, hlen,
        Nat.add_lt_add_iff_left]
      exact listLexLT_bool_iff_val_lt hlen

/-- Integer binary key of a subset `s ⊆ Fin n` under labeling `L`:
`lexKey L s = ∑ x ∈ s, 2 ^ (n - 1 - L(x))`. -/
def lexKey {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n)) : ℕ :=
  ∑ x ∈ s, 2 ^ (n - 1 - (L x).val)

theorem boolListVal_ofFn :
    ∀ {n : ℕ} (f : Fin n → Bool),
      boolListVal (List.ofFn f) = ∑ p : Fin n, if f p then 2 ^ (n - 1 - p.val) else 0
  | 0, _ => by simp [boolListVal]
  | m + 1, f => by
    rw [List.ofFn_succ, boolListVal, List.length_ofFn, Fin.sum_univ_succ]
    have ih := boolListVal_ofFn (fun i : Fin m => f i.succ)
    rw [ih]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : m - 1 - i.val = m - (i.val + 1) := by omega
    rw [heq]

theorem boolListVal_zeroOneWord {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n)) :
    boolListVal (zeroOneWord L s) = lexKey L s := by
  unfold zeroOneWord lexKey
  rw [boolListVal_ofFn]
  have h1 : (∑ p : Fin n, if decide (L.symm p ∈ s) = true then 2 ^ (n - 1 - p.val) else 0) =
      ∑ p : Fin n, if L.symm p ∈ s then 2 ^ (n - 1 - p.val) else 0 := by
    refine Finset.sum_congr rfl fun p _ => by simp
  rw [h1]
  have h2 := Equiv.sum_comp L.symm (fun x : Fin n => if x ∈ s then 2 ^ (n - 1 - (L x).val) else 0)
  have h3 : (∑ p : Fin n, if L.symm p ∈ s then 2 ^ (n - 1 - p.val) else 0) =
      ∑ p : Fin n, if L.symm p ∈ s then 2 ^ (n - 1 - (L (L.symm p)).val) else 0 := by
    refine Finset.sum_congr rfl fun p _ => by simp
  rw [h3, h2, ← Finset.sum_filter]
  congr 1
  ext x
  simp

theorem lexKey_lt_two_pow {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n)) :
    lexKey L s < 2 ^ n := by
  rw [← boolListVal_zeroOneWord L s]
  simpa [zeroOneWord] using boolListVal_lt_two_pow (zeroOneWord L s)

/-- **Mode 2 Integer-Key Theorem:** for ALL subsets `s, t ⊆ Fin n`,
`lexWordLT L s t ↔ lexKey L s < lexKey L t`. -/
theorem lexWordLT_iff_lexKey_lt {n : ℕ} (L : Fin n ≃ Fin n) (s t : Finset (Fin n)) :
    lexWordLT L s t ↔ lexKey L s < lexKey L t := by
  unfold lexWordLT
  have hlen : (zeroOneWord L s).length = (zeroOneWord L t).length := by
    simp [zeroOneWord]
  rw [listLexLT_bool_iff_val_lt hlen, boolListVal_zeroOneWord, boolListVal_zeroOneWord]

theorem lexKey_injective {n : ℕ} (L : Fin n ≃ Fin n) :
    Function.Injective (lexKey L) := by
  intro s t hst
  have h1 : ¬ lexWordLT L s t := by rw [lexWordLT_iff_lexKey_lt]; omega
  have h2 : ¬ lexWordLT L t s := by rw [lexWordLT_iff_lexKey_lt]; omega
  have haux : ∀ {xs ys : List Bool}, xs.length = ys.length →
      ¬ listLexLT xs ys → ¬ listLexLT ys xs → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys hlen _ _
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons a as ih =>
      intro ys hlen h1' h2'
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
        cases a <;> cases b
        · congr 1
          exact ih (by simpa using hlen)
            (fun h => h1' (Or.inr ⟨rfl, h⟩)) (fun h => h2' (Or.inr ⟨rfl, h⟩))
        · exact absurd (Or.inl Bool.false_lt_true) h1'
        · exact absurd (Or.inl Bool.false_lt_true) h2'
        · congr 1
          exact ih (by simpa using hlen)
            (fun h => h1' (Or.inr ⟨rfl, h⟩)) (fun h => h2' (Or.inr ⟨rfl, h⟩))
  have hweq : zeroOneWord L s = zeroOneWord L t := haux (by simp [zeroOneWord]) h1 h2
  ext x
  have hget := congrArg (fun l => l[(L x).val]?) hweq
  simp only [zeroOneWord, List.getElem?_ofFn, (L x).isLt, ↓reduceDIte,
    Option.some.injEq, decide_eq_decide] at hget
  have heta : (⟨(L x).val, (L x).isLt⟩ : Fin n) = L x := Fin.eta (L x) (L x).isLt
  rw [heta, Equiv.symm_apply_apply] at hget
  exact hget

private theorem pairwise_lt_eq_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp (List.mem_cons_self ..)) List.not_mem_nil
  | a :: as, b :: bs, hp1, hp2, hmem => by
    rcases List.pairwise_cons.mp hp1 with ⟨ha_lt, has⟩
    rcases List.pairwise_cons.mp hp2 with ⟨hb_lt, hbs⟩
    have hab : a = b := by
      have ha2 : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
      have hb1 : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha2 with rfl | ha_bs
      · rfl
      · rcases List.mem_cons.mp hb1 with rfl | hb_as
        · rfl
        · exact absurd (ha_lt b hb_as) (lt_asymm (hb_lt a ha_bs))
    subst hab
    congr 1
    refine pairwise_lt_eq_of_mem_iff has hbs fun x => ?_
    have hx := hmem x
    simp only [List.mem_cons] at hx
    constructor
    · intro hxas
      have hne : x ≠ a := ne_of_gt (ha_lt x hxas)
      rcases hx.mp (Or.inr hxas) with rfl | hxbs
      · exact absurd rfl hne
      · exact hxbs
    · intro hxbs
      have hne : x ≠ a := ne_of_gt (hb_lt x hxbs)
      rcases hx.mpr (Or.inr hxbs) with rfl | hxas
      · exact absurd rfl hne
      · exact hxas

private theorem finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (A : Finset α) :
    (A.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (A.sort (· ≤ ·)).Pairwise (· ≤ ·) := A.pairwise_sort (· ≤ ·)
  have hnd : (A.sort (· ≤ ·)).Nodup := A.sort_nodup (· ≤ ·)
  have hne : (A.sort (· ≤ ·)).Pairwise (· ≠ ·) := hnd
  exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)

private def tailFinset {m : ℕ} (A : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => i.succ ∈ A)

private theorem mem_tailFinset {m : ℕ} {A : Finset (Fin (m + 1))} {i : Fin m} :
    i ∈ tailFinset A ↔ i.succ ∈ A := by
  simp [tailFinset]

private theorem sort_eq_zero_cons {m : ℕ} {A : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∈ A) :
    A.sort (· ≤ ·) = 0 :: ((tailFinset A).sort (· ≤ ·)).map Fin.succ := by
  refine pairwise_lt_eq_of_mem_iff (finset_sort_pairwise_lt A) ?_ ?_
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
      exact Fin.succ_pos i
    · rw [List.pairwise_map]
      exact (finset_sort_pairwise_lt (tailFinset A)).imp (fun h => Fin.succ_lt_succ_iff.mpr h)
  · intro x
    rw [Finset.mem_sort, List.mem_cons, List.mem_map]
    refine Fin.cases ?_ ?_ x
    · simp [h0]
    · intro i
      simp [Finset.mem_sort, mem_tailFinset]

private theorem sort_eq_map_succ {m : ℕ} {A : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∉ A) :
    A.sort (· ≤ ·) = ((tailFinset A).sort (· ≤ ·)).map Fin.succ := by
  refine pairwise_lt_eq_of_mem_iff (finset_sort_pairwise_lt A) ?_ ?_
  · rw [List.pairwise_map]
    exact (finset_sort_pairwise_lt (tailFinset A)).imp (fun h => Fin.succ_lt_succ_iff.mpr h)
  · intro x
    rw [Finset.mem_sort, List.mem_map]
    refine Fin.cases ?_ ?_ x
    · simp [h0]
    · intro i
      simp [Finset.mem_sort, mem_tailFinset]

private theorem finset_binSum_lt_two_pow {n : ℕ} (A : Finset (Fin n)) :
    (∑ p ∈ A, 2 ^ (n - 1 - p.val)) < 2 ^ n := by
  have h := lexKey_lt_two_pow (Equiv.refl (Fin n)) A
  simpa [lexKey] using h

private theorem finset_binSum_split {m : ℕ} (A : Finset (Fin (m + 1))) :
    (∑ p ∈ A, 2 ^ (m + 1 - 1 - p.val)) =
      (if (0 : Fin (m + 1)) ∈ A then 2 ^ m else 0) +
      ∑ i ∈ tailFinset A, 2 ^ (m - 1 - i.val) := by
  have h1 : (∑ p ∈ A, 2 ^ (m + 1 - 1 - p.val)) =
      ∑ p : Fin (m + 1), if p ∈ A then 2 ^ (m + 1 - 1 - p.val) else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext p; simp
  have h2 : (∑ i ∈ tailFinset A, 2 ^ (m - 1 - i.val)) =
      ∑ i : Fin m, if i.succ ∈ A then 2 ^ (m - 1 - i.val) else 0 := by
    rw [← Finset.sum_filter]
    rfl
  rw [h1, h2, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : m - (i.val + 1) = m - 1 - i.val := by omega
  rw [heq]

private theorem finset_card_split {m : ℕ} (A : Finset (Fin (m + 1))) :
    A.card = (if (0 : Fin (m + 1)) ∈ A then 1 else 0) + (tailFinset A).card := by
  have h1 : A.card = ∑ p : Fin (m + 1), if p ∈ A then 1 else 0 := by
    simp
  have h2 : (tailFinset A).card = ∑ i : Fin m, if i.succ ∈ A then 1 else 0 := by
    simp [tailFinset]
  rw [h1, h2, Fin.sum_univ_succ]

private theorem sort_lexLT_iff_binSum_gt :
    ∀ {n : ℕ} (A B : Finset (Fin n)), A.card = B.card →
      (listLexLT (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) ↔
        (∑ p ∈ B, 2 ^ (n - 1 - p.val)) < (∑ p ∈ A, 2 ^ (n - 1 - p.val)))
  | 0, A, B, _ => by
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    have hB : B = ∅ := Finset.eq_empty_of_isEmpty B
    subst hA; subst hB
    simp [listLexLT]
  | m + 1, A, B, hcard => by
    have hsumA := finset_binSum_split A
    have hsumB := finset_binSum_split B
    have hcardA := finset_card_split A
    have hcardB := finset_card_split B
    by_cases h0A : (0 : Fin (m + 1)) ∈ A <;> by_cases h0B : (0 : Fin (m + 1)) ∈ B
    · rw [sort_eq_zero_cons h0A, sort_eq_zero_cons h0B, hsumA, hsumB]
      simp only [h0A, h0B, ↓reduceIte, listLexLT, lt_self_iff_false, false_or, true_and,
        Nat.add_lt_add_iff_left]
      rw [listLexLT_map (Fin.succ_injective m) (fun _ _ => Fin.succ_lt_succ_iff)]
      have hcard' : (tailFinset A).card = (tailFinset B).card := by
        simp only [h0A, h0B, ↓reduceIte] at hcardA hcardB
        omega
      exact sort_lexLT_iff_binSum_gt (tailFinset A) (tailFinset B) hcard'
    · rw [sort_eq_zero_cons h0A, sort_eq_map_succ h0B, hsumA, hsumB]
      simp only [h0A, h0B, ↓reduceIte, zero_add]
      have hBpos : 0 < ((tailFinset B).sort (· ≤ ·)).length := by
        rw [Finset.length_sort]
        simp only [h0A, h0B, ↓reduceIte, zero_add] at hcardA hcardB
        omega
      cases hBs : (tailFinset B).sort (· ≤ ·) with
      | nil => simp [hBs] at hBpos
      | cons b bs =>
        simp only [List.map_cons, listLexLT, Fin.succ_pos, true_or, true_iff]
        have hlt := finset_binSum_lt_two_pow (tailFinset B)
        omega
    · rw [sort_eq_map_succ h0A, sort_eq_zero_cons h0B, hsumA, hsumB]
      simp only [h0A, h0B, ↓reduceIte, zero_add]
      have hApos : 0 < ((tailFinset A).sort (· ≤ ·)).length := by
        rw [Finset.length_sort]
        simp only [h0A, h0B, ↓reduceIte, zero_add] at hcardA hcardB
        omega
      cases hAs : (tailFinset A).sort (· ≤ ·) with
      | nil => simp [hAs] at hApos
      | cons a as =>
        simp only [List.map_cons, listLexLT, Fin.not_lt_zero, Fin.succ_ne_zero, false_and, or_self,
          false_iff, not_lt]
        have hlt := finset_binSum_lt_two_pow (tailFinset A)
        omega
    · rw [sort_eq_map_succ h0A, sort_eq_map_succ h0B, hsumA, hsumB]
      simp only [h0A, h0B, ↓reduceIte, zero_add]
      rw [listLexLT_map (Fin.succ_injective m) (fun _ _ => Fin.succ_lt_succ_iff)]
      have hcard' : (tailFinset A).card = (tailFinset B).card := by
        simp only [h0A, h0B, ↓reduceIte, zero_add] at hcardA hcardB
        omega
      exact sort_lexLT_iff_binSum_gt (tailFinset A) (tailFinset B) hcard'

/-- **Mode 1 Integer-Key Theorem:** on equal-size subsets, Elizalde–Sagan's increasing-sequence
lex order is the exact reverse of `lexKey` order. -/
theorem lexIncLT_iff_lexKey_gt_of_card_eq {n : ℕ} (L : Fin n ≃ Fin n)
    {s t : Finset (Fin n)} (hcard : s.card = t.card) :
    lexIncLT L s t ↔ lexKey L t < lexKey L s := by
  unfold lexIncLT incLabelSeq lexKey
  have hcardImg : (s.image L).card = (t.image L).card := by
    rw [Finset.card_image_of_injective s L.injective, Finset.card_image_of_injective t L.injective]
    exact hcard
  have hs : ∑ p ∈ s.image L, 2 ^ (n - 1 - p.val) = ∑ x ∈ s, 2 ^ (n - 1 - (L x).val) :=
    Finset.sum_image (fun _ _ _ _ h => L.injective h)
  have ht : ∑ p ∈ t.image L, 2 ^ (n - 1 - p.val) = ∑ x ∈ t, 2 ^ (n - 1 - (L x).val) :=
    Finset.sum_image (fun _ _ _ _ h => L.injective h)
  rw [← hs, ← ht]
  exact sort_lexLT_iff_binSum_gt (s.image L) (t.image L) hcardImg

/-- On equal-size subsets, Mode 1 (increasing label sequence) and Mode 2 (0/1 word) are exact
strict reverses of one another. -/
theorem lexIncLT_iff_lexWordLT_rev_of_card_eq {n : ℕ} (L : Fin n ≃ Fin n)
    {s t : Finset (Fin n)} (hcard : s.card = t.card) :
    lexIncLT L s t ↔ lexWordLT L t s := by
  rw [lexIncLT_iff_lexKey_gt_of_card_eq L hcard, lexWordLT_iff_lexKey_lt]

/-- Unified injective integer key for `mode` so that on equal-rank ideals,
`lexLT mode L I J ↔ modeKey mode L I.carrier < modeKey mode L J.carrier`. -/
def modeKey {n : ℕ} (mode : LexMode) (L : Fin n ≃ Fin n) (s : Finset (Fin n)) : ℕ :=
  match mode with
  | .mode1 => 2 ^ n - 1 - lexKey L s
  | .mode2 => lexKey L s

theorem modeKey_injective {n : ℕ} (mode : LexMode) (L : Fin n ≃ Fin n) :
    Function.Injective (modeKey mode L) := by
  intro s t h
  cases mode with
  | mode2 => exact lexKey_injective L h
  | mode1 =>
    simp only [modeKey] at h
    have hs := lexKey_lt_two_pow L s
    have ht := lexKey_lt_two_pow L t
    exact lexKey_injective L (by omega)

theorem lexLT_iff_modeKey_lt {n : ℕ} {P : FinPoset (Fin n)} (mode : LexMode)
    (L : Fin n ≃ Fin n) {I J : OrderIdeal P} (hrank : I.rank = J.rank) :
    lexLT mode L I J ↔ modeKey mode L I.carrier < modeKey mode L J.carrier := by
  cases mode with
  | mode1 =>
    simp only [lexLT, modeKey]
    rw [lexIncLT_iff_lexKey_gt_of_card_eq L hrank]
    have hI := lexKey_lt_two_pow L I.carrier
    have hJ := lexKey_lt_two_pow L J.carrier
    omega
  | mode2 =>
    simp only [lexLT, modeKey]
    exact lexWordLT_iff_lexKey_lt L I.carrier J.carrier

/-- Cover comparison under Mode 1: adding a smaller-label element yields the lex-smaller cover. -/
theorem lexIncLT_insert_iff {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n))
    {x₁ x₂ : Fin n} (hx₁ : x₁ ∉ s) (hx₂ : x₂ ∉ s) :
    lexIncLT L (insert x₁ s) (insert x₂ s) ↔ L x₁ < L x₂ := by
  have hcard : (insert x₁ s).card = (insert x₂ s).card := by
    rw [Finset.card_insert_of_notMem hx₁, Finset.card_insert_of_notMem hx₂]
  rw [lexIncLT_iff_lexKey_gt_of_card_eq L hcard]
  unfold lexKey
  rw [Finset.sum_insert hx₁, Finset.sum_insert hx₂, Nat.add_lt_add_iff_right]
  have h1 : (L x₁).val < n := (L x₁).isLt
  have h2 : (L x₂).val < n := (L x₂).isLt
  constructor
  · intro hlt
    have hexp : n - 1 - (L x₂).val < n - 1 - (L x₁).val :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    exact Fin.lt_def.mpr (by omega)
  · intro hlt
    have hv : (L x₁).val < (L x₂).val := Fin.lt_def.mp hlt
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mpr (by omega)

/-- Cover comparison under Mode 2: adding a larger-label element yields the lex-smaller cover. -/
theorem lexWordLT_insert_iff {n : ℕ} (L : Fin n ≃ Fin n) (s : Finset (Fin n))
    {x₁ x₂ : Fin n} (hx₁ : x₁ ∉ s) (hx₂ : x₂ ∉ s) :
    lexWordLT L (insert x₁ s) (insert x₂ s) ↔ L x₂ < L x₁ := by
  have hcard : (insert x₁ s).card = (insert x₂ s).card := by
    rw [Finset.card_insert_of_notMem hx₁, Finset.card_insert_of_notMem hx₂]
  rw [← lexIncLT_iff_lexWordLT_rev_of_card_eq L hcard.symm]
  exact lexIncLT_insert_iff L s hx₂ hx₁

/-! ## Section 2: Greedy Lexicographic Chain Decomposition (`lcd`) -/

section GreedyLCD

variable {n : ℕ} {P : FinPoset (Fin n)}

/-- Unique `modeKey`-minimum element of a nonempty finite set of order ideals. -/
noncomputable def pickLexMin (mode : LexMode) (L : Fin n ≃ Fin n)
    (S : Finset (OrderIdeal P)) (hS : S.Nonempty) : OrderIdeal P :=
  Classical.choose (Finset.exists_min_image S (fun I => modeKey mode L I.carrier) hS)

theorem pickLexMin_mem (mode : LexMode) (L : Fin n ≃ Fin n)
    (S : Finset (OrderIdeal P)) (hS : S.Nonempty) :
    pickLexMin mode L S hS ∈ S :=
  (Classical.choose_spec (Finset.exists_min_image S (fun I => modeKey mode L I.carrier) hS)).1

theorem pickLexMin_le (mode : LexMode) (L : Fin n ≃ Fin n)
    (S : Finset (OrderIdeal P)) (hS : S.Nonempty) :
    ∀ J ∈ S, modeKey mode L (pickLexMin mode L S hS).carrier ≤ modeKey mode L J.carrier :=
  (Classical.choose_spec (Finset.exists_min_image S (fun I => modeKey mode L I.carrier) hS)).2

/-- Uniqueness characterization of `pickLexMin`: any member minimizing `modeKey` IS `pickLexMin`. -/
theorem pickLexMin_eq_of_min (mode : LexMode) (L : Fin n ≃ Fin n)
    {S : Finset (OrderIdeal P)} (hS : S.Nonempty) {I : OrderIdeal P}
    (hImem : I ∈ S) (hImin : ∀ J ∈ S, modeKey mode L I.carrier ≤ modeKey mode L J.carrier) :
    pickLexMin mode L S hS = I := by
  have h1 := pickLexMin_le mode L S hS I hImem
  have h2 := hImin (pickLexMin mode L S hS) (pickLexMin_mem mode L S hS)
  exact OrderIdeal.ext (modeKey_injective mode L (le_antisymm h1 h2))

/-- On equal-rank ideals, `pickLexMin` is strictly `lexLT`-smaller than every other member of `S`. -/
theorem pickLexMin_lexLT_of_ne (mode : LexMode) (L : Fin n ≃ Fin n)
    {S : Finset (OrderIdeal P)} (hS : S.Nonempty)
    (heqRank : ∀ I ∈ S, ∀ J ∈ S, I.rank = J.rank)
    {J : OrderIdeal P} (hJmem : J ∈ S) (hne : J ≠ pickLexMin mode L S hS) :
    lexLT mode L (pickLexMin mode L S hS) J := by
  have hpm := pickLexMin_mem mode L S hS
  rw [lexLT_iff_modeKey_lt mode L (heqRank _ hpm _ hJmem)]
  refine lt_of_le_of_ne (pickLexMin_le mode L S hS J hJmem) fun heq => ?_
  exact hne (OrderIdeal.ext (modeKey_injective mode L heq)).symm

/-- Fuel-bounded structural recursion for greedy chain extension from `cur` through `left`. -/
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

/-- Greedy chain extension from `cur` through unused ideals `left`:
repeatedly step to the `lexLT`-smallest unused ideal covering the current ideal. -/
noncomputable def extendChain (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (cur : OrderIdeal P) (left : Finset (OrderIdeal P)) :
    List (OrderIdeal P) × Finset (OrderIdeal P) :=
  extendChainFuel mode P L left.card cur left

private theorem extendChainFuel_eq_of_le (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    ∀ (fuel₁ fuel₂ : ℕ) (cur : OrderIdeal P) (left : Finset (OrderIdeal P)),
      left.card ≤ fuel₁ → left.card ≤ fuel₂ →
      extendChainFuel mode P L fuel₁ cur left = extendChainFuel mode P L fuel₂ cur left
  | 0, 0, _, _, _, _ => rfl
  | 0, fuel₂ + 1, cur, left, h1, _ => by
    have hemp : left = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h1)
    subst hemp
    simp [extendChainFuel]
  | fuel₁ + 1, 0, cur, left, _, h2 => by
    have hemp : left = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h2)
    subst hemp
    simp [extendChainFuel]
  | fuel₁ + 1, fuel₂ + 1, cur, left, h1, h2 => by
    simp only [extendChainFuel]
    split_ifs with h
    · have hmem : pickLexMin mode L (left.filter (fun J => Covers P cur J)) h ∈ left :=
        (Finset.mem_filter.mp (pickLexMin_mem mode L _ h)).1
      have hlt : (left.erase (pickLexMin mode L (left.filter (fun J => Covers P cur J)) h)).card < left.card :=
        Finset.card_erase_lt_of_mem hmem
      have ih := extendChainFuel_eq_of_le mode P L fuel₁ fuel₂
        (pickLexMin mode L (left.filter (fun J => Covers P cur J)) h)
        (left.erase (pickLexMin mode L (left.filter (fun J => Covers P cur J)) h))
        (Nat.le_of_lt_succ (lt_of_lt_of_le hlt h1))
        (Nat.le_of_lt_succ (lt_of_lt_of_le hlt h2))
      rw [ih]
    · rfl

theorem extendChain_eq (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (cur : OrderIdeal P) (left : Finset (OrderIdeal P)) :
    extendChain mode P L cur left =
      let ups := left.filter (fun J => Covers P cur J)
      if h : ups.Nonempty then
        let nxt := pickLexMin mode L ups h
        let res := extendChain mode P L nxt (left.erase nxt)
        (cur :: res.1, res.2)
      else
        ([cur], left) := by
  conv_lhs => unfold extendChain
  rw [extendChainFuel_eq_of_le mode P L left.card (left.card + 1) cur left le_rfl (Nat.le_succ _)]
  simp only [extendChainFuel]
  split_ifs with h
  · have hmem : pickLexMin mode L (left.filter (fun J => Covers P cur J)) h ∈ left :=
      (Finset.mem_filter.mp (pickLexMin_mem mode L _ h)).1
    have hle : (left.erase (pickLexMin mode L (left.filter (fun J => Covers P cur J)) h)).card ≤ left.card :=
      Nat.le_of_lt (Finset.card_erase_lt_of_mem hmem)
    have heq := extendChainFuel_eq_of_le mode P L left.card
      (left.erase (pickLexMin mode L (left.filter (fun J => Covers P cur J)) h)).card
      (pickLexMin mode L (left.filter (fun J => Covers P cur J)) h)
      (left.erase (pickLexMin mode L (left.filter (fun J => Covers P cur J)) h))
      hle le_rfl
    unfold extendChain
    rw [heq]
  · rfl

attribute [irreducible] extendChain

theorem extendChain_spec (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (cur : OrderIdeal P) (left : Finset (OrderIdeal P)) (hcur : cur ∉ left) :
    let res := extendChain mode P L cur left
    res.1 ≠ [] ∧
    res.1.head? = some cur ∧
    IsAdjacentRel (Covers P) res.1 ∧
    res.2 ⊆ left ∧
    (∀ I, I ∈ res.1 → I ∉ res.2) ∧
    (∀ I, I = cur ∨ I ∈ left ↔ I ∈ res.1 ∨ I ∈ res.2) := by
  dsimp only
  rw [extendChain_eq]
  dsimp only
  split_ifs with h
  · set ups := left.filter (fun J => Covers P cur J)
    set nxt := pickLexMin mode L ups h
    have hnxt_ups : nxt ∈ ups := pickLexMin_mem mode L ups h
    have hnxt_left : nxt ∈ left := (Finset.mem_filter.mp hnxt_ups).1
    have hcov : Covers P cur nxt := (Finset.mem_filter.mp hnxt_ups).2
    have hcard : (left.erase nxt).card < left.card := Finset.card_erase_lt_of_mem hnxt_left
    have ih := extendChain_spec mode P L nxt (left.erase nxt) (Finset.notMem_erase nxt left)
    set res := extendChain mode P L nxt (left.erase nxt)
    rcases ih with ⟨hne, hhead, hchain, hsub, hdisj, hpart⟩
    refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_⟩
    · cases hres : res.1 with
      | nil => exact absurd hres hne
      | cons a tl =>
        rw [hres] at hhead hchain
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact ⟨hcov, hchain⟩
    · exact Finset.Subset.trans hsub (Finset.erase_subset nxt left)
    · intro I hI
      rcases List.mem_cons.mp hI with rfl | hItail
      · intro hIres2
        exact hcur (Finset.erase_subset nxt left (hsub hIres2))
      · exact hdisj I hItail
    · intro I
      simp only [List.mem_cons]
      have hIpart := hpart I
      constructor
      · rintro (rfl | hIleft)
        · exact Or.inl (Or.inl rfl)
        · by_cases hInxt : I = nxt
          · rcases hIpart.mp (Or.inl hInxt) with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
          · rcases hIpart.mp (Or.inr (Finset.mem_erase.mpr ⟨hInxt, hIleft⟩)) with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
      · rintro ((rfl | h1) | h2)
        · exact Or.inl rfl
        · rcases hIpart.mpr (Or.inl h1) with rfl | hIe
          · exact Or.inr hnxt_left
          · exact Or.inr (Finset.mem_of_mem_erase hIe)
        · exact Or.inr (Finset.mem_of_mem_erase (hsub h2))
  · refine ⟨List.cons_ne_nil _ _, rfl, trivial, Finset.Subset.refl left, ?_, ?_⟩
    · intro I hI
      simp only [List.mem_singleton] at hI
      subst hI
      exact hcur
    · intro I
      simp only [List.mem_singleton]
termination_by left.card

/-- Minimum rank among all ideals in a nonempty finite set `left`. -/
def minRank {V : Type*} {P : FinPoset V} (left : Finset (OrderIdeal P)) (h : left.Nonempty) : ℕ :=
  (left.image OrderIdeal.rank).min' (h.image OrderIdeal.rank)

theorem minRank_le {V : Type*} {P : FinPoset V} {left : Finset (OrderIdeal P)}
    (h : left.Nonempty) {I : OrderIdeal P} (hI : I ∈ left) :
    minRank left h ≤ I.rank :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem OrderIdeal.rank hI)

theorem exists_mem_minRank {V : Type*} {P : FinPoset V} (left : Finset (OrderIdeal P))
    (h : left.Nonempty) :
    (left.filter (fun I => I.rank = minRank left h)).Nonempty := by
  have hmem : minRank left h ∈ left.image OrderIdeal.rank := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨I, hI, hIr⟩
  exact ⟨I, Finset.mem_filter.mpr ⟨hI, hIr⟩⟩

/-- Fuel-bounded structural recursion for greedy LCD chain extraction. -/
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

/-- Recursive greedy LCD loop: extract the `lexLT`-least minimum-rank remaining ideal,
extend greedily into a saturated chain, remove it, and repeat until `left = ∅`. -/
noncomputable def lcdAux (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (left : Finset (OrderIdeal P)) : List (SaturatedChain P) :=
  lcdAuxFuel mode P L left.card left

private theorem lcdAuxFuel_eq_of_le (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    ∀ (fuel₁ fuel₂ : ℕ) (left : Finset (OrderIdeal P)),
      left.card ≤ fuel₁ → left.card ≤ fuel₂ →
      lcdAuxFuel mode P L fuel₁ left = lcdAuxFuel mode P L fuel₂ left
  | 0, 0, _, _, _ => rfl
  | 0, fuel₂ + 1, left, h1, _ => by
    have hemp : left = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h1)
    subst hemp
    simp [lcdAuxFuel]
  | fuel₁ + 1, 0, left, _, h2 => by
    have hemp : left = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h2)
    subst hemp
    simp [lcdAuxFuel]
  | fuel₁ + 1, fuel₂ + 1, left, h1, h2 => by
    simp only [lcdAuxFuel]
    split_ifs with h
    · set cands := left.filter (fun I => I.rank = minRank left h)
      set start := pickLexMin mode L cands (exists_mem_minRank left h)
      have hstart_mem : start ∈ left :=
        (Finset.mem_filter.mp (pickLexMin_mem mode L cands (exists_mem_minRank left h))).1
      have hspec := extendChain_spec mode P L start (left.erase start) (Finset.notMem_erase start left)
      have hlt : (extendChain mode P L start (left.erase start)).2.card < left.card :=
        lt_of_le_of_lt (Finset.card_le_card hspec.2.2.2.1) (Finset.card_erase_lt_of_mem hstart_mem)
      have ih := lcdAuxFuel_eq_of_le mode P L fuel₁ fuel₂
        (extendChain mode P L start (left.erase start)).2
        (Nat.le_of_lt_succ (lt_of_lt_of_le hlt h1))
        (Nat.le_of_lt_succ (lt_of_lt_of_le hlt h2))
      rw [ih]
    · rfl

theorem lcdAux_eq (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (left : Finset (OrderIdeal P)) :
    lcdAux mode P L left =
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
        ch :: lcdAux mode P L res.2
      else
        [] := by
  conv_lhs => unfold lcdAux
  rw [lcdAuxFuel_eq_of_le mode P L left.card (left.card + 1) left le_rfl (Nat.le_succ _)]
  simp only [lcdAuxFuel]
  split_ifs with h
  · set cands := left.filter (fun I => I.rank = minRank left h)
    set start := pickLexMin mode L cands (exists_mem_minRank left h)
    have hstart_mem : start ∈ left :=
      (Finset.mem_filter.mp (pickLexMin_mem mode L cands (exists_mem_minRank left h))).1
    have hspec := extendChain_spec mode P L start (left.erase start) (Finset.notMem_erase start left)
    have hle : (extendChain mode P L start (left.erase start)).2.card ≤ left.card :=
      Nat.le_of_lt (lt_of_le_of_lt (Finset.card_le_card hspec.2.2.2.1) (Finset.card_erase_lt_of_mem hstart_mem))
    have heq := lcdAuxFuel_eq_of_le mode P L left.card
      (extendChain mode P L start (left.erase start)).2.card
      (extendChain mode P L start (left.erase start)).2
      hle le_rfl
    unfold lcdAux
    rw [heq]
  · rfl

attribute [irreducible] lcdAux

theorem lcdAux_spec (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    (left : Finset (OrderIdeal P)) :
    let cs := lcdAux mode P L left
    cs.Pairwise (fun c₁ c₂ => ∀ I : OrderIdeal P, I ∈ c₁.elems → I ∉ c₂.elems) ∧
    (∀ I : OrderIdeal P, I ∈ left ↔ ∃ c ∈ cs, I ∈ c.elems) := by
  dsimp only
  rw [lcdAux_eq]
  dsimp only
  split_ifs with h
  · set r := minRank left h
    set cands := left.filter (fun I => I.rank = r)
    set hcands : cands.Nonempty := exists_mem_minRank left h
    set start := pickLexMin mode L cands hcands
    have hstart_mem : start ∈ left := (Finset.mem_filter.mp (pickLexMin_mem mode L cands hcands)).1
    set res := extendChain mode P L start (left.erase start)
    have hspec := extendChain_spec mode P L start (left.erase start) (Finset.notMem_erase start left)
    have hcard : res.2.card < left.card :=
      lt_of_le_of_lt (Finset.card_le_card hspec.2.2.2.1) (Finset.card_erase_lt_of_mem hstart_mem)
    have ih := lcdAux_spec mode P L res.2
    rcases hspec with ⟨hne, _, hchain, hsub, hdisj, hpart⟩
    rcases ih with ⟨ih_pw, ih_mem⟩
    refine ⟨List.pairwise_cons.mpr ⟨?_, ih_pw⟩, ?_⟩
    · intro c₂ hc₂ I hIc₁ hIc₂
      have hIres2 : I ∈ res.2 := (ih_mem I).mpr ⟨c₂, hc₂, hIc₂⟩
      exact hdisj I hIc₁ hIres2
    · intro I
      constructor
      · intro hIleft
        by_cases hIs : I = start
        · rcases (hpart I).mp (Or.inl hIs) with h1 | h2
          · exact ⟨⟨res.1, hne, hchain⟩, List.mem_cons_self .., h1⟩
          · obtain ⟨c, hc, hIc⟩ := (ih_mem I).mp h2
            exact ⟨c, List.mem_cons_of_mem _ hc, hIc⟩
        · rcases (hpart I).mp (Or.inr (Finset.mem_erase.mpr ⟨hIs, hIleft⟩)) with h1 | h2
          · exact ⟨⟨res.1, hne, hchain⟩, List.mem_cons_self .., h1⟩
          · obtain ⟨c, hc, hIc⟩ := (ih_mem I).mp h2
            exact ⟨c, List.mem_cons_of_mem _ hc, hIc⟩
      · rintro ⟨c, hc, hIc⟩
        rcases List.mem_cons.mp hc with rfl | hcrest
        · rcases (hpart I).mpr (Or.inl hIc) with rfl | hIe
          · exact hstart_mem
          · exact Finset.mem_of_mem_erase hIe
        · have hIres2 : I ∈ res.2 := (ih_mem I).mpr ⟨c, hcrest, hIc⟩
          exact Finset.mem_of_mem_erase (hsub hIres2)
  · simp only [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp
termination_by left.card

/-- **Greedy Lexicographic Chain Decomposition (`lcd mode P L`)**:
unconditionally produces a valid `ChainDecomp P` for every finite poset `P` on `Fin n`,
every comparison reading `mode`, and every labeling `L : Fin n ≃ Fin n`. -/
noncomputable def lcd (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n) :
    ChainDecomp P where
  chains := lcdAux mode P L Finset.univ
  pairwise_disjoint := (lcdAux_spec mode P L Finset.univ).1
  covers_all I := ((lcdAux_spec mode P L Finset.univ).2 I).mp (Finset.mem_univ I)

/-- Step unfolding lemma for `lcdAux`: when `left` is nonempty, `lcdAux` extracts the unique
minimum-rank `lexLT`-least start ideal, extends it greedily, and recurses on the remainder. -/
theorem lcdAux_cons_of_nonempty (mode : LexMode) (P : FinPoset (Fin n)) (L : Fin n ≃ Fin n)
    {left : Finset (OrderIdeal P)} (h : left.Nonempty) :
    let r := minRank left h
    let cands := left.filter (fun I => I.rank = r)
    let start := pickLexMin mode L cands (exists_mem_minRank left h)
    let res := extendChain mode P L start (left.erase start)
    have hspec := extendChain_spec mode P L start (left.erase start) (Finset.notMem_erase start left)
    lcdAux mode P L left = ⟨res.1, hspec.1, hspec.2.2.1⟩ :: lcdAux mode P L res.2 := by
  dsimp only
  conv_lhs => rw [lcdAux_eq]
  simp [h]

/-- Early-exit non-NCD refutation lemma: if two chains extracted during `lcdAux` fail `IsNestedPair`,
then `lcd` is NOT an NCD (and therefore also NOT an SCD, BCD, or TCD). -/
theorem not_isNCD_of_mem_pair {mode : LexMode} {P : FinPoset (Fin n)} {L : Fin n ≃ Fin n}
    {c₁ c₂ : SaturatedChain P} (hc₁ : c₁ ∈ (lcd mode P L).chains)
    (hc₂ : c₂ ∈ (lcd mode P L).chains) (hnot : ¬ IsNestedPair c₁ c₂) :
    ¬ IsSCD (lcd mode P L) ∧ ¬ IsBCD (lcd mode P L) ∧
    ¬ IsTCD (lcd mode P L) ∧ ¬ IsNCD (lcd mode P L) := by
  have hncd : ¬ IsNCD (lcd mode P L) := fun h => hnot (h c₁ hc₁ c₂ hc₂)
  exact ⟨fun h => hncd h.isNCD, fun h => hncd h.isNCD, fun h => hncd h.isNCD, hncd⟩

end GreedyLCD

/-! ## Section 3: Poset Isomorphism Equivariance of `lcd` -/

section IsoEquivariance

variable {n : ℕ} {P Q : FinPoset (Fin n)}

theorem modeKey_mapIdeal (mode : LexMode) (e : PosetIso P Q) (L : Fin n ≃ Fin n)
    (I : OrderIdeal P) :
    modeKey mode (e.toEquiv.symm.trans L) (e.mapIdeal I).carrier = modeKey mode L I.carrier := by
  have hcar : (e.mapIdeal I).carrier = I.carrier.image e.toEquiv := rfl
  have hkey : lexKey (e.toEquiv.symm.trans L) (e.mapIdeal I).carrier = lexKey L I.carrier := by
    rw [hcar]
    unfold lexKey
    rw [Finset.sum_image (fun _ _ _ _ h => e.toEquiv.injective h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  cases mode <;> simp [modeKey, hkey]

theorem pickLexMin_mapIdeal (mode : LexMode) (e : PosetIso P Q) (L : Fin n ≃ Fin n)
    (S : Finset (OrderIdeal P)) (hS : S.Nonempty) :
    pickLexMin mode (e.toEquiv.symm.trans L) (S.image e.mapIdeal) (hS.image _) =
      e.mapIdeal (pickLexMin mode L S hS) := by
  refine pickLexMin_eq_of_min _ _ (hS.image _)
    (Finset.mem_image_of_mem _ (pickLexMin_mem mode L S hS)) ?_
  intro J hJ
  rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
  rw [modeKey_mapIdeal, modeKey_mapIdeal]
  exact pickLexMin_le mode L S hS I hI

theorem extendChain_mapIdeal (mode : LexMode) (e : PosetIso P Q) (L : Fin n ≃ Fin n)
    (cur : OrderIdeal P) (left : Finset (OrderIdeal P)) :
    let res := extendChain mode P L cur left
    extendChain mode Q (e.toEquiv.symm.trans L) (e.mapIdeal cur) (left.image e.mapIdeal) =
      (res.1.map e.mapIdeal, res.2.image e.mapIdeal) := by
  dsimp only
  conv_lhs => rw [extendChain_eq]
  conv_rhs => rw [extendChain_eq]
  dsimp only
  set upsP := left.filter (fun J => Covers P cur J)
  set upsQ := (left.image e.mapIdeal).filter (fun J => Covers Q (e.mapIdeal cur) J)
  have hups : upsQ = upsP.image e.mapIdeal := by
    ext J
    simp only [upsQ, upsP, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨I, hI, rfl⟩, hcov⟩
      refine ⟨I, ⟨hI, ?_⟩, rfl⟩
      have hback := e.symm.mapIdeal_covers hcov
      have h1 : e.symm.mapIdeal (e.mapIdeal cur) = cur := e.mapIdeal.left_inv cur
      have h2 : e.symm.mapIdeal (e.mapIdeal I) = I := e.mapIdeal.left_inv I
      rwa [h1, h2] at hback
    · rintro ⟨I, ⟨hI, hcov⟩, rfl⟩
      exact ⟨⟨I, hI, rfl⟩, e.mapIdeal_covers hcov⟩
  by_cases h : upsP.Nonempty
  · have hQ : upsQ.Nonempty := by rw [hups]; exact h.image _
    simp only [h, hQ, ↓reduceDIte]
    have hpick : pickLexMin mode (e.toEquiv.symm.trans L) upsQ hQ =
        e.mapIdeal (pickLexMin mode L upsP h) := by
      simpa [hups] using pickLexMin_mapIdeal mode e L upsP h
    set nxt := pickLexMin mode L upsP h
    have hnxt_left : nxt ∈ left := (Finset.mem_filter.mp (pickLexMin_mem mode L upsP h)).1
    have _hcard : (left.erase nxt).card < left.card := Finset.card_erase_lt_of_mem hnxt_left
    have herase : (left.image e.mapIdeal).erase (e.mapIdeal nxt) =
        (left.erase nxt).image e.mapIdeal := by
      ext J
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, I, hI, rfl⟩
        exact ⟨I, ⟨fun hEq => hne (congrArg e.mapIdeal hEq), hI⟩, rfl⟩
      · rintro ⟨I, ⟨hne, hI⟩, rfl⟩
        exact ⟨fun hEq => hne (e.mapIdeal.injective hEq), I, hI, rfl⟩
    rw [hpick, herase]
    have ih := extendChain_mapIdeal mode e L nxt (left.erase nxt)
    simp only [ih, List.map_cons]
  · have hQ : ¬ upsQ.Nonempty := by rw [hups]; simpa using h
    simp only [h, hQ, ↓reduceDIte, List.map_singleton]
termination_by left.card

theorem lcdAux_mapIdeal (mode : LexMode) (e : PosetIso P Q) (L : Fin n ≃ Fin n)
    (left : Finset (OrderIdeal P)) :
    lcdAux mode Q (e.toEquiv.symm.trans L) (left.image e.mapIdeal) =
      (lcdAux mode P L left).map e.mapChain := by
  conv_lhs => rw [lcdAux_eq]
  conv_rhs => rw [lcdAux_eq]
  dsimp only
  by_cases h : left.Nonempty
  · have hQ : (left.image e.mapIdeal).Nonempty := h.image _
    simp only [h, hQ, ↓reduceDIte]
    have hminRank : minRank (left.image e.mapIdeal) hQ = minRank left h := by
      unfold minRank
      congr 1
      ext r
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨J, ⟨I, hI, rfl⟩, rfl⟩
        exact ⟨I, hI, (e.mapIdeal_rank I).symm⟩
      · rintro ⟨I, hI, rfl⟩
        exact ⟨e.mapIdeal I, ⟨I, hI, rfl⟩, e.mapIdeal_rank I⟩
    set candsP := left.filter (fun I => I.rank = minRank left h)
    set candsQ := (left.image e.mapIdeal).filter (fun I => I.rank = minRank (left.image e.mapIdeal) hQ)
    have hcands : candsQ = candsP.image e.mapIdeal := by
      ext J
      simp only [candsQ, candsP, hminRank, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨I, hI, rfl⟩, hr⟩
        exact ⟨I, ⟨hI, by simpa [e.mapIdeal_rank] using hr⟩, rfl⟩
      · rintro ⟨I, ⟨hI, hr⟩, rfl⟩
        exact ⟨⟨I, hI, rfl⟩, by simpa [e.mapIdeal_rank] using hr⟩
    have hpick : pickLexMin mode (e.toEquiv.symm.trans L) candsQ (exists_mem_minRank _ hQ) =
        e.mapIdeal (pickLexMin mode L candsP (exists_mem_minRank left h)) := by
      simpa [hcands] using pickLexMin_mapIdeal mode e L candsP (exists_mem_minRank left h)
    set start := pickLexMin mode L candsP (exists_mem_minRank left h)
    have hstart_mem : start ∈ left :=
      (Finset.mem_filter.mp (pickLexMin_mem mode L candsP (exists_mem_minRank left h))).1
    have herase : (left.image e.mapIdeal).erase (e.mapIdeal start) =
        (left.erase start).image e.mapIdeal := by
      ext J
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, I, hI, rfl⟩
        exact ⟨I, ⟨fun hEq => hne (congrArg e.mapIdeal hEq), hI⟩, rfl⟩
      · rintro ⟨I, ⟨hne, hI⟩, rfl⟩
        exact ⟨fun hEq => hne (e.mapIdeal.injective hEq), I, hI, rfl⟩
    have hext := extendChain_mapIdeal mode e L start (left.erase start)
    have hspec := extendChain_spec mode P L start (left.erase start) (Finset.notMem_erase start left)
    have _hcard : (extendChain mode P L start (left.erase start)).2.card < left.card :=
      lt_of_le_of_lt (Finset.card_le_card hspec.2.2.2.1) (Finset.card_erase_lt_of_mem hstart_mem)
    have ih := lcdAux_mapIdeal mode e L (extendChain mode P L start (left.erase start)).2
    have hpick' : pickLexMin mode (e.toEquiv.symm.trans L)
        ((left.image e.mapIdeal).filter (fun I => I.rank = minRank (left.image e.mapIdeal) hQ))
        (exists_mem_minRank _ hQ) = e.mapIdeal start := hpick
    rw [List.map_cons]
    refine congrArg₂ List.cons ?_ ?_
    · have hch_eq : ∀ {c₁ c₂ : SaturatedChain Q}, c₁.elems = c₂.elems → c₁ = c₂ := by
        intro c₁ c₂ h'; cases c₁; cases c₂; simp_all
      apply hch_eq
      change (extendChain mode Q (e.toEquiv.symm.trans L) _ _).1 =
        (extendChain mode P L start (left.erase start)).1.map e.mapIdeal
      rw [hpick', herase]
      simpa using congrArg Prod.fst hext
    · rw [hpick', herase]
      simpa [hext] using ih
  · have hQ : ¬ (left.image e.mapIdeal).Nonempty := by simpa using h
    simp only [h, hQ, ↓reduceDIte, List.map_nil]
termination_by left.card

/-- **Poset-Isomorphism Equivariance of `lcd`:** transporting a labeling `L` across a poset
isomorphism `e : PosetIso P Q` produces chain-by-chain the `e`-image of `lcd mode P L`. -/
theorem lcd_mapChainDecomp (mode : LexMode) (e : PosetIso P Q) (L : Fin n ≃ Fin n) :
    lcd mode Q (e.toEquiv.symm.trans L) = e.mapChainDecomp (lcd mode P L) := by
  have huniv : (Finset.univ : Finset (OrderIdeal P)).image e.mapIdeal = Finset.univ := by
    ext J
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.mapIdeal.symm J, Equiv.apply_symm_apply _ _⟩
  have hcd_eq : ∀ {cd₁ cd₂ : ChainDecomp Q}, cd₁.chains = cd₂.chains → cd₁ = cd₂ := by
    intro cd₁ cd₂ h'; cases cd₁; cases cd₂; simp_all
  apply hcd_eq
  change lcdAux mode Q (e.toEquiv.symm.trans L) Finset.univ =
    (lcdAux mode P L Finset.univ).map e.mapChain
  rw [← huniv]
  exact lcdAux_mapIdeal mode e L Finset.univ

end IsoEquivariance

end FenceLexCounterexample
