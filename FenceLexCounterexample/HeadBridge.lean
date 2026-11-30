/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.Basic
public import FenceLexCounterexample.LexChainDecomp
public import FenceLexCounterexample.HeadKernel
import Mathlib.Tactic

/-!
# Soundness Bridge, Exact Combinatorial Invariants, and Positive Witnesses

This module proves:
1. Exact binary bitmask arithmetic and `OrderIdeal` bijection for `Fin n` fence posets.
2. Full soundness linking the zero-Mathlib pure-kernel engine in `FenceLexCounterexample.HeadKernel`
   (`popAddableCover`, `extendRem`, `pickFromKeyed`, `checkRank1`, `checkFailsSCDAux`,
   `checkFailsM1`, `checkFailsM2`, `checkAllM1`, `checkAllM2`) to the mathematical greedy
   lexicographic chain decomposition `lcd mode P L` from `LexChainDecomp`.
3. Complete pure-kernel combinatorial invariants of `headFence = F(2, 1, 1, 1, 1, 1, 2)`:
   `|L(headFence)| = 105`, exact symmetric unimodal rank sequence `[1,4,8,13,17,19,17,13,8,4,1]`,
   collapse of `SCD = BCD = TCD = NCD`, and exact linear extension count `16,451`.
4. Explicit positive witnesses:
   - MSS Conjecture 6.2 survival witness at `headFence` (`headWitnessLabeling`, 19-chain SCD/NCD).
   - Mode 1 vs Mode 2 separation at `F(3, 2, 2, 3)` (`f3223Mode2Labeling` valid linear extension
     with 16-chain Mode-2 BCD/NCD, and `f3223R3Labeling` non-linear extension with 16-chain Mode-1
     BCD/NCD, matching `ERRATA.md` #1 & #3).
-/

@[expose] public section

namespace FenceLexCounterexample

open HeadKernel

/-! ## Section 1: Binary Bitmask Arithmetic and `OrderIdeal` Encoding -/

private theorem mod_two_div_pow_add_two_pow {u m k : ℕ} (h0 : (u / 2 ^ m) % 2 = 0) :
    ((u + 2 ^ m) / 2 ^ k) % 2 = if k = m then 1 else (u / 2 ^ k) % 2 := by
  by_cases hkm : k = m
  · subst hkm
    simp only [↓reduceIte]
    rw [Nat.add_div_right _ (Nat.two_pow_pos k)]
    omega
  · simp only [hkm, ↓reduceIte]
    by_cases hlt : k < m
    · have hpow : 2 ^ m = 2 ^ k * (2 * 2 ^ (m - k - 1)) := by
        calc 2 ^ m = 2 ^ (k + (m - k)) := by congr 1; omega
          _ = 2 ^ k * 2 ^ (m - k) := Nat.pow_add 2 k (m - k)
          _ = 2 ^ k * 2 ^ ((m - k - 1) + 1) := by congr 2; omega
          _ = 2 ^ k * (2 ^ (m - k - 1) * 2) := by rw [Nat.pow_succ]
          _ = 2 ^ k * (2 * 2 ^ (m - k - 1)) := by ring
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      omega
    · have hgt : m < k := by omega
      have hdiv_succ : (u + 2 ^ m) / 2 ^ (m + 1) = u / 2 ^ (m + 1) := by
        have hdm := Nat.div_add_mod u (2 ^ (m + 1))
        set q := u / 2 ^ (m + 1)
        set r := u % 2 ^ (m + 1)
        have hr_lt : r < 2 ^ (m + 1) := Nat.mod_lt u (Nat.two_pow_pos (m + 1))
        have hu_div_m : u / 2 ^ m = 2 * q + r / 2 ^ m := by
          have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
          have hu_eq : u = r + 2 ^ m * (2 * q) := by
            have : 2 ^ (m + 1) * q = 2 ^ m * (2 * q) := by rw [hpow1]; ring
            omega
          rw [hu_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m)]
          omega
        have hr_div_lt : r / 2 ^ m < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
          simpa [Nat.pow_succ, Nat.mul_comm] using hr_lt
        have hr_div_zero : r / 2 ^ m = 0 := by
          have hmod : (2 * q + r / 2 ^ m) % 2 = (r / 2 ^ m) % 2 := by
            rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
          rw [hu_div_m, hmod, Nat.mod_eq_of_lt hr_div_lt] at h0
          exact h0
        have hr_small : r < 2 ^ m := by
          have hdm2 := Nat.div_add_mod r (2 ^ m)
          rw [hr_div_zero, mul_zero, zero_add] at hdm2
          have hmlt := Nat.mod_lt r (Nat.two_pow_pos m)
          omega
        have hsum_eq : u + 2 ^ m = (r + 2 ^ m) + 2 ^ (m + 1) * q := by omega
        have hrem_lt : r + 2 ^ m < 2 ^ (m + 1) := by
          rw [Nat.pow_succ]; omega
        rw [hsum_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (m + 1)),
          Nat.div_eq_of_lt hrem_lt, zero_add]
      have hpow2 : 2 ^ k = 2 ^ (m + 1) * 2 ^ (k - (m + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_succ]

private theorem nat_beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · cases hb : Nat.beq a b
    · simp [h]
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem usedBit_eq_decide (u m : ℕ) :
    usedBit u m = decide ((u / 2 ^ m) % 2 = 1) := by
  unfold usedBit
  exact nat_beq_eq_decide ((u / 2 ^ m) % 2) 1

private theorem usedBit_add_two_pow {u m k : ℕ} (hfalse : usedBit u m = false) :
    usedBit (u + 2 ^ m) k = if k = m then true else usedBit u k := by
  rw [usedBit_eq_decide] at hfalse ⊢
  have hlt : (u / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h0 : (u / 2 ^ m) % 2 = 0 := by
    have hne : (u / 2 ^ m) % 2 ≠ 1 := decide_eq_false_iff_not.mp hfalse
    omega
  rw [mod_two_div_pow_add_two_pow h0]
  split_ifs with hkm
  · rfl
  · rw [usedBit_eq_decide]

/-- Binary bitmask `∑ x ∈ s, 2 ^ x.val` of a subset `s : Finset (Fin n)`. -/
def finsetMask {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ∑ x ∈ s, 2 ^ x.val

theorem bit_finsetMask {n : ℕ} (s : Finset (Fin n)) (x : Fin n) :
    (finsetMask s / 2 ^ x.val) % 2 = if x ∈ s then 1 else 0 := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [finsetMask]
  | @insert a t ha ih =>
    unfold finsetMask
    rw [Finset.sum_insert ha, Nat.add_comm]
    have ha0 : (finsetMask t / 2 ^ a.val) % 2 = 0 := by
      rw [ih a]; simp [ha]
    change ((finsetMask t + 2 ^ a.val) / 2 ^ x.val) % 2 = _
    rw [mod_two_div_pow_add_two_pow ha0]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hne : x.val ≠ a.val := fun h => hxa (Fin.ext h)
      simp only [hne, ↓reduceIte]
      rw [ih x]
      simp [hxa]

theorem finsetMask_injective {n : ℕ} : Function.Injective (@finsetMask n) := by
  intro s t h
  ext x
  have hx := congrArg (fun m => (m / 2 ^ x.val) % 2) h
  rw [bit_finsetMask s x, bit_finsetMask t x] at hx
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [hs, ht] at hx ⊢

theorem finsetMask_lt {n : ℕ} (s : Finset (Fin n)) : finsetMask s < 2 ^ n := by
  have hle : finsetMask s ≤ ∑ x : Fin n, 2 ^ x.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have huniv : ∀ m : ℕ, (∑ x : Fin m, 2 ^ x.val) + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Nat.pow_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  have := huniv n
  omega

/-- Reconstruct a subset of `Fin n` from the low `n` bits of a natural number. -/
def maskToFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => (m / 2 ^ x.val) % 2 = 1

theorem maskToFinset_finsetMask {n : ℕ} (s : Finset (Fin n)) :
    maskToFinset n (finsetMask s) = s := by
  ext x
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, bit_finsetMask]
  by_cases hx : x ∈ s <;> simp [hx]

private theorem eq_of_bits_eq :
    ∀ {n a b : ℕ}, a < 2 ^ n → b < 2 ^ n →
      (∀ k < n, (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, hbits => by
    have h0 : a % 2 = b % 2 := by simpa using hbits 0 (Nat.zero_lt_succ n)
    have ha2 : a / 2 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
      simpa [Nat.pow_succ] using ha
    have hb2 : b / 2 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
      simpa [Nat.pow_succ] using hb
    have hdiv : a / 2 = b / 2 := eq_of_bits_eq ha2 hb2 fun k hk => by
      have h := hbits (k + 1) (Nat.succ_lt_succ hk)
      rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
    omega

theorem finsetMask_maskToFinset {n m : ℕ} (hm : m < 2 ^ n) :
    finsetMask (maskToFinset n m) = m := by
  refine eq_of_bits_eq (finsetMask_lt _) hm fun k hk => ?_
  rw [bit_finsetMask (maskToFinset n m) ⟨k, hk⟩]
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  split_ifs with h1 <;> omega

/-- Bitmask representation `idealMask I = finsetMask I.carrier` of an order ideal. -/
def idealMask {n : ℕ} {P : FinPoset (Fin n)} (I : OrderIdeal P) : ℕ :=
  finsetMask I.carrier

theorem idealMask_injective {n : ℕ} {P : FinPoset (Fin n)} : Function.Injective (@idealMask n P) :=
  fun _ _ h => OrderIdeal.ext (finsetMask_injective h)

theorem idealMask_insert {n : ℕ} {P : FinPoset (Fin n)} {I J : OrderIdeal P} {e : Fin n}
    (he : e ∉ I) (hJ : J.carrier = insert e I.carrier) :
    idealMask J = idealMask I + 2 ^ e.val := by
  unfold idealMask finsetMask
  rw [hJ, Finset.sum_insert he, Nat.add_comm]

theorem idealMask_bot {n : ℕ} {P : FinPoset (Fin n)} :
    idealMask (OrderIdeal.bot P) = 0 := by
  simp [idealMask, finsetMask, OrderIdeal.bot]

theorem bit_idealMask {n : ℕ} {P : FinPoset (Fin n)} (I : OrderIdeal P) (e : Fin n) :
    (idealMask I / 2 ^ e.val) % 2 = if e ∈ I then 1 else 0 :=
  bit_finsetMask I.carrier e

/-! ## Section 2: General Bitmask-LCD Soundness Bridge (`extendRem`, `pickFromKeyed`) -/

/-- Specification linking a fence poset `P` on `Fin n` to a list of element descriptors `descs`. -/
structure FenceDescSpec {n : ℕ} (P : FinPoset (Fin n)) (descs : List ElemDesc) : Prop where
  len_eq : descs.length = n
  pow_eq : ∀ e : Fin n, (descs[e.val]'(by rw [len_eq]; exact e.isLt)).1 = 2 ^ e.val
  canAdd_iff : ∀ (I : OrderIdeal P) (e : Fin n),
    canAddDesc (idealMask I) (descs[e.val]'(by rw [len_eq]; exact e.isLt)) = true ↔
      e ∉ I ∧ ∃ J : OrderIdeal P, Covers P I J ∧ J.carrier = insert e I.carrier

/-- Look up the descriptor of `e : Fin n` from a validated `descs` list. -/
def descAt {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (e : Fin n) : ElemDesc :=
  descs[e.val]'(by rw [spec.len_eq]; exact e.isLt)

/-- Element descriptor list in `L`-order `[descAt (L⁻¹ 0), ..., descAt (L⁻¹ (n-1))]`. -/
def orderOfLabel {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (L : Fin n ≃ Fin n) : List ElemDesc :=
  (List.finRange n).map fun i => descAt spec (L.symm i)

/-- Cover-scan order for `mode`: `orderOfLabel` for Mode 1, reversed for Mode 2. -/
def scanOrderOfLabel {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (mode : LexMode) (L : Fin n ≃ Fin n) : List ElemDesc :=
  match mode with
  | .mode1 => orderOfLabel spec L
  | .mode2 => (orderOfLabel spec L).reverse

/-- Invariant asserting that bitset `used : ℕ` marks exactly the ideals outside `left`. -/
def UsedMatches {n : ℕ} {P : FinPoset (Fin n)} (used : ℕ) (left : Finset (OrderIdeal P)) : Prop :=
  ∀ I : OrderIdeal P, usedBit used (idealMask I) = decide (I ∉ left)

theorem usedMatches_univ {n : ℕ} {P : FinPoset (Fin n)} :
    UsedMatches (P := P) 0 Finset.univ := by
  intro I
  simp [usedBit_eq_decide]

theorem usedMatches_erase {n : ℕ} {P : FinPoset (Fin n)} {used : ℕ}
    {left : Finset (OrderIdeal P)} (hm : UsedMatches used left)
    {I : OrderIdeal P} (hI : I ∈ left) :
    UsedMatches (used + 2 ^ idealMask I) (left.erase I) := by
  intro J
  have hI_false : usedBit used (idealMask I) = false := by
    rw [hm I]; simp [hI]
  rw [usedBit_add_two_pow hI_false]
  by_cases hJI : J = I
  · subst hJI; simp
  · have hne : idealMask J ≠ idealMask I := fun h => hJI (idealMask_injective h)
    simp only [hne, ↓reduceIte]
    rw [hm J]
    simp [hJI]

private theorem hasLo_iff_canAdd_of_notMem {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) {I : OrderIdeal P} {e : Fin n} (he : e ∉ I) :
    hasLo (idealMask I) (descAt spec e) = true ↔
      ∃ J : OrderIdeal P, Covers P I J ∧ J.carrier = insert e I.carrier := by
  have hbit0 : Nat.beq (Nat.mod (Nat.div (idealMask I) (descAt spec e).1) 2) 0 = true := by
    rw [nat_beq_eq_decide]
    change decide ((idealMask I / (descAt spec e).1) % 2 = 0) = true
    rw [descAt, spec.pow_eq e, bit_idealMask I e]
    simp [he]
  have hcan : canAddDesc (idealMask I) (descAt spec e) = hasLo (idealMask I) (descAt spec e) := by
    unfold canAddDesc
    rw [hbit0, Bool.true_and]
  rw [← hcan, descAt, spec.canAdd_iff I e]
  exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩

private theorem filterNotIn_map {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (L : Fin n ≃ Fin n) (I : OrderIdeal P) :
    ∀ (l : List (Fin n)),
      filterNotIn (idealMask I) (l.map fun i => descAt spec (L.symm i)) =
        (l.filter fun i => decide (L.symm i ∉ I)).map (fun i => descAt spec (L.symm i))
  | [] => rfl
  | a :: rest => by
    simp only [List.map_cons, filterNotIn, List.filter_cons]
    have hbit : Nat.beq (Nat.mod (Nat.div (idealMask I) (descAt spec (L.symm a)).1) 2) 0 =
        decide (L.symm a ∉ I) := by
      rw [nat_beq_eq_decide]
      change decide ((idealMask I / (descAt spec (L.symm a)).1) % 2 = 0) = _
      rw [descAt, spec.pow_eq (L.symm a), bit_idealMask I (L.symm a)]
      by_cases hm : L.symm a ∈ I <;> simp [hm]
    rw [hbit]
    cases decide (L.symm a ∉ I) <;> simp [filterNotIn_map spec L I rest]

private theorem removePow_map_singleton {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (L : Fin n ≃ Fin n) {I : OrderIdeal P} {e : Fin n}
    (hcar : I.carrier = {e}) :
    ∀ (l : List (Fin n)), l.Nodup →
      removePow (2 ^ e.val) (l.map fun i => descAt spec (L.symm i)) =
        filterNotIn (idealMask I) (l.map fun i => descAt spec (L.symm i))
  | [], _ => rfl
  | a :: rest, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_rest⟩
    rw [filterNotIn_map spec L I (a :: rest)]
    simp only [List.map_cons, removePow, List.filter_cons]
    have hpow : (descAt spec (L.symm a)).1 = 2 ^ (L.symm a).val := spec.pow_eq (L.symm a)
    have hmem_iff : ∀ x : Fin n, L.symm x ∉ I ↔ L.symm x ≠ e := fun x => by
      change L.symm x ∉ I.carrier ↔ _; rw [hcar]; simp
    have hbeq : Nat.beq (descAt spec (L.symm a)).1 (2 ^ e.val) = decide (L.symm a = e) := by
      rw [nat_beq_eq_decide, hpow]
      by_cases heq : L.symm a = e
      · subst heq; simp
      · have hne : (L.symm a).val ≠ e.val := fun h => heq (Fin.ext h)
        have hpow_ne : 2 ^ (L.symm a).val ≠ 2 ^ e.val := fun h =>
          hne ((Nat.pow_right_injective (by omega : 2 ≤ 2)) h)
        simp [heq, hpow_ne]
    rw [hbeq]
    by_cases heq : L.symm a = e
    · have he_dec : decide (e ∉ I) = false := by
        have he_mem : e ∈ I := by change e ∈ I.carrier; rw [hcar]; simp
        simp [he_mem]
      simp only [heq, decide_true, ↓reduceIte, he_dec, Bool.false_eq_true]
      have hall_ne : ∀ j ∈ rest, L.symm j ∉ I := by
        intro j hj
        rw [hmem_iff j]
        intro hj_eq
        have : j = a := L.symm.injective (hj_eq.trans heq.symm)
        subst this; exact ha_not hj
      have hfilt : rest.filter (fun j => decide (L.symm j ∉ I)) = rest :=
        List.filter_eq_self.mpr fun j hj => decide_eq_true_eq.mpr (hall_ne j hj)
      rw [hfilt]
    · have hdec : decide (L.symm a ∉ I) = true := decide_eq_true_eq.mpr ((hmem_iff a).mpr heq)
      simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hdec, List.map_cons]
      rw [removePow_map_singleton spec L hcar rest hnd_rest, filterNotIn_map spec L I rest]

private theorem lexKeyPows_acc {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (L : Fin n ≃ Fin n) (I : OrderIdeal P) :
    ∀ (l : List (Fin n)) (acc : ℕ),
      lexKeyPows (l.map fun i => descAt spec (L.symm i)) (idealMask I) acc =
        acc * 2 ^ l.length +
        boolListVal (l.map fun i => decide (L.symm i ∈ I))
  | [], acc => by simp [lexKeyPows, boolListVal]
  | i :: rest, acc => by
    simp only [List.map_cons, lexKeyPows, List.length_cons, boolListVal]
    have hpow : (descAt spec (L.symm i)).1 = 2 ^ (L.symm i).val := spec.pow_eq (L.symm i)
    have hbit : Nat.mod (Nat.div (idealMask I) (descAt spec (L.symm i)).1) 2 =
        if decide (L.symm i ∈ I) then 1 else 0 := by
      change (idealMask I / (descAt spec (L.symm i)).1) % 2 = _
      rw [hpow, bit_idealMask I (L.symm i)]
      by_cases hmem : L.symm i ∈ I <;> simp [hmem]
    rw [hbit, lexKeyPows_acc spec L I rest, Nat.pow_succ', List.length_map]
    cases decide (L.symm i ∈ I) <;> simp <;> ring

theorem lexKeyPows_eq_lexKey {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (L : Fin n ≃ Fin n) (I : OrderIdeal P) :
    lexKeyPows (orderOfLabel spec L) (idealMask I) 0 = lexKey L I.carrier := by
  unfold orderOfLabel
  rw [lexKeyPows_acc spec L I (List.finRange n) 0, zero_mul, zero_add]
  have hw : (List.finRange n).map (fun i => decide (L.symm i ∈ I)) = zeroOneWord L I.carrier := by
    unfold zeroOneWord
    rw [List.ofFn_eq_map]
    rfl
  rw [hw, boolListVal_zeroOneWord]

private theorem modeKey_lt_iff_lexKey_cmp {n : ℕ} (mode : LexMode) (L : Fin n ≃ Fin n)
    (s t : Finset (Fin n)) :
    (modeKey mode L s < modeKey mode L t) ↔
      ((if mode == .mode1 then Nat.blt (lexKey L t) (lexKey L s)
        else Nat.blt (lexKey L s) (lexKey L t)) = true) := by
  cases mode with
  | mode1 =>
    simp only [modeKey, beq_self_eq_true, ↓reduceIte, Nat.blt_eq]
    have hs := lexKey_lt_two_pow L s
    have ht := lexKey_lt_two_pow L t
    omega
  | mode2 =>
    simp only [modeKey, beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.blt_eq]

private theorem modeKey_insert_lt_iff {n : ℕ} {P : FinPoset (Fin n)} (mode : LexMode)
    (L : Fin n ≃ Fin n) {I J₁ J₂ : OrderIdeal P} {e₁ e₂ : Fin n}
    (he₁ : e₁ ∉ I) (he₂ : e₂ ∉ I)
    (hJ₁ : J₁.carrier = insert e₁ I.carrier) (hJ₂ : J₂.carrier = insert e₂ I.carrier) :
    modeKey mode L J₁.carrier < modeKey mode L J₂.carrier ↔
      (match mode with | .mode1 => L e₁ < L e₂ | .mode2 => L e₂ < L e₁) := by
  have hrank : J₁.rank = J₂.rank := by
    unfold OrderIdeal.rank
    rw [hJ₁, hJ₂, Finset.card_insert_of_notMem he₁, Finset.card_insert_of_notMem he₂]
  rw [← lexLT_iff_modeKey_lt mode L hrank]
  cases mode with
  | mode1 =>
    simp only [lexLT, hJ₁, hJ₂]
    exact lexIncLT_insert_iff L I.carrier he₁ he₂
  | mode2 =>
    simp only [lexLT, hJ₁, hJ₂]
    exact lexWordLT_insert_iff L I.carrier he₁ he₂

/-- Exact specification of `popAddableCover` on a `Nodup` list of absent elements. -/
private theorem popAddableCover_aux {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (L : Fin n ≃ Fin n) (I : OrderIdeal P)
    {used : ℕ} {left : Finset (OrderIdeal P)} (hm : UsedMatches used left) :
    ∀ (rem revSkipped : List (Fin n)),
      (∀ i ∈ rem, L.symm i ∉ I) →
      (revSkipped.reverse ++ rem).Nodup →
      match popAddableCover (idealMask I) used
          (rem.map fun i => descAt spec (L.symm i))
          (revSkipped.map fun i => descAt spec (L.symm i)) with
      | none =>
        ∀ i ∈ rem, ∀ J ∈ left.filter (Covers P I), J.carrier ≠ insert (L.symm i) I.carrier
      | some (m, remScan') =>
        ∃ i ∈ rem, ∃ J ∈ left.filter (Covers P I),
          J.carrier = insert (L.symm i) I.carrier ∧ m = idealMask J ∧
          remScan' = ((revSkipped.reverse ++ rem).filter fun j => decide (j ≠ i)).map
            (fun j => descAt spec (L.symm j)) ∧
          (∀ j ∈ rem, ∀ J' ∈ left.filter (Covers P I),
            J'.carrier = insert (L.symm j) I.carrier → rem.idxOf i ≤ rem.idxOf j)
  | [], _, _, _ => fun _ hi => absurd hi List.not_mem_nil
  | a :: rest, revSkipped, hnot, hnd => by
    have ha_not : L.symm a ∉ I := hnot a (List.mem_cons_self ..)
    have hrest_not : ∀ i ∈ rest, L.symm i ∉ I := fun i hi => hnot i (List.mem_cons_of_mem a hi)
    have hnd_next : ((a :: revSkipped).reverse ++ rest).Nodup := by
      simpa [List.reverse_cons, List.append_assoc] using hnd
    have ha_not_rev : a ∉ revSkipped.reverse := by
      intro hmem
      have := List.nodup_append.mp hnd
      exact this.2.2 a hmem a (List.mem_cons_self ..) rfl
    have ha_not_rest : a ∉ rest := by
      have := (List.nodup_append.mp hnd).2.1
      exact (List.nodup_cons.mp this).1
    set d := descAt spec (L.symm a)
    simp only [List.map_cons, popAddableCover]
    cases hlo : hasLo (idealMask I) d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha_no : ∀ J' ∈ left.filter (Covers P I), J'.carrier ≠ insert (L.symm a) I.carrier := by
        intro J' hJ' hcar
        have htrue := (hasLo_iff_canAdd_of_notMem spec ha_not).mpr ⟨J', (Finset.mem_filter.mp hJ').2, hcar⟩
        rw [htrue] at hlo; exact Bool.noConfusion hlo
      have ih := popAddableCover_aux spec L I hm rest (a :: revSkipped) hrest_not hnd_next
      simp only [List.map_cons] at ih
      cases hres : popAddableCover (idealMask I) used (rest.map fun i => descAt spec (L.symm i))
          (d :: revSkipped.map fun i => descAt spec (L.symm i)) with
      | none =>
        rw [hres] at ih
        intro i hi J hJ hcar
        rcases List.mem_cons.mp hi with rfl | hirest
        · exact ha_no J hJ hcar
        · exact ih i hirest J hJ hcar
      | some p =>
        rcases p with ⟨m, remScan'⟩
        rw [hres] at ih
        rcases ih with ⟨i, hi, J, hJ, hJcar, hmJ, hrem', hmin⟩
        have hia : i ≠ a := fun h => ha_not_rest (h ▸ hi)
        refine ⟨i, List.mem_cons_of_mem a hi, J, hJ, hJcar, hmJ, ?_, ?_⟩
        · simpa [List.reverse_cons, List.append_assoc] using hrem'
        · intro j hj J' hJ' hcar'
          rcases List.mem_cons.mp hj with rfl | hjrest
          · exact absurd hcar' (ha_no J' hJ')
          · have hja : j ≠ a := fun h => ha_not_rest (h ▸ hjrest)
            simp only [List.idxOf_cons_ne _ (Ne.symm hia), List.idxOf_cons_ne _ (Ne.symm hja)]
            exact Nat.succ_le_succ (hmin j hjrest J' hJ' hcar')
    · simp only [↓reduceIte]
      obtain ⟨J₀, hcov₀, hcar₀⟩ := (hasLo_iff_canAdd_of_notMem spec ha_not).mp hlo
      have hnxt : idealMask I + d.1 = idealMask J₀ := by
        rw [idealMask_insert ha_not hcar₀]
        dsimp only [d, descAt]
        rw [spec.pow_eq (L.symm a)]
      rw [hnxt]
      cases hused : usedBit used (idealMask J₀)
      · simp only [Bool.not_false, ↓reduceIte]
        have hJ₀left : J₀ ∈ left := by
          have := hm J₀; rw [hused] at this; simpa using this.symm
        have hrevaux : (revSkipped.map fun i => descAt spec (L.symm i)).reverseAux
            (rest.map fun i => descAt spec (L.symm i)) =
            ((revSkipped.reverse ++ a :: rest).filter fun j => decide (j ≠ a)).map
              (fun j => descAt spec (L.symm j)) := by
          rw [List.reverseAux_eq, ← List.map_reverse, ← List.map_append]
          congr 1
          rw [List.filter_append, List.filter_cons]
          have h1 : revSkipped.reverse.filter (fun j => decide (j ≠ a)) = revSkipped.reverse :=
            List.filter_eq_self.mpr fun j hj => decide_eq_true_eq.mpr (fun h => ha_not_rev (h ▸ hj))
          have h2 : rest.filter (fun j => decide (j ≠ a)) = rest :=
            List.filter_eq_self.mpr fun j hj => decide_eq_true_eq.mpr (fun h => ha_not_rest (h ▸ hj))
          have hself : decide (a ≠ a) = false := by simp
          rw [h1, h2, hself]
          rfl
        refine ⟨a, List.mem_cons_self .., J₀, Finset.mem_filter.mpr ⟨hJ₀left, hcov₀⟩, hcar₀, rfl,
          hrevaux, fun _ _ _ _ _ => by simp⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hJ₀not : J₀ ∉ left := by
          have := hm J₀; rw [hused] at this; exact of_decide_eq_true this.symm
        have ha_no : ∀ J' ∈ left.filter (Covers P I), J'.carrier ≠ insert (L.symm a) I.carrier := by
          intro J' hJ' hcar
          have heq : J' = J₀ := OrderIdeal.ext (hcar.trans hcar₀.symm)
          subst heq; exact hJ₀not (Finset.mem_filter.mp hJ').1
        have ih := popAddableCover_aux spec L I hm rest (a :: revSkipped) hrest_not hnd_next
        simp only [List.map_cons] at ih
        cases hres : popAddableCover (idealMask I) used (rest.map fun i => descAt spec (L.symm i))
            (d :: revSkipped.map fun i => descAt spec (L.symm i)) with
        | none =>
          rw [hres] at ih
          intro i hi J hJ hcar
          rcases List.mem_cons.mp hi with rfl | hirest
          · exact ha_no J hJ hcar
          · exact ih i hirest J hJ hcar
        | some p =>
          rcases p with ⟨m, remScan'⟩
          rw [hres] at ih
          rcases ih with ⟨i, hi, J, hJ, hJcar, hmJ, hrem', hmin⟩
          have hia : i ≠ a := fun h => ha_not_rest (h ▸ hi)
          refine ⟨i, List.mem_cons_of_mem a hi, J, hJ, hJcar, hmJ, ?_, ?_⟩
          · simpa [List.reverse_cons, List.append_assoc] using hrem'
          · intro j hj J' hJ' hcar'
            rcases List.mem_cons.mp hj with rfl | hjrest
            · exact absurd hcar' (ha_no J' hJ')
            · have hja : j ≠ a := fun h => ha_not_rest (h ▸ hjrest)
              simp only [List.idxOf_cons_ne _ (Ne.symm hia), List.idxOf_cons_ne _ (Ne.symm hja)]
              exact Nat.succ_le_succ (hmin j hjrest J' hJ' hcar')

private theorem pairwise_lt_of_idxOf_le {α : Type*} [DecidableEq α] {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b →
      l.idxOf a ≤ l.idxOf b → R a b
  | [], _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: rest, hpw, a, b, ha, hb, hne, hidx => by
    rcases List.pairwise_cons.mp hpw with ⟨hx, hrest⟩
    rcases List.mem_cons.mp ha with rfl | harest
    · rcases List.mem_cons.mp hb with rfl | hbrest
      · exact absurd rfl hne
      · exact hx b hbrest
    · rcases List.mem_cons.mp hb with rfl | hbrest
      · exfalso
        have hax : a ≠ b := hne
        simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hax)] at hidx
        omega
      · by_cases hax : a = x
        · subst hax; exact hx b hbrest
        · by_cases hbx : b = x
          · subst hbx
            simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hax)] at hidx
            omega
          · simp only [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hbx)] at hidx
            exact pairwise_lt_of_idxOf_le hrest harest hbrest hne (Nat.le_of_succ_le_succ hidx)

theorem popAddableCover_sound {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (mode : LexMode) (L : Fin n ≃ Fin n)
    (I : OrderIdeal P) {used : ℕ} {left : Finset (OrderIdeal P)} (hm : UsedMatches used left) :
    let ups := left.filter (fun J => Covers P I J)
    let remScan := filterNotIn (idealMask I) (scanOrderOfLabel spec mode L)
    (∀ h : ups.Nonempty,
      popAddableCover (idealMask I) used remScan [] =
        some (idealMask (pickLexMin mode L ups h),
              filterNotIn (idealMask (pickLexMin mode L ups h)) (scanOrderOfLabel spec mode L))) ∧
    (¬ ups.Nonempty →
      popAddableCover (idealMask I) used remScan [] = none) := by
  set ups := left.filter (fun J => Covers P I J)
  let l : List (Fin n) := match mode with
    | .mode1 => List.finRange n
    | .mode2 => (List.finRange n).reverse
  have hmap : scanOrderOfLabel spec mode L = l.map (fun i => descAt spec (L.symm i)) := by
    cases mode <;> simp [scanOrderOfLabel, orderOfLabel, l, List.map_reverse]
  have hl_nd : l.Nodup := by
    cases mode with
    | mode1 => exact List.nodup_finRange n
    | mode2 => exact List.nodup_reverse.mpr (List.nodup_finRange n)
  have hl_pw : l.Pairwise (fun i j => match mode with | .mode1 => i < j | .mode2 => j < i) := by
    cases mode with
    | mode1 => exact List.pairwise_lt_finRange n
    | mode2 => exact List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)
  let rem := l.filter fun i => decide (L.symm i ∉ I)
  have hrem_eq : filterNotIn (idealMask I) (scanOrderOfLabel spec mode L) =
      rem.map (fun i => descAt spec (L.symm i)) := by
    rw [hmap, filterNotIn_map spec L I l]
  have hrem_not : ∀ i ∈ rem, L.symm i ∉ I := fun i hi =>
    decide_eq_true_eq.mp (List.mem_filter.mp hi).2
  have hrem_nd : (([] : List (Fin n)).reverse ++ rem).Nodup := by
    simpa using hl_nd.filter _
  have hrem_pw : rem.Pairwise (fun i j => match mode with | .mode1 => i < j | .mode2 => j < i) :=
    hl_pw.filter _
  have haux := popAddableCover_aux spec L I hm rem [] hrem_not hrem_nd
  simp only [List.map_nil] at haux
  dsimp only
  rw [hrem_eq]
  constructor
  · intro hups
    cases hres : popAddableCover (idealMask I) used (rem.map fun i => descAt spec (L.symm i)) [] with
    | none =>
      exfalso
      rw [hres] at haux
      rcases hups with ⟨J, hJ⟩
      obtain ⟨e, he, hcar⟩ := covers_iff_exists_insert.mp (Finset.mem_filter.mp hJ).2
      have hmem_l : L e ∈ l := by cases mode <;> simp [l]
      have hmem_rem : L e ∈ rem := List.mem_filter.mpr ⟨hmem_l, decide_eq_true_eq.mpr (by simpa using he)⟩
      exact haux (L e) hmem_rem J hJ (by simpa using hcar)
    | some p =>
      rcases p with ⟨m, remScan'⟩
      rw [hres] at haux
      rcases haux with ⟨i, hi, J, hJ, hJcar, rfl, hrem', hmin⟩
      have hpick : pickLexMin mode L ups hups = J := by
        refine pickLexMin_eq_of_min mode L hups hJ fun J' hJ' => ?_
        obtain ⟨e', he', hcar'⟩ := covers_iff_exists_insert.mp (Finset.mem_filter.mp hJ').2
        have hmem_l' : L e' ∈ l := by cases mode <;> simp [l]
        have hmem_rem' : L e' ∈ rem :=
          List.mem_filter.mpr ⟨hmem_l', decide_eq_true_eq.mpr (by simpa using he')⟩
        have hidx := hmin (L e') hmem_rem' J' hJ' (by simpa using hcar')
        by_cases heq : i = L e'
        · have hJJ' : J = J' := OrderIdeal.ext (by rw [hJcar, heq, Equiv.symm_apply_apply, hcar'])
          rw [hJJ']
        · apply le_of_lt
          rw [modeKey_insert_lt_iff mode L (hrem_not i hi) he' hJcar hcar']
          have hord := pairwise_lt_of_idxOf_le hrem_pw hi hmem_rem' heq hidx
          simpa using hord
      rw [hpick]
      have hrem_final : remScan' = filterNotIn (idealMask J) (scanOrderOfLabel spec mode L) := by
        rw [hrem', hmap, filterNotIn_map spec L J l]
        congr 1
        simp only [List.reverse_nil, List.nil_append, rem, List.filter_filter]
        refine List.filter_congr fun j _ => ?_
        change (decide (j ≠ i) && decide (L.symm j ∉ I.carrier)) = decide (L.symm j ∉ J.carrier)
        rw [hJcar]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : L.symm j ≠ L.symm i := fun h => hji (L.symm.injective h)
          simp [hji, hne]
      rw [hrem_final]
  · intro hnot
    cases hres : popAddableCover (idealMask I) used (rem.map fun i => descAt spec (L.symm i)) [] with
    | none => rfl
    | some p =>
      exfalso
      rw [hres] at haux
      rcases haux with ⟨_, _, J, hJ, _, _, _, _⟩
      exact hnot ⟨J, hJ⟩

theorem extendRem_sound {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (mode : LexMode) (L : Fin n ≃ Fin n) :
    ∀ (fuel : ℕ) (cur : OrderIdeal P) (used : ℕ) (left : Finset (OrderIdeal P))
      (_hm : UsedMatches used left) (hcur : cur ∉ left) (_hfuel : n - cur.rank ≤ fuel),
      let res := extendChain mode P L cur left
      have hspec := extendChain_spec mode P L cur left hcur
      let ch : SaturatedChain P := ⟨res.1, hspec.1, hspec.2.2.1⟩
      let remScan := filterNotIn (idealMask cur) (scanOrderOfLabel spec mode L)
      (extendRem fuel (idealMask cur) cur.rank used remScan).1 = ch.topRank ∧
      UsedMatches (extendRem fuel (idealMask cur) cur.rank used remScan).2 res.2
  | 0, cur, used, left, hm, _, hfuel => by
    have htop : cur.rank = n := by
      have := cur.rank_le_card; rw [Fintype.card_fin] at this; omega
    have hnoups : ¬ (left.filter (fun J => Covers P cur J)).Nonempty := by
      rintro ⟨J, hJ⟩
      have hcov := (Finset.mem_filter.mp hJ).2
      have := J.rank_le_card; rw [Fintype.card_fin] at this
      have := hcov.2; omega
    dsimp only
    have hext : extendChain mode P L cur left = ([cur], left) := by
      conv_lhs => rw [extendChain_eq]
      simp [hnoups]
    refine ⟨?_, ?_⟩
    · simp only [extendRem, SaturatedChain.topRank, SaturatedChain.top, hext, List.getLast_singleton]
    · simp only [extendRem, hext]; exact hm
  | fuel + 1, cur, used, left, hm, _, hfuel => by
    have hpop := popAddableCover_sound spec mode L cur hm
    set ups := left.filter (fun J => Covers P cur J)
    by_cases hups : ups.Nonempty
    · set nxt := pickLexMin mode L ups hups
      have hnxt_ups : nxt ∈ ups := pickLexMin_mem mode L ups hups
      have hnxt_left : nxt ∈ left := (Finset.mem_filter.mp hnxt_ups).1
      have hcov : Covers P cur nxt := (Finset.mem_filter.mp hnxt_ups).2
      have hm' : UsedMatches (used + 2 ^ idealMask nxt) (left.erase nxt) :=
        usedMatches_erase hm hnxt_left
      have hfuel' : n - nxt.rank ≤ fuel := by
        have := hcov.2; omega
      have ih := extendRem_sound spec mode L fuel nxt (used + 2 ^ idealMask nxt)
        (left.erase nxt) hm' (Finset.notMem_erase nxt left) hfuel'
      have hpop_eq := hpop.1 hups
      have hext : extendChain mode P L cur left =
          (cur :: (extendChain mode P L nxt (left.erase nxt)).1,
           (extendChain mode P L nxt (left.erase nxt)).2) := by
        conv_lhs => rw [extendChain_eq]
        simp [ups, hups, nxt]
      dsimp only at ih hpop_eq ⊢
      rw [extendRem, hpop_eq]
      dsimp only
      have hrank_eq : cur.rank + 1 = nxt.rank := hcov.2.symm
      rw [hrank_eq]
      have hspec_nxt := extendChain_spec mode P L nxt (left.erase nxt) (Finset.notMem_erase nxt left)
      have hlast : (cur :: (extendChain mode P L nxt (left.erase nxt)).1).getLast
          (List.cons_ne_nil _ _) =
          (extendChain mode P L nxt (left.erase nxt)).1.getLast hspec_nxt.1 :=
        List.getLast_cons hspec_nxt.1
      refine ⟨?_, ?_⟩
      · simp only [hext, SaturatedChain.topRank, SaturatedChain.top, hlast]
        exact ih.1
      · simp only [hext]
        exact ih.2
    · have hpop_none := hpop.2 hups
      have hext : extendChain mode P L cur left = ([cur], left) := by
        conv_lhs => rw [extendChain_eq]
        simp [ups, hups]
      dsimp only at hpop_none ⊢
      rw [extendRem, hpop_none]
      refine ⟨?_, ?_⟩
      · simp only [SaturatedChain.topRank, SaturatedChain.top, hext, List.getLast_singleton]
      · simp only [hext]; exact hm

/-- Keyed-bucket invariant for rank `r` on remaining ideals `left`. -/
def KeyedBucketMatches {n : ℕ} {P : FinPoset (Fin n)} (L : Fin n ≃ Fin n)
    (left : Finset (OrderIdeal P)) (r : ℕ) (entries : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ entries, ∃ I : OrderIdeal P, I.rank = r ∧ p.1 = idealMask I ∧ p.2 = lexKey L I.carrier) ∧
  (∀ I ∈ left, I.rank = r → (idealMask I, lexKey L I.carrier) ∈ entries)

theorem keyBucket_matches {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (L : Fin n ≃ Fin n)
    {used : ℕ} {left : Finset (OrderIdeal P)} (hm : UsedMatches used left)
    (r : ℕ) (raw : List ℕ)
    (hraw : ∀ m : ℕ, m ∈ raw ↔ ∃ I : OrderIdeal P, I.rank = r ∧ idealMask I = m) :
    KeyedBucketMatches L left r (keyBucket (orderOfLabel spec L) used raw) := by
  have hmem : ∀ (raw' : List ℕ) (p : ℕ × ℕ), p ∈ keyBucket (orderOfLabel spec L) used raw' ↔
      p.1 ∈ raw' ∧ usedBit used p.1 = false ∧ p.2 = lexKeyPows (orderOfLabel spec L) p.1 0 := by
    intro raw' p
    induction raw' with
    | nil => simp [keyBucket]
    | cons m rest ih =>
      simp only [keyBucket]
      cases hu : usedBit used m
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rw [ih]
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨Or.inl rfl, hu, rfl⟩
          · exact ⟨Or.inr h1, h2, h3⟩
        · rintro ⟨h1 | h1, h2, h3⟩
          · left; cases p; dsimp only at h1 h3; subst h1; exact Prod.ext rfl h3
          · exact Or.inr ⟨h1, h2, h3⟩
      · simp only [↓reduceIte, List.mem_cons]
        rw [ih]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr h1, h2, h3⟩
        · rintro ⟨h1 | h1, h2, h3⟩
          · rw [h1, hu] at h2; exact Bool.noConfusion h2
          · exact ⟨h1, h2, h3⟩
  constructor
  · intro p hp
    rcases (hmem raw p).mp hp with ⟨hraw_m, _, hp2⟩
    obtain ⟨I, hIr, hIm⟩ := (hraw p.1).mp hraw_m
    refine ⟨I, hIr, hIm.symm, ?_⟩
    rw [hp2, ← hIm, lexKeyPows_eq_lexKey spec L I]
  · intro I hI hIr
    rw [hmem raw]
    refine ⟨(hraw (idealMask I)).mpr ⟨I, hIr, rfl⟩, ?_, (lexKeyPows_eq_lexKey spec L I).symm⟩
    rw [hm I]; simp [hI]

private theorem pickFromKeyed_aux {n : ℕ} {P : FinPoset (Fin n)} (mode : LexMode)
    (L : Fin n ≃ Fin n) {used : ℕ} {left : Finset (OrderIdeal P)} (hm : UsedMatches used left)
    (r : ℕ) :
    ∀ (entries : List (ℕ × ℕ)) (best : Option (ℕ × ℕ)) (kept : List (ℕ × ℕ)),
      (∀ p ∈ entries, ∃ I : OrderIdeal P, I.rank = r ∧ p.1 = idealMask I ∧ p.2 = lexKey L I.carrier) →
      (∀ p ∈ kept, ∃ I : OrderIdeal P, I.rank = r ∧ p.1 = idealMask I ∧ p.2 = lexKey L I.carrier) →
      (∀ p, best = some p → ∃ I ∈ left, I.rank = r ∧ p.1 = idealMask I ∧ p.2 = lexKey L I.carrier) →
      match pickFromKeyed (mode == .mode1) used entries best kept with
      | none =>
        best = none ∧ ∀ p ∈ entries, usedBit used p.1 = true
      | some (bm, outKept) =>
        ∃ I ∈ left, I.rank = r ∧ bm = idealMask I ∧
          (∀ p ∈ entries, usedBit used p.1 = false →
            ∀ J : OrderIdeal P, p.1 = idealMask J → modeKey mode L I.carrier ≤ modeKey mode L J.carrier) ∧
          (∀ p, best = some p → ∀ J : OrderIdeal P, p.1 = idealMask J →
            modeKey mode L I.carrier ≤ modeKey mode L J.carrier) ∧
          (∀ p ∈ outKept, ∃ J : OrderIdeal P, J.rank = r ∧ p.1 = idealMask J ∧ p.2 = lexKey L J.carrier) ∧
          (∀ p ∈ entries, usedBit used p.1 = false → p.1 ≠ bm → p ∈ outKept) ∧
          (∀ p, best = some p → p.1 ≠ bm → p ∈ outKept) ∧
          (∀ p ∈ kept, p ∈ outKept)
  | [], none, _, _, _, _ => by simp [pickFromKeyed]
  | [], some (bm, bk), kept, _, hkept, hbest => by
    simp only [pickFromKeyed]
    obtain ⟨I, hI, hIr, rfl, _⟩ := hbest (bm, bk) rfl
    refine ⟨I, hI, hIr, rfl, fun _ hp => absurd hp List.not_mem_nil, ?_, hkept,
      fun _ hp => absurd hp List.not_mem_nil, ?_, fun _ hp => hp⟩
    · intro p hp J hJ; cases hp; rw [idealMask_injective hJ.symm]
    · intro p hp hne; cases hp; exact absurd rfl hne
  | (m, k) :: rest, best, kept, hent, hkept, hbest => by
    have hcur := hent (m, k) (List.mem_cons_self ..)
    have hrest_ent : ∀ p ∈ rest, ∃ I : OrderIdeal P, I.rank = r ∧ p.1 = idealMask I ∧ p.2 = lexKey L I.carrier :=
      fun p hp => hent p (List.mem_cons_of_mem _ hp)
    simp only [pickFromKeyed]
    cases hu : usedBit used m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Im, hImr, rfl, rfl⟩ := hcur
      have hIm_left : Im ∈ left := by
        have := hm Im; rw [hu] at this; simpa using this.symm
      cases best with
      | none =>
        have ih := pickFromKeyed_aux mode L hm r rest (some (idealMask Im, lexKey L Im.carrier)) kept
          hrest_ent hkept (fun p hp => by cases hp; exact ⟨Im, hIm_left, hImr, rfl, rfl⟩)
        cases hres : pickFromKeyed (mode == .mode1) used rest (some (idealMask Im, lexKey L Im.carrier)) kept with
        | none => rw [hres] at ih; exact absurd ih.1 (by simp)
        | some res =>
          rcases res with ⟨bm, outKept⟩
          rw [hres] at ih
          rcases ih with ⟨I, hI, hIr, hbm, hminR, hminB, hout, hkeepR, hkeepB, hkeepK⟩
          refine ⟨I, hI, hIr, hbm, ?_, (fun _ hp => by cases hp), hout, ?_, (fun _ hp => by cases hp), hkeepK⟩
          · intro p hp hpu J hJ
            rcases List.mem_cons.mp hp with rfl | hprest
            · exact hminB _ rfl J hJ
            · exact hminR p hprest hpu J hJ
          · intro p hp hpu hne
            rcases List.mem_cons.mp hp with rfl | hprest
            · exact hkeepB _ rfl hne
            · exact hkeepR p hprest hpu hne
      | some b =>
        rcases b with ⟨bm0, bk0⟩
        obtain ⟨Ib, hIb, hIbr, hbm0, hbk0⟩ := hbest (bm0, bk0) rfl
        dsimp only at hbm0 hbk0
        subst hbm0; subst hbk0
        have hlt_iff := modeKey_lt_iff_lexKey_cmp mode L Im.carrier Ib.carrier
        cases hcmp : (if mode == .mode1 then Nat.blt (lexKey L Ib.carrier) (lexKey L Im.carrier)
            else Nat.blt (lexKey L Im.carrier) (lexKey L Ib.carrier))
        · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
          have hIb_le_Im : modeKey mode L Ib.carrier ≤ modeKey mode L Im.carrier := by
            by_contra hgt
            have htrue := hlt_iff.mp (by omega)
            rw [hcmp] at htrue; exact Bool.noConfusion htrue
          have hkept' : ∀ p ∈ (idealMask Im, lexKey L Im.carrier) :: kept,
              ∃ I : OrderIdeal P, I.rank = r ∧ p.1 = idealMask I ∧ p.2 = lexKey L I.carrier := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hpk
            · exact ⟨Im, hImr, rfl, rfl⟩
            · exact hkept p hpk
          have ih := pickFromKeyed_aux mode L hm r rest (some (idealMask Ib, lexKey L Ib.carrier))
            ((idealMask Im, lexKey L Im.carrier) :: kept) hrest_ent hkept'
            (fun p hp => by cases hp; exact ⟨Ib, hIb, hIbr, rfl, rfl⟩)
          cases hres : pickFromKeyed (mode == .mode1) used rest (some (idealMask Ib, lexKey L Ib.carrier))
              ((idealMask Im, lexKey L Im.carrier) :: kept) with
          | none => rw [hres] at ih; exact absurd ih.1 (by simp)
          | some res =>
            rcases res with ⟨bm, outKept⟩
            rw [hres] at ih
            rcases ih with ⟨I, hI, hIr, hbm, hminR, hminB, hout, hkeepR, hkeepB, hkeepK⟩
            refine ⟨I, hI, hIr, hbm, ?_, hminB, hout, ?_, hkeepB, fun p hp => hkeepK p (List.mem_cons_of_mem _ hp)⟩
            · intro p hp hpu J hJ
              rcases List.mem_cons.mp hp with rfl | hprest
              · rw [idealMask_injective hJ.symm]
                exact le_trans (hminB _ rfl Ib rfl) hIb_le_Im
              · exact hminR p hprest hpu J hJ
            · intro p hp hpu hne
              rcases List.mem_cons.mp hp with rfl | hprest
              · exact hkeepK _ (List.mem_cons_self ..)
              · exact hkeepR p hprest hpu hne
        · simp only [hcmp, ↓reduceIte]
          have hIm_lt_Ib : modeKey mode L Im.carrier < modeKey mode L Ib.carrier := hlt_iff.mpr hcmp
          have hkept' : ∀ p ∈ (idealMask Ib, lexKey L Ib.carrier) :: kept,
              ∃ I : OrderIdeal P, I.rank = r ∧ p.1 = idealMask I ∧ p.2 = lexKey L I.carrier := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hpk
            · exact ⟨Ib, hIbr, rfl, rfl⟩
            · exact hkept p hpk
          have ih := pickFromKeyed_aux mode L hm r rest (some (idealMask Im, lexKey L Im.carrier))
            ((idealMask Ib, lexKey L Ib.carrier) :: kept) hrest_ent hkept'
            (fun p hp => by cases hp; exact ⟨Im, hIm_left, hImr, rfl, rfl⟩)
          cases hres : pickFromKeyed (mode == .mode1) used rest (some (idealMask Im, lexKey L Im.carrier))
              ((idealMask Ib, lexKey L Ib.carrier) :: kept) with
          | none => rw [hres] at ih; exact absurd ih.1 (by simp)
          | some res =>
            rcases res with ⟨bm, outKept⟩
            rw [hres] at ih
            rcases ih with ⟨I, hI, hIr, hbm, hminR, hminB, hout, hkeepR, hkeepB, hkeepK⟩
            refine ⟨I, hI, hIr, hbm, ?_, ?_, hout, ?_, ?_, fun p hp => hkeepK p (List.mem_cons_of_mem _ hp)⟩
            · intro p hp hpu J hJ
              rcases List.mem_cons.mp hp with rfl | hprest
              · exact hminB _ rfl J hJ
              · exact hminR p hprest hpu J hJ
            · intro p hp J hJ
              cases hp
              rw [idealMask_injective hJ.symm]
              exact le_trans (hminB _ rfl Im rfl) (le_of_lt hIm_lt_Ib)
            · intro p hp hpu hne
              rcases List.mem_cons.mp hp with rfl | hprest
              · exact hkeepB _ rfl hne
              · exact hkeepR p hprest hpu hne
            · intro p hp _; cases hp; exact hkeepK _ (List.mem_cons_self ..)
    · simp only [↓reduceIte]
      have ih := pickFromKeyed_aux mode L hm r rest best kept hrest_ent hkept hbest
      cases hres : pickFromKeyed (mode == .mode1) used rest best kept with
      | none =>
        rw [hres] at ih
        refine ⟨ih.1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hprest
        · exact hu
        · exact ih.2 p hprest
      | some res =>
        rcases res with ⟨bm, outKept⟩
        rw [hres] at ih
        rcases ih with ⟨I, hI, hIr, hbm, hminR, hminB, hout, hkeepR, hkeepB, hkeepK⟩
        refine ⟨I, hI, hIr, hbm, ?_, hminB, hout, ?_, hkeepB, hkeepK⟩
        · intro p hp hpu J hJ
          rcases List.mem_cons.mp hp with rfl | hprest
          · rw [hu] at hpu; exact Bool.noConfusion hpu
          · exact hminR p hprest hpu J hJ
        · intro p hp hpu hne
          rcases List.mem_cons.mp hp with rfl | hprest
          · rw [hu] at hpu; exact Bool.noConfusion hpu
          · exact hkeepR p hprest hpu hne

theorem pickFromKeyed_sound {n : ℕ} {P : FinPoset (Fin n)} (mode : LexMode)
    (L : Fin n ≃ Fin n) {used : ℕ} {left : Finset (OrderIdeal P)} (hm : UsedMatches used left)
    (r : ℕ) {entries : List (ℕ × ℕ)} (hk : KeyedBucketMatches L left r entries) :
    let cands := left.filter (fun I => I.rank = r)
    match pickFromKeyed (mode == .mode1) used entries none [] with
    | none => cands = ∅
    | some (bm, remEntries) =>
      ∃ h : cands.Nonempty,
        bm = idealMask (pickLexMin mode L cands h) ∧
        KeyedBucketMatches L (left.erase (pickLexMin mode L cands h)) r remEntries := by
  have haux := pickFromKeyed_aux mode L hm r entries none [] hk.1
    (fun _ hp => absurd hp List.not_mem_nil) (fun _ hp => by cases hp)
  cases hres : pickFromKeyed (mode == .mode1) used entries none [] with
  | none =>
    rw [hres] at haux
    ext I
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hI hIr
    have hmem := hk.2 I hI hIr
    have htrue := haux.2 _ hmem
    have := hm I; rw [htrue] at this
    exact (of_decide_eq_true this.symm) hI
  | some res =>
    rcases res with ⟨bm, remEntries⟩
    rw [hres] at haux
    rcases haux with ⟨I, hI, hIr, hbm, hminR, _, hout, hkeepR, _, _⟩
    set cands := left.filter (fun J => J.rank = r)
    have hIc : I ∈ cands := Finset.mem_filter.mpr ⟨hI, hIr⟩
    have hcands : cands.Nonempty := ⟨I, hIc⟩
    have hpick : pickLexMin mode L cands hcands = I := by
      refine pickLexMin_eq_of_min mode L hcands hIc fun J hJ => ?_
      rcases Finset.mem_filter.mp hJ with ⟨hJl, hJr⟩
      have hJm := hk.2 J hJl hJr
      have hJu : usedBit used (idealMask J) = false := by rw [hm J]; simp [hJl]
      exact hminR _ hJm hJu J rfl
    refine ⟨hcands, by rw [hpick, hbm], hout, ?_⟩
    intro J hJl hJr
    rcases Finset.mem_erase.mp hJl with ⟨hJne, hJleft⟩
    have hJm := hk.2 J hJleft hJr
    have hJu : usedBit used (idealMask J) = false := by rw [hm J]; simp [hJleft]
    have hne_mask : idealMask J ≠ bm := by
      rw [hbm]; intro heq; exact hJne (hpick ▸ idealMask_injective heq)
    exact hkeepR _ hJm hJu hne_mask

/-! ## Section 3: Complete Bitmask-LCD Runner for Single-Labeling Witnesses -/

/-- Run complete bitmask LCD and return the list of `(botRank, topRank)` intervals of all chains. -/
def runFullLCDAux (isMode1 : Bool) (n : ℕ) (order scanOrder : List ElemDesc) :
    Nat → Nat → List (Nat × Nat) → List (List Nat) → Nat → List (Nat × Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, r, curKeyed, restBuckets, used =>
    match findNextRank isMode1 order used r curKeyed restBuckets with
    | none => []
    | some (r', start, remKeyed, restBuckets') =>
      let (top, used') :=
        extendRem (n - r') start r' (used + Nat.pow 2 start) (filterNotIn start scanOrder)
      (r', top) :: runFullLCDAux isMode1 n order scanOrder fuel r' remKeyed restBuckets' used'

/-- Complete bitmask LCD runner starting from all rank buckets `byRank` (`r = 0..n`). -/
def runFullLCD (isMode1 : Bool) (n : ℕ) (byRank : List (List Nat)) (order : List ElemDesc)
    (fuel : Nat) : List (Nat × Nat) :=
  let scanOrder := if isMode1 then order else order.reverse
  match byRank with
  | [] => []
  | b0 :: rest =>
    runFullLCDAux isMode1 n order scanOrder fuel 0 (keyBucket order 0 b0) rest 0

private theorem findNextRank_sound {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (mode : LexMode) (L : Fin n ≃ Fin n)
    {used : ℕ} {left : Finset (OrderIdeal P)} (hm : UsedMatches used left) :
    ∀ (restBuckets : List (List ℕ)) (r : ℕ) (curKeyed : List (ℕ × ℕ)),
      (∀ I ∈ left, r ≤ I.rank) →
      KeyedBucketMatches L left r curKeyed →
      (∀ k (hk : k < restBuckets.length) (m : ℕ),
        m ∈ restBuckets[k]'hk ↔ ∃ I : OrderIdeal P, I.rank = r + 1 + k ∧ idealMask I = m) →
      match findNextRank (mode == .mode1) (orderOfLabel spec L) used r curKeyed restBuckets with
      | none =>
        ∀ I ∈ left, r + restBuckets.length < I.rank
      | some (r', startM, remKeyed, restBuckets') =>
        ∃ hne : left.Nonempty,
          r' = minRank left hne ∧
          r' + restBuckets'.length = r + restBuckets.length ∧
          startM = idealMask (pickLexMin mode L (left.filter (fun I => I.rank = minRank left hne))
            (exists_mem_minRank left hne)) ∧
          (∀ I ∈ left, r' ≤ I.rank) ∧
          KeyedBucketMatches L (left.erase (pickLexMin mode L
            (left.filter (fun I => I.rank = minRank left hne)) (exists_mem_minRank left hne)))
            r' remKeyed ∧
          (∀ k (hk : k < restBuckets'.length) (m : ℕ),
            m ∈ restBuckets'[k]'hk ↔ ∃ I : OrderIdeal P, I.rank = r' + 1 + k ∧ idealMask I = m)
  | restBuckets, r, curKeyed, hge, hk, hrest => by
    unfold findNextRank
    have hp := pickFromKeyed_sound mode L hm r hk
    cases hpick : pickFromKeyed (mode == .mode1) used curKeyed none [] with
    | some res =>
      rcases res with ⟨startM, remKeyed⟩
      rw [hpick] at hp
      rcases hp with ⟨hcands, hstartM, hremK⟩
      have hne : left.Nonempty := by
        rcases hcands with ⟨I, hI⟩
        exact ⟨I, (Finset.mem_filter.mp hI).1⟩
      have hr_eq : r = minRank left hne := by
        apply le_antisymm
        · rcases exists_mem_minRank left hne with ⟨I, hI⟩
          have hIl := (Finset.mem_filter.mp hI).1
          have hIr := (Finset.mem_filter.mp hI).2
          rw [← hIr]; exact hge I hIl
        · rcases hcands with ⟨I, hI⟩
          have hIl := (Finset.mem_filter.mp hI).1
          have hIr := (Finset.mem_filter.mp hI).2
          rw [← hIr]; exact minRank_le hne hIl
      have hstartM' : startM = idealMask (pickLexMin mode L
          (left.filter (fun I => I.rank = minRank left hne)) (exists_mem_minRank left hne)) := by
        convert hstartM using 2
        congr 1; ext I; simp [hr_eq]
      have hremK' : KeyedBucketMatches L (left.erase (pickLexMin mode L
          (left.filter (fun I => I.rank = minRank left hne)) (exists_mem_minRank left hne)))
          r remKeyed := by
        have hpeq : pickLexMin mode L (left.filter (fun I => I.rank = minRank left hne))
            (exists_mem_minRank left hne) = pickLexMin mode L (left.filter (fun I => I.rank = r)) hcands := by
          congr 1; ext I; simp [hr_eq]
        rw [hpeq]; exact hremK
      refine ⟨hne, hr_eq, rfl, hstartM', hge, hremK', hrest⟩
    | none =>
      rw [hpick] at hp
      have hge1 : ∀ I ∈ left, r + 1 ≤ I.rank := by
        intro I hI
        have h1 := hge I hI
        have hne_r : I.rank ≠ r := by
          intro heq
          have : I ∈ left.filter (fun J => J.rank = r) := Finset.mem_filter.mpr ⟨hI, heq⟩
          rw [hp] at this; exact Finset.notMem_empty _ this
        omega
      cases restBuckets with
      | nil => simpa using hge1
      | cons nextRaw tail =>
        have hraw0 : ∀ m : ℕ, m ∈ nextRaw ↔ ∃ I : OrderIdeal P, I.rank = r + 1 ∧ idealMask I = m := by
          intro m
          have h := hrest 0 (by simp) m
          simpa only [List.getElem_cons_zero, add_zero] using h
        have hk1 := keyBucket_matches spec L hm (r + 1) nextRaw hraw0
        have htail : ∀ k (hk' : k < tail.length) (m : ℕ),
            m ∈ tail[k]'hk' ↔ ∃ I : OrderIdeal P, I.rank = (r + 1) + 1 + k ∧ idealMask I = m := by
          intro k hk' m
          have h := hrest (k + 1) (by simp; omega) m
          simp only [List.getElem_cons_succ] at h
          have heq : r + 1 + (k + 1) = (r + 1) + 1 + k := by omega
          rwa [heq] at h
        have ih := findNextRank_sound spec mode L hm tail (r + 1)
          (keyBucket (orderOfLabel spec L) used nextRaw) hge1 hk1 htail
        cases hfn : findNextRank (mode == .mode1) (orderOfLabel spec L) used (r + 1)
            (keyBucket (orderOfLabel spec L) used nextRaw) tail with
        | none =>
          dsimp only; rw [hfn]
          rw [hfn] at ih
          intro I hI
          have h1 := ih I hI
          simp only [List.length_cons]; omega
        | some tup =>
          dsimp only; rw [hfn]
          rcases tup with ⟨r', sm, rk, rb'⟩
          rw [hfn] at ih
          rcases ih with ⟨hne, hr', hlen', hsm, hge', hrk, hrb'⟩
          refine ⟨hne, hr', ?_, hsm, hge', hrk, hrb'⟩
          simp only [List.length_cons]; omega

private theorem runFullLCDAux_sound {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (mode : LexMode) (L : Fin n ≃ Fin n) :
    ∀ (fuel : ℕ) (r : ℕ) (curKeyed : List (ℕ × ℕ)) (restBuckets : List (List ℕ))
      (used : ℕ) (left : Finset (OrderIdeal P)),
      UsedMatches used left →
      left.card ≤ fuel →
      (∀ I ∈ left, r ≤ I.rank) →
      r + restBuckets.length = n →
      KeyedBucketMatches L left r curKeyed →
      (∀ k (hk : k < restBuckets.length) (m : ℕ),
        m ∈ restBuckets[k]'hk ↔ ∃ I : OrderIdeal P, I.rank = r + 1 + k ∧ idealMask I = m) →
      runFullLCDAux (mode == .mode1) n (orderOfLabel spec L) (scanOrderOfLabel spec mode L)
        fuel r curKeyed restBuckets used =
        (lcdAux mode P L left).map (fun c => (c.botRank, c.topRank))
  | 0, _, _, _, _, left, _, hfuel, _, _, _, _ => by
    have hempty : left = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    subst hempty
    unfold runFullLCDAux; rw [lcdAux_eq]; simp
  | fuel + 1, r, curKeyed, restBuckets, used, left, hm, hfuel, hge, hlen, hk, hrest => by
    unfold runFullLCDAux
    have hfn := findNextRank_sound spec mode L hm restBuckets r curKeyed hge hk hrest
    cases hres : findNextRank (mode == .mode1) (orderOfLabel spec L) used r curKeyed restBuckets with
    | none =>
      rw [hres] at hfn
      have hempty : left = ∅ := by
        ext I
        simp only [Finset.notMem_empty, iff_false]
        intro hI
        have hgt := hfn I hI
        have hle := I.rank_le_card; rw [Fintype.card_fin] at hle; omega
      subst hempty
      rw [lcdAux_eq]; simp
    | some tup =>
      rcases tup with ⟨r', startM, remKeyed, restBuckets'⟩
      rw [hres] at hfn
      rcases hfn with ⟨hne, hr', hlen_eq, hstartM, hge', hremK, hrest'⟩
      have hlen' : r' + restBuckets'.length = n := hlen_eq.trans hlen
      set cands := left.filter (fun I => I.rank = minRank left hne)
      set hcands := exists_mem_minRank left hne
      set start := pickLexMin mode L cands hcands
      have hstart_mem : start ∈ left := (Finset.mem_filter.mp (pickLexMin_mem mode L cands hcands)).1
      have hstart_rank : start.rank = r' := by
        rw [hr']; exact (Finset.mem_filter.mp (pickLexMin_mem mode L cands hcands)).2
      have hstartM_eq : startM = idealMask start := by subst hr'; exact hstartM
      have hm_er : UsedMatches (used + 2 ^ idealMask start) (left.erase start) :=
        usedMatches_erase hm hstart_mem
      have hext := extendRem_sound spec mode L (n - start.rank) start (used + 2 ^ idealMask start)
        (left.erase start) hm_er (Finset.notMem_erase start left) le_rfl
      set res := extendChain mode P L start (left.erase start)
      have hspec := extendChain_spec mode P L start (left.erase start) (Finset.notMem_erase start left)
      have hbot : (⟨res.1, hspec.1, hspec.2.2.1⟩ : SaturatedChain P).botRank = r' := by
        unfold SaturatedChain.botRank SaturatedChain.bot
        have hhd : res.1.head hspec.1 = start := by
          have := hspec.2.1
          rw [List.head?_eq_some_head hspec.1] at this
          exact Option.some.inj this
        rw [hhd, hstart_rank]
      have hcard_lt : res.2.card < left.card :=
        lt_of_le_of_lt (Finset.card_le_card hspec.2.2.2.1) (Finset.card_erase_lt_of_mem hstart_mem)
      have hge_res2 : ∀ I ∈ res.2, r' ≤ I.rank := fun I hI =>
        hge' I (Finset.mem_of_mem_erase (hspec.2.2.2.1 hI))
      have hremK_res2 : KeyedBucketMatches L res.2 r' remKeyed := by
        have hremK' : KeyedBucketMatches L (left.erase start) r' remKeyed := by
          subst hr'; exact hremK
        exact ⟨hremK'.1, fun I hI hIr => hremK'.2 I (hspec.2.2.2.1 hI) hIr⟩
      have hcons := lcdAux_cons_of_nonempty mode P L hne
      rw [hcons, List.map_cons, hstartM_eq]
      dsimp only at hext ⊢
      rw [hstart_rank] at hext
      congr 1
      · exact Prod.ext hbot.symm hext.1
      · exact runFullLCDAux_sound spec mode L fuel r' remKeyed restBuckets'
          (extendRem (n - r') (idealMask start) r' (used + Nat.pow 2 (idealMask start))
            (filterNotIn (idealMask start) (scanOrderOfLabel spec mode L))).2
          res.2 hext.2 (by omega) hge_res2 hlen' hremK_res2 hrest'

theorem runFullLCD_sound {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (mode : LexMode) (L : Fin n ≃ Fin n)
    (byRank : List (List ℕ)) (fuel : ℕ)
    (hlen : byRank.length = n + 1)
    (hfuel : Fintype.card (OrderIdeal P) ≤ fuel)
    (hbyRank : ∀ r (hr : r < byRank.length) (m : ℕ),
      m ∈ byRank[r]'hr ↔ ∃ I : OrderIdeal P, I.rank = r ∧ idealMask I = m) :
    runFullLCD (mode == .mode1) n byRank (orderOfLabel spec L) fuel =
      (lcd mode P L).chains.map (fun c => (c.botRank, c.topRank)) := by
  cases hbr : byRank with
  | nil => simp [hbr] at hlen
  | cons b0 rest =>
    have hrest_len : rest.length = n := by simp [hbr] at hlen; omega
    have hb0 : ∀ m : ℕ, m ∈ b0 ↔ ∃ I : OrderIdeal P, I.rank = 0 ∧ idealMask I = m := by
      intro m; simpa [hbr] using hbyRank 0 (by simp [hbr]) m
    have hrest : ∀ k (hk : k < rest.length) (m : ℕ),
        m ∈ rest[k]'hk ↔ ∃ I : OrderIdeal P, I.rank = 0 + 1 + k ∧ idealMask I = m := by
      intro k hk m
      have h := hbyRank (k + 1) (by simp [hbr]; omega) m
      simp only [hbr, List.getElem_cons_succ] at h
      simpa [Nat.zero_add, Nat.add_comm] using h
    unfold runFullLCD
    have hscan : (if (mode == .mode1) then orderOfLabel spec L else (orderOfLabel spec L).reverse) =
        scanOrderOfLabel spec mode L := by cases mode <;> rfl
    rw [hscan]
    have hk0 := keyBucket_matches spec L (usedMatches_univ (P := P)) 0 b0 hb0
    exact runFullLCDAux_sound spec mode L fuel 0 (keyBucket (orderOfLabel spec L) 0 b0) rest 0
      Finset.univ usedMatches_univ (by simpa using hfuel) (fun _ _ => Nat.zero_le _)
      (by omega) hk0 hrest

/-! ## Section 4: `headFence = F(2, 1, 1, 1, 1, 1, 2)` Exact Invariants & Linear Extension Count -/

/-- The head counterexample composition `α = (2, 1, 1, 1, 1, 1, 2)`. -/
def headAlpha : List ℕ := [2, 1, 1, 1, 1, 1, 2]

/-- The 10-element head counterexample fence `F(2, 1, 1, 1, 1, 1, 2)`:
`0 < 1 < 2 > 3 < 4 > 5 < 6 > 7 < 8 < 9`. -/
abbrev headFence : FinPoset (Fin 10) := fencePoset headAlpha

/-- Exact downward-closed bitmask predicate for `headFence` (`m < 1024`). -/
def isHeadIdealMask (m : ℕ) : Bool :=
  Nat.blt m 1024 &&
  (!Nat.beq ((m / 2) % 2) 1 || Nat.beq (m % 2) 1) &&
  (!Nat.beq ((m / 4) % 2) 1 || (Nat.beq ((m / 2) % 2) 1 && Nat.beq ((m / 8) % 2) 1)) &&
  (!Nat.beq ((m / 16) % 2) 1 || (Nat.beq ((m / 8) % 2) 1 && Nat.beq ((m / 32) % 2) 1)) &&
  (!Nat.beq ((m / 64) % 2) 1 || (Nat.beq ((m / 32) % 2) 1 && Nat.beq ((m / 128) % 2) 1)) &&
  (!Nat.beq ((m / 256) % 2) 1 || Nat.beq ((m / 128) % 2) 1) &&
  (!Nat.beq ((m / 512) % 2) 1 || Nat.beq ((m / 256) % 2) 1)

/-- Popcount of a 10-bit integer. -/
def popcount10 (m : ℕ) : ℕ :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) + ((m / 16) % 2) +
  ((m / 32) % 2) + ((m / 64) % 2) + ((m / 128) % 2) + ((m / 256) % 2) + ((m / 512) % 2)

private theorem popcount10_finsetMask (s : Finset (Fin 10)) :
    popcount10 (finsetMask s) = s.card := by
  have hsum : s.card = ∑ x : Fin 10, if x ∈ s then 1 else 0 := by simp
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hsum, huniv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  unfold popcount10
  have h0 := bit_finsetMask s ⟨0, by omega⟩; have h1 := bit_finsetMask s ⟨1, by omega⟩
  have h2 := bit_finsetMask s ⟨2, by omega⟩; have h3 := bit_finsetMask s ⟨3, by omega⟩
  have h4 := bit_finsetMask s ⟨4, by omega⟩; have h5 := bit_finsetMask s ⟨5, by omega⟩
  have h6 := bit_finsetMask s ⟨6, by omega⟩; have h7 := bit_finsetMask s ⟨7, by omega⟩
  have h8 := bit_finsetMask s ⟨8, by omega⟩; have h9 := bit_finsetMask s ⟨9, by omega⟩
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  omega

private theorem headFence_edgeUp_vals :
    fenceEdgeUp headAlpha 0 = true ∧
    fenceEdgeUp headAlpha 1 = true ∧
    fenceEdgeUp headAlpha 2 = false ∧
    fenceEdgeUp headAlpha 3 = true ∧
    fenceEdgeUp headAlpha 4 = false ∧
    fenceEdgeUp headAlpha 5 = true ∧
    fenceEdgeUp headAlpha 6 = false ∧
    fenceEdgeUp headAlpha 7 = true ∧
    fenceEdgeUp headAlpha 8 = true := by
  decide

theorem isLower_headFence_iff_mask (s : Finset (Fin 10)) :
    (∀ ⦃x y : Fin 10⦄, y ∈ s → headFence.le x y → x ∈ s) ↔
      isHeadIdealMask (finsetMask s) = true := by
  have hadj_iff := fence_isLower_iff_adj headAlpha s
  refine hadj_iff.trans ?_
  have he := headFence_edgeUp_vals
  have hlt : finsetMask s < 1024 := finsetMask_lt s
  have hb : ∀ k (hk : k < 10), (finsetMask s / 2 ^ k) % 2 = 1 ↔ (⟨k, hk⟩ : Fin 10) ∈ s := by
    intro k hk
    rw [bit_finsetMask s ⟨k, hk⟩]
    by_cases hm : (⟨k, hk⟩ : Fin 10) ∈ s <;> simp [hm]
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega); have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega); have h8 := hb 8 (by omega)
  have h9 := hb 9 (by omega)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold isHeadIdealMask
  simp only [nat_beq_eq_decide, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.blt_eq, decide_eq_true_eq, decide_eq_false_iff_not, hlt, true_and]
  constructor
  · intro hadj
    have e0 := hadj 0 (by decide); rw [he.1] at e0; simp only [↓reduceIte] at e0
    have e1 := hadj 1 (by decide); rw [he.2.1] at e1; simp only [↓reduceIte] at e1
    have e2 := hadj 2 (by decide); rw [he.2.2.1] at e2; simp only [Bool.false_eq_true, ↓reduceIte] at e2
    have e3 := hadj 3 (by decide); rw [he.2.2.2.1] at e3; simp only [↓reduceIte] at e3
    have e4 := hadj 4 (by decide); rw [he.2.2.2.2.1] at e4; simp only [Bool.false_eq_true, ↓reduceIte] at e4
    have e5 := hadj 5 (by decide); rw [he.2.2.2.2.2.1] at e5; simp only [↓reduceIte] at e5
    have e6 := hadj 6 (by decide); rw [he.2.2.2.2.2.2.1] at e6; simp only [Bool.false_eq_true, ↓reduceIte] at e6
    have e7 := hadj 7 (by decide); rw [he.2.2.2.2.2.2.2.1] at e7; simp only [↓reduceIte] at e7
    have e8 := hadj 8 (by decide); rw [he.2.2.2.2.2.2.2.2] at e8; simp only [↓reduceIte] at e8
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hm : (finsetMask s / 2) % 2 = 1
      · exact Or.inr (h0.mpr (e0 (h1.mp hm)))
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 4) % 2 = 1
      · exact Or.inr ⟨h1.mpr (e1 (h2.mp hm)), h3.mpr (e2 (h2.mp hm))⟩
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 16) % 2 = 1
      · exact Or.inr ⟨h3.mpr (e3 (h4.mp hm)), h5.mpr (e4 (h4.mp hm))⟩
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 64) % 2 = 1
      · exact Or.inr ⟨h5.mpr (e5 (h6.mp hm)), h7.mpr (e6 (h6.mp hm))⟩
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 256) % 2 = 1
      · exact Or.inr (h7.mpr (e7 (h8.mp hm)))
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 512) % 2 = 1
      · exact Or.inr (h8.mpr (e8 (h9.mp hm)))
      · exact Or.inl hm
  · rintro ⟨⟨⟨⟨⟨c1, c2⟩, c4⟩, c6⟩, c8⟩, c9⟩ i hi
    have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
      have : headAlpha.sum = 9 := rfl; omega
    rcases hic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [he.1]; simp only [↓reduceIte]; intro hm
      rcases c1 with hne | hok; exact absurd (h1.mpr hm) hne; exact h0.mp hok
    · rw [he.2.1]; simp only [↓reduceIte]; intro hm
      rcases c2 with hne | hok; exact absurd (h2.mpr hm) hne; exact h1.mp hok.1
    · rw [he.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; intro hm
      rcases c2 with hne | hok; exact absurd (h2.mpr hm) hne; exact h3.mp hok.2
    · rw [he.2.2.2.1]; simp only [↓reduceIte]; intro hm
      rcases c4 with hne | hok; exact absurd (h4.mpr hm) hne; exact h3.mp hok.1
    · rw [he.2.2.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; intro hm
      rcases c4 with hne | hok; exact absurd (h4.mpr hm) hne; exact h5.mp hok.2
    · rw [he.2.2.2.2.2.1]; simp only [↓reduceIte]; intro hm
      rcases c6 with hne | hok; exact absurd (h6.mpr hm) hne; exact h5.mp hok.1
    · rw [he.2.2.2.2.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; intro hm
      rcases c6 with hne | hok; exact absurd (h6.mpr hm) hne; exact h7.mp hok.2
    · rw [he.2.2.2.2.2.2.2.1]; simp only [↓reduceIte]; intro hm
      rcases c8 with hne | hok; exact absurd (h8.mpr hm) hne; exact h7.mp hok
    · rw [he.2.2.2.2.2.2.2.2]; simp only [↓reduceIte]; intro hm
      rcases c9 with hne | hok; exact absurd (h9.mpr hm) hne; exact h8.mp hok

/-- Bijection between `OrderIdeal headFence` and valid 10-bit masks. -/
def headMaskEquiv : OrderIdeal headFence ≃ { m : Fin 1024 // isHeadIdealMask m.val = true } where
  toFun I := ⟨⟨idealMask I, finsetMask_lt I.carrier⟩, (isLower_headFence_iff_mask I.carrier).mp I.isLower⟩
  invFun x :=
    { carrier := maskToFinset 10 x.1.val
      isLower := (isLower_headFence_iff_mask _).mpr (by rw [finsetMask_maskToFinset x.1.isLt]; exact x.2) }
  left_inv I := OrderIdeal.ext (maskToFinset_finsetMask I.carrier)
  right_inv x := Subtype.ext (Fin.ext (finsetMask_maskToFinset x.1.isLt))

private theorem headCanAdd_check :
    (List.range 1024).all (fun m =>
      if !isHeadIdealMask m then true
      else (List.finRange 10).all fun e =>
        decide (canAddDesc m (headDescs[e.val]'(by simp [headDescs])) = true ↔
          ((m / 2 ^ e.val) % 2 = 0 ∧ isHeadIdealMask (m + 2 ^ e.val) = true))) = true := by
  decide +kernel

theorem headDescSpec : FenceDescSpec headFence headDescs where
  len_eq := rfl
  pow_eq e := by fin_cases e <;> rfl
  canAdd_iff I e := by
    have hI : isHeadIdealMask (idealMask I) = true :=
      (isLower_headFence_iff_mask I.carrier).mp I.isLower
    have hlt : idealMask I < 1024 := finsetMask_lt I.carrier
    have h1 := List.all_eq_true.mp headCanAdd_check (idealMask I) (List.mem_range.mpr hlt)
    simp only [hI, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := decide_eq_true_eq.mp (List.all_eq_true.mp h1 e (List.mem_finRange e))
    rw [h2]
    have hbit0 : (idealMask I / 2 ^ e.val) % 2 = 0 ↔ e ∉ I := by
      rw [bit_idealMask I e]; by_cases hm : e ∈ I <;> simp [hm]
    rw [hbit0]
    constructor
    · rintro ⟨hne, hmask⟩
      have hcar_mask : finsetMask (insert e I.carrier) = idealMask I + 2 ^ e.val := by
        unfold idealMask finsetMask; rw [Finset.sum_insert hne, Nat.add_comm]
      let J : OrderIdeal headFence :=
        { carrier := insert e I.carrier
          isLower := (isLower_headFence_iff_mask _).mpr (hcar_mask ▸ hmask) }
      refine ⟨hne, J, ⟨Finset.subset_insert e I.carrier, ?_⟩, rfl⟩
      unfold OrderIdeal.rank; exact Finset.card_insert_of_notMem hne
    · rintro ⟨hne, J, _, hJcar⟩
      refine ⟨hne, ?_⟩
      rw [← idealMask_insert hne hJcar]
      exact (isLower_headFence_iff_mask J.carrier).mp J.isLower

/-- **Exact Ideal Count for `headFence`:** `|L(F(2, 1, 1, 1, 1, 1, 2))| = 105`. -/
theorem card_orderIdeal_headFence : Fintype.card (OrderIdeal headFence) = 105 := by
  rw [Fintype.card_congr headMaskEquiv]
  decide +kernel

/-- Exact symmetric unimodal rank sequence of `L(headFence)`. -/
def headRankSeq : List ℕ := [1, 4, 8, 13, 17, 19, 17, 13, 8, 4, 1]

/-- **Exact Rank Sequence of `L(headFence)`:** `[1, 4, 8, 13, 17, 19, 17, 13, 8, 4, 1]`. -/
theorem rankCount_headFence (r : ℕ) (hr : r ≤ 10) :
    rankCount headFence r = headRankSeq[r]'(Nat.lt_succ_of_le hr) := by
  have hcard : rankCount headFence r =
      (Finset.univ.filter fun m : Fin 1024 =>
        isHeadIdealMask m.val = true ∧ popcount10 m.val = r).card := by
    unfold rankCount
    refine Finset.card_bij (fun I _ => ⟨idealMask I, finsetMask_lt I.carrier⟩) ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_filter] at hI ⊢
      refine ⟨Finset.mem_univ _, (isLower_headFence_iff_mask I.carrier).mp I.isLower, ?_⟩
      unfold idealMask; rw [popcount10_finsetMask]; exact hI.2
    · intro I₁ _ I₂ _ h
      exact idealMask_injective (congrArg Fin.val h)
    · intro m hm
      rw [Finset.mem_filter] at hm
      let I := headMaskEquiv.symm ⟨m, hm.2.1⟩
      refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hIm : idealMask I = m.val := finsetMask_maskToFinset m.isLt
        unfold OrderIdeal.rank
        rw [← popcount10_finsetMask]
        change popcount10 (idealMask I) = r
        rw [hIm]; exact hm.2.2
      · exact Fin.ext (finsetMask_maskToFinset m.isLt)
  rw [hcard]
  have hall : (List.range 11).all (fun k =>
      decide ((Finset.univ.filter fun m : Fin 1024 =>
        isHeadIdealMask m.val = true ∧ popcount10 m.val = k).card = headRankSeq.getD k 0)) = true := by
    decide +kernel
  have hk := List.all_eq_true.mp hall r (List.mem_range.mpr (by omega))
  have heq := decide_eq_true_eq.mp hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_succ_of_le hr), Option.getD_some] at heq
  exact heq

/-- `L(headFence)` has symmetric rank counts. -/
theorem hasSymmetricRanks_headFence : HasSymmetricRanks headFence := by
  intro r hr
  have hcard : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  rw [hcard] at hr ⊢
  rw [rankCount_headFence r hr, rankCount_headFence (10 - r) (by omega)]
  have hsym : ∀ k ≤ 10, headRankSeq.getD k 0 = headRankSeq.getD (10 - k) 0 := by
    intro k hk
    have hall : (List.range 11).all (fun j =>
        decide (headRankSeq.getD j 0 = headRankSeq.getD (10 - j) 0)) = true := by decide +kernel
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr (by omega)))
  have h1 := hsym r hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_succ_of_le hr), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_succ_of_le (show 10 - r ≤ 10 by omega)), Option.getD_some] at h1
  exact h1

/-- Rank `5` (`19` ideals) is the unique strict maximum of `rankCount headFence`. -/
theorem headFence_unique_peak (r : ℕ) (hr : r ≤ 10) (hne : r ≠ 5) :
    rankCount headFence r < rankCount headFence 5 := by
  rw [rankCount_headFence r hr, rankCount_headFence 5 (by omega)]
  have hall : (List.range 11).all (fun j =>
      decide (j = 5 ∨ headRankSeq.getD j 0 < headRankSeq.getD 5 0)) = true := by decide +kernel
  have h1 := decide_eq_true_eq.mp (List.all_eq_true.mp hall r (List.mem_range.mpr (by omega)))
  rcases h1 with rfl | hlt
  · exact absurd rfl hne
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_succ_of_le hr), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_succ_of_le (show 5 ≤ 10 by omega)), Option.getD_some] at hlt
    exact hlt

/-- On `headFence`, all four chain-decomposition classes collapse unconditionally:
`IsBCD ↔ IsSCD`, `IsTCD ↔ IsSCD`, and `IsNCD ↔ IsSCD`. -/
theorem headFence_equiv_cd_classes (cd : ChainDecomp headFence) :
    (IsBCD cd ↔ IsSCD cd) ∧ (IsTCD cd ↔ IsSCD cd) ∧ (IsNCD cd ↔ IsSCD cd) :=
  ⟨isBCD_iff_isSCD_of_symmetric_ranks hasSymmetricRanks_headFence cd,
   isTCD_iff_isSCD_of_symmetric_ranks hasSymmetricRanks_headFence cd,
   isNCD_iff_isSCD_of_symmetric_peak hasSymmetricRanks_headFence 5 rfl headFence_unique_peak cd⟩

/-- Certified order-ideal DP table giving the number of linear extensions of every ideal of `headFence`. -/
private def headDPList : List (ℕ × ℕ) :=
  [ (0, 1), (1, 1), (3, 1), (8, 1), (9, 2), (11, 3), (15, 3), (32, 1), (33, 2), (35, 3),
    (40, 2), (41, 6), (43, 12), (47, 15), (56, 2), (57, 8), (59, 20), (63, 35), (128, 1),
    (129, 2), (131, 3), (136, 2), (137, 6), (139, 12), (143, 15), (160, 2), (161, 6),
    (163, 12), (168, 6), (169, 24), (171, 60), (175, 90), (184, 8), (185, 40), (187, 120),
    (191, 245), (224, 2), (225, 8), (227, 20), (232, 8), (233, 40), (235, 120), (239, 210),
    (248, 16), (249, 96), (251, 336), (255, 791), (384, 1), (385, 3), (387, 6), (392, 3),
    (393, 12), (395, 30), (399, 45), (416, 3), (417, 12), (419, 30), (424, 12), (425, 60),
    (427, 180), (431, 315), (440, 20), (441, 120), (443, 420), (447, 980), (480, 5), (481, 25),
    (483, 75), (488, 25), (489, 150), (491, 525), (495, 1050), (504, 61), (505, 427),
    (507, 1708), (511, 4529), (896, 1), (897, 4), (899, 10), (904, 4), (905, 20), (907, 60),
    (911, 105), (928, 4), (929, 20), (931, 60), (936, 20), (937, 120), (939, 420), (943, 840),
    (952, 40), (953, 280), (955, 1120), (959, 2940), (992, 9), (993, 54), (995, 189),
    (1000, 54), (1001, 378), (1003, 1512), (1007, 3402), (1016, 155), (1017, 1240),
    (1019, 5580), (1023, 16451) ]

private def headDP (m : ℕ) : ℕ :=
  match headDPList.find? (fun p => Nat.beq p.1 m) with
  | some p => p.2
  | none => 0

private theorem headDP_recurrence_check :
    headDP 0 = 1 ∧ headDP 1023 = 16451 ∧
    (List.range 1024).all (fun m =>
      if m == 0 || !isHeadIdealMask m then true
      else
        let s := ((List.range 10).map fun e =>
          if (m / 2 ^ e) % 2 == 1 && isHeadIdealMask (m - 2 ^ e) then headDP (m - 2 ^ e) else 0).sum
        decide (headDP m = s)) = true := by
  decide +kernel

private def SubLinExt (I : OrderIdeal headFence) : Type :=
  { f : { x : Fin 10 // x ∈ I } ≃ Fin I.rank //
    ∀ x y : { x : Fin 10 // x ∈ I }, headFence.le x.1 y.1 → (f x).val ≤ (f y).val }

private noncomputable instance (I : OrderIdeal headFence) : Fintype (SubLinExt I) :=
  Subtype.fintype _

private theorem subLinExt_heq {J₁ J₂ : OrderIdeal headFence}
    (hJ : J₁ = J₂) (g₁ : SubLinExt J₁) (g₂ : SubLinExt J₂)
    (hval : ∀ (x : Fin 10) (h₁ : x ∈ J₁) (h₂ : x ∈ J₂), (g₁.1 ⟨x, h₁⟩).val = (g₂.1 ⟨x, h₂⟩).val) :
    HEq g₁ g₂ := by
  subst hJ
  exact heq_of_eq (Subtype.ext (Equiv.ext fun x => Fin.ext (hval x.1 x.2 x.2)))

private theorem card_subLinExt_eq_headDP :
    ∀ (k : ℕ) (I : OrderIdeal headFence), I.rank = k →
      Fintype.card (SubLinExt I) = headDP (idealMask I)
  | 0, I, hrank => by
    have hI : I = OrderIdeal.bot headFence := by
      ext x
      have hempty : I.carrier = ∅ := Finset.card_eq_zero.mp hrank
      simp [hempty, OrderIdeal.bot]
    subst hI
    rw [idealMask_bot, headDP_recurrence_check.1]
    have huniq : Unique (SubLinExt (OrderIdeal.bot headFence)) :=
      { default := ⟨{ toFun := fun x => absurd x.2 (Finset.notMem_empty _)
                      invFun := fun i => absurd i.isLt (by simp)
                      left_inv := fun x => absurd x.2 (Finset.notMem_empty _)
                      right_inv := fun i => absurd i.isLt (by simp) },
                    fun x => absurd x.2 (Finset.notMem_empty _)⟩
        uniq := fun f => by
          apply Subtype.ext; ext x; exact absurd x.2 (Finset.notMem_empty _) }
    exact Fintype.card_unique
  | k + 1, I, hrank => by
    let lowCovers := Finset.univ.filter fun e : Fin 10 =>
      e ∈ I ∧ isHeadIdealMask (idealMask I - 2 ^ e.val) = true
    have hsub_ideal : ∀ e ∈ lowCovers, ∃ J : OrderIdeal headFence,
        J.carrier = I.carrier.erase e ∧ J.rank = k ∧ idealMask J = idealMask I - 2 ^ e.val := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, heI, hmask⟩
      have hmask_erase : finsetMask (I.carrier.erase e) = idealMask I - 2 ^ e.val := by
        have hadd := Finset.add_sum_erase I.carrier (fun x : Fin 10 => 2 ^ x.val) heI
        unfold idealMask finsetMask; omega
      let J : OrderIdeal headFence :=
        { carrier := I.carrier.erase e
          isLower := (isLower_headFence_iff_mask _).mpr (hmask_erase ▸ hmask) }
      refine ⟨J, rfl, ?_, hmask_erase⟩
      unfold OrderIdeal.rank
      rw [Finset.card_erase_of_mem heI]
      change I.rank - 1 = k; omega
    have hlast_max : ∀ (f : SubLinExt I),
        (f.1.symm ⟨k, by omega⟩).1 ∈ lowCovers := by
      intro f
      set xlast := f.1.symm ⟨k, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, xlast.2, ?_⟩
      have hmask_erase : finsetMask (I.carrier.erase xlast.1) = idealMask I - 2 ^ xlast.1.val := by
        have hadd := Finset.add_sum_erase I.carrier (fun x : Fin 10 => 2 ^ x.val) xlast.2
        unfold idealMask finsetMask; omega
      rw [← hmask_erase, ← isLower_headFence_iff_mask]
      intro u v hv huv
      rcases Finset.mem_erase.mp hv with ⟨hvne, hvI⟩
      have huI : u ∈ I := I.isLower hvI huv
      refine Finset.mem_erase.mpr ⟨?_, huI⟩
      intro hueq
      subst hueq
      have hle := f.2 xlast ⟨v, hvI⟩ huv
      have hxl : (f.1 xlast).val = k := by simp [xlast]
      have hvl : (f.1 ⟨v, hvI⟩).val < k + 1 := by
        have := (f.1 ⟨v, hvI⟩).isLt; omega
      have hveq : (f.1 ⟨v, hvI⟩).val = k := by omega
      have : f.1 ⟨v, hvI⟩ = f.1 xlast := Fin.ext (by omega)
      have := f.1.injective this
      exact hvne (congrArg Subtype.val this)
    let Jof (e : { e : Fin 10 // e ∈ lowCovers }) : OrderIdeal headFence :=
      Classical.choose (hsub_ideal e.1 e.2)
    have hJof (e : { e : Fin 10 // e ∈ lowCovers }) :
        (Jof e).carrier = I.carrier.erase e.1 ∧ (Jof e).rank = k ∧
        idealMask (Jof e) = idealMask I - 2 ^ e.1.val :=
      Classical.choose_spec (hsub_ideal e.1 e.2)
    have hcard_eq : Fintype.card (SubLinExt I) =
        ∑ e : { e : Fin 10 // e ∈ lowCovers }, Fintype.card (SubLinExt (Jof e)) := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun f =>
            let e : { e : Fin 10 // e ∈ lowCovers } := ⟨(f.1.symm ⟨k, by omega⟩).1, hlast_max f⟩
            have hJ := hJof e
            have hmem_iff : ∀ x : Fin 10, x ∈ Jof e ↔ x ≠ e.1 ∧ x ∈ I := fun x => by
              change x ∈ (Jof e).carrier ↔ _
              rw [hJ.1, Finset.mem_erase]; rfl
            let g : { x : Fin 10 // x ∈ Jof e } ≃ Fin (Jof e).rank :=
              { toFun := fun x =>
                  have hxI : x.1 ∈ I := ((hmem_iff x.1).mp x.2).2
                  have hxne : x.1 ≠ e.1 := ((hmem_iff x.1).mp x.2).1
                  have hlt : (f.1 ⟨x.1, hxI⟩).val < (Jof e).rank := by
                    have hlt1 : (f.1 ⟨x.1, hxI⟩).val < k + 1 := by
                      have := (f.1 ⟨x.1, hxI⟩).isLt; omega
                    have hne_k : (f.1 ⟨x.1, hxI⟩).val ≠ k := by
                      intro heq
                      have hfeq : f.1 ⟨x.1, hxI⟩ = ⟨k, by omega⟩ := Fin.ext heq
                      have : (⟨x.1, hxI⟩ : { y // y ∈ I }) = f.1.symm ⟨k, by omega⟩ :=
                        f.1.injective (by simp [hfeq])
                      exact hxne (congrArg Subtype.val this)
                    omega
                  ⟨(f.1 ⟨x.1, hxI⟩).val, hlt⟩
                invFun := fun i =>
                  have hi : i.val < I.rank := by have := i.isLt; omega
                  let y := f.1.symm ⟨i.val, hi⟩
                  have hyne : y.1 ≠ e.1 := by
                    intro heq
                    have hyeq : y = f.1.symm ⟨k, by omega⟩ := Subtype.ext heq
                    have hfeq : (⟨i.val, hi⟩ : Fin I.rank) = ⟨k, by omega⟩ := f.1.symm.injective hyeq
                    have hveq : i.val = k := congrArg Fin.val hfeq
                    have := i.isLt; omega
                  ⟨y.1, (hmem_iff y.1).mpr ⟨hyne, y.2⟩⟩
                left_inv := fun x => by
                  apply Subtype.ext
                  change (f.1.symm (f.1 ⟨x.1, _⟩)).1 = x.1
                  simp
                right_inv := fun i => by
                  apply Fin.ext; dsimp only
                  exact congrArg Fin.val (f.1.apply_symm_apply ⟨i.val, by have := i.isLt; omega⟩) }
            ⟨e, ⟨g, fun x y hxy => f.2 ⟨x.1, ((hmem_iff x.1).mp x.2).2⟩
              ⟨y.1, ((hmem_iff y.1).mp y.2).2⟩ hxy⟩⟩
          invFun := fun ⟨e, g⟩ =>
            have hJ := hJof e
            have heI : e.1 ∈ I := (Finset.mem_filter.mp e.2).2.1
            have hmem_iff : ∀ x : Fin 10, x ∈ Jof e ↔ x ≠ e.1 ∧ x ∈ I := fun x => by
              change x ∈ (Jof e).carrier ↔ _
              rw [hJ.1, Finset.mem_erase]; rfl
            let f : { x : Fin 10 // x ∈ I } ≃ Fin I.rank :=
              { toFun := fun x =>
                  if hxe : x.1 = e.1 then ⟨k, by omega⟩
                  else
                    let i := g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩
                    ⟨i.val, by have := i.isLt; omega⟩
                invFun := fun i =>
                  if hik : i.val = k then ⟨e.1, heI⟩
                  else
                    have hi : i.val < (Jof e).rank := by have := i.isLt; omega
                    let x := g.1.symm ⟨i.val, hi⟩
                    ⟨x.1, ((hmem_iff x.1).mp x.2).2⟩
                left_inv := fun x => by
                  apply Subtype.ext; dsimp only
                  by_cases hxe : x.1 = e.1
                  · simp [hxe]
                  · have hlt : (g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩).val < k := by
                      have := (g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩).isLt; omega
                    have hne : (g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩).val ≠ k := by omega
                    simp only [hxe, ↓reduceDIte, hne]
                    change (g.1.symm (g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩)).1 = x.1
                    simp
                right_inv := fun i => by
                  apply Fin.ext; dsimp only
                  by_cases hik : i.val = k
                  · simp [hik]
                  · have hi : i.val < (Jof e).rank := by have := i.isLt; omega
                    have hne : (g.1.symm ⟨i.val, hi⟩).1 ≠ e.1 := ((hmem_iff _).mp (g.1.symm ⟨i.val, hi⟩).2).1
                    simp only [hik, ↓reduceDIte, hne]
                    exact congrArg Fin.val (g.1.apply_symm_apply ⟨i.val, hi⟩) }
            ⟨f, fun x y hxy => by
              dsimp only [f]
              by_cases hxe : x.1 = e.1
              · by_cases hye : y.1 = e.1
                · simp [hxe, hye]
                · exfalso
                  have hyJ : y.1 ∈ Jof e := (hmem_iff y.1).mpr ⟨hye, y.2⟩
                  have heJ : e.1 ∈ Jof e := (Jof e).isLower hyJ (hxe ▸ hxy)
                  exact ((hmem_iff e.1).mp heJ).1 rfl
              · by_cases hye : y.1 = e.1
                · simp only [Equiv.coe_fn_mk, hxe, hye, ↓reduceDIte]
                  have := (g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩).isLt; omega
                · simp only [Equiv.coe_fn_mk, hxe, hye, ↓reduceDIte]
                  exact g.2 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩
                    ⟨y.1, (hmem_iff y.1).mpr ⟨hye, y.2⟩⟩ hxy⟩
          left_inv := fun f => by
            apply Subtype.ext; ext x
            simp only [Equiv.coe_fn_mk]
            split_ifs with hxe
            · have hxeq : x = f.1.symm ⟨k, by omega⟩ := Subtype.ext hxe
              rw [hxeq]; simp
            · rfl
          right_inv := fun ⟨e, g⟩ => by
            apply Sigma.ext
            · apply Subtype.ext; dsimp only; simp
            · refine subLinExt_heq (congrArg Jof (by apply Subtype.ext; dsimp only; simp)) _ _ fun x h₁ h₂ => ?_
              have hxe : x ≠ e.1 := by
                change x ∈ (Jof e).carrier at h₂
                rw [(hJof e).1] at h₂; exact (Finset.mem_erase.mp h₂).1
              simp [hxe] }
    rw [hcard_eq]
    have hsum_ih : ∑ e : { e : Fin 10 // e ∈ lowCovers }, Fintype.card (SubLinExt (Jof e)) =
        ∑ e ∈ lowCovers, headDP (idealMask I - 2 ^ e.val) := by
      rw [← Finset.sum_attach lowCovers (fun e => headDP (idealMask I - 2 ^ e.val))]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [card_subLinExt_eq_headDP k (Jof e) (hJof e).2.1, (hJof e).2.2]
    rw [hsum_ih]
    have hrec := List.all_eq_true.mp headDP_recurrence_check.2.2 (idealMask I)
      (List.mem_range.mpr (finsetMask_lt I.carrier))
    have hne0 : idealMask I ≠ 0 := by
      intro h0
      have : I.carrier = ∅ := finsetMask_injective (by simpa [idealMask, finsetMask] using h0)
      have : I.rank = 0 := by unfold OrderIdeal.rank; rw [this]; simp
      omega
    have hmaskI : isHeadIdealMask (idealMask I) = true :=
      (isLower_headFence_iff_mask I.carrier).mp I.isLower
    have hcond : (idealMask I == 0 || !isHeadIdealMask (idealMask I)) = false := by
      simp [hne0, hmaskI]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hrec
    rw [hrec]
    have hlist_sum :
        ((List.range 10).map fun e =>
          if (idealMask I / 2 ^ e) % 2 == 1 && isHeadIdealMask (idealMask I - 2 ^ e)
          then headDP (idealMask I - 2 ^ e) else 0).sum =
        ∑ e : Fin 10,
          if (idealMask I / 2 ^ e.val) % 2 == 1 && isHeadIdealMask (idealMask I - 2 ^ e.val)
          then headDP (idealMask I - 2 ^ e.val) else 0 := by
      have hrange : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
        intro n f
        induction n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, Finset.sum_range_succ, ih]
      rw [hrange, ← Fin.sum_univ_eq_sum_range]
    rw [hlist_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [lowCovers, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
    rw [bit_idealMask I e]
    by_cases he : e ∈ I <;> simp [he]

/-- **Exact Linear Extension Count of `headFence`:** `16,451`. -/
theorem card_linearExtension_headFence :
    Fintype.card { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } = 16451 := by
  have htop_rank : (OrderIdeal.top headFence).rank = 10 := rfl
  have htop_mask : idealMask (OrderIdeal.top headFence) = 1023 := by decide +kernel
  have hdp := card_subLinExt_eq_headDP 10 (OrderIdeal.top headFence) htop_rank
  rw [htop_mask, headDP_recurrence_check.2.1] at hdp
  rw [← hdp]
  refine Fintype.card_congr
    { toFun := fun ⟨L, hL⟩ =>
        ⟨{ toFun := fun x => L x.1
           invFun := fun i => ⟨L.symm i, Finset.mem_univ _⟩
           left_inv := fun x => Subtype.ext (L.symm_apply_apply x.1)
           right_inv := fun i => L.apply_symm_apply i },
         fun x y hxy => Fin.le_def.mp (hL x.1 y.1 hxy)⟩
      invFun := fun ⟨f, hf⟩ =>
        ⟨{ toFun := fun x => f ⟨x, Finset.mem_univ _⟩
           invFun := fun i => (f.symm i).1
           left_inv := fun x => congrArg Subtype.val (f.symm_apply_apply ⟨x, Finset.mem_univ _⟩)
           right_inv := fun i => f.apply_symm_apply i },
         fun x y hxy => Fin.le_def.mpr (hf ⟨x, Finset.mem_univ _⟩ ⟨y, Finset.mem_univ _⟩ hxy)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-! ## Section 5: Soundness of `checkAllM1` and `checkAllM2` for `headFence` -/

private def headPrefMask (L : Fin 10 ≃ Fin 10) (k : ℕ) : ℕ :=
  finsetMask (Finset.univ.filter fun x : Fin 10 => (L x).val < k)

private def headPrefUsed (L : Fin 10 ≃ Fin 10) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), 2 ^ headPrefMask L j

private theorem headPrefMask_step (L : Fin 10 ≃ Fin 10) {k : ℕ} (hk : k < 10) :
    headPrefMask L (k + 1) = headPrefMask L k + 2 ^ (L.symm ⟨k, hk⟩).val := by
  unfold headPrefMask
  have hset : (Finset.univ.filter fun x : Fin 10 => (L x).val < k + 1) =
      insert (L.symm ⟨k, hk⟩) (Finset.univ.filter fun x : Fin 10 => (L x).val < k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt
      by_cases heq : (L x).val = k
      · left; exact L.eq_symm_apply.mpr (Fin.ext heq)
      · right; omega
    · rintro (rfl | hlt)
      · simp
      · omega
  have hnot : L.symm ⟨k, hk⟩ ∉ Finset.univ.filter (fun x : Fin 10 => (L x).val < k) := by simp
  rw [hset]
  unfold finsetMask
  rw [Finset.sum_insert hnot, Nat.add_comm]

private theorem headPrefIdeal (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) (k : ℕ) :
    ∃ I : OrderIdeal headFence,
      I.carrier = Finset.univ.filter (fun x : Fin 10 => (L x).val < k) ∧
      idealMask I = headPrefMask L k ∧
      I.rank = min k 10 := by
  let s := Finset.univ.filter (fun x : Fin 10 => (L x).val < k)
  have hlow : ∀ ⦃x y : Fin 10⦄, y ∈ s → headFence.le x y → x ∈ s := by
    intro x y hy hxy
    have hy' : (L y).val < k := (Finset.mem_filter.mp hy).2
    have hle : (L x).val ≤ (L y).val := Fin.le_def.mp (hL x y hxy)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hle hy'⟩
  refine ⟨⟨s, hlow⟩, rfl, rfl, ?_⟩
  unfold OrderIdeal.rank
  have hbij : s.card = (Finset.univ.filter fun i : Fin 10 => i.val < k).card := by
    refine Finset.card_bij (fun x _ => L x)
      (fun x hx => by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
      (fun _ _ _ _ h => L.injective h)
      (fun i hi => ⟨L.symm i, by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hi ⊢
        exact hi, L.apply_symm_apply i⟩)
  rw [hbij]
  have : (Finset.univ.filter fun i : Fin 10 => i.val < k).card = (Finset.range (min k 10)).card := by
    refine Finset.card_bij (fun i _ => i.val)
      (fun i hi => by
        rw [Finset.mem_filter] at hi; rw [Finset.mem_range]
        exact lt_min hi.2 i.isLt)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => by
        rw [Finset.mem_range] at hj
        exact ⟨⟨j, lt_of_lt_of_le hj (Nat.min_le_right k 10)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hj (Nat.min_le_left k 10)⟩, rfl⟩)
  rw [this, Finset.card_range]

private theorem checkAllM1_sound_aux (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    ∀ (rem k : ℕ), k + rem = 10 →
      checkAllM1 rem (headPrefMask L k) (headPrefUsed L k)
        (((List.finRange 10).take k).reverse.map fun i => descAt headDescSpec (L.symm i)) = true →
      checkFailsM1 (orderOfLabel headDescSpec L) (headPrefUsed L 10) = true
  | 0, k, hkr, h => by
    have hk : k = 10 := by omega
    subst hk
    simp only [checkAllM1, List.take_of_length_le (by simp : (List.finRange 10).length ≤ 10),
      ← List.map_reverse, List.reverse_reverse] at h
    exact h
  | rem + 1, k, hkr, h => by
    have hk : k < 10 := by omega
    simp only [checkAllM1, List.all_eq_true] at h
    set e : Fin 10 := L.symm ⟨k, hk⟩
    set d := descAt headDescSpec e
    have hstep := h d (List.getElem_mem _)
    obtain ⟨Ik, hIk_car, hIk_mask, hIk_rank⟩ := headPrefIdeal L hL k
    obtain ⟨Ik1, hIk1_car, hIk1_mask, hIk1_rank⟩ := headPrefIdeal L hL (k + 1)
    have he_not : e ∉ Ik := by change e ∉ Ik.carrier; rw [hIk_car]; simp [e]
    have hIk1_ins : Ik1.carrier = insert e Ik.carrier := by
      rw [hIk1_car, hIk_car]; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        by_cases heq : (L x).val = k
        · left; exact L.eq_symm_apply.mpr (Fin.ext heq)
        · right; omega
      · rintro (rfl | hlt)
        · simp [e]
        · omega
    have hcov : Covers headFence Ik Ik1 :=
      ⟨by rw [hIk1_ins]; exact Finset.subset_insert _ _, by rw [hIk_rank, hIk1_rank]; omega⟩
    have hcan : canAddDesc (headPrefMask L k) d = true := by
      rw [← hIk_mask]; exact (headDescSpec.canAdd_iff Ik e).mpr ⟨he_not, Ik1, hcov, hIk1_ins⟩
    simp only [hcan, ↓reduceIte] at hstep
    have hmask1 : headPrefMask L k + d.1 = headPrefMask L (k + 1) := by
      rw [headPrefMask_step L hk]; dsimp only [d, descAt]; rw [headDescSpec.pow_eq e]
    have hused1 : headPrefUsed L k + Nat.pow 2 (headPrefMask L k + d.1) = headPrefUsed L (k + 1) := by
      rw [hmask1]; unfold headPrefUsed; rw [Finset.sum_range_succ (n := k + 1)]; rfl
    have hrev1 : d :: (((List.finRange 10).take k).reverse.map fun i => descAt headDescSpec (L.symm i)) =
        (((List.finRange 10).take (k + 1)).reverse.map fun i => descAt headDescSpec (L.symm i)) := by
      have htake : (List.finRange 10).take (k + 1) = (List.finRange 10).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    rw [hused1, hmask1, hrev1] at hstep
    exact checkAllM1_sound_aux L hL rem (k + 1) (by omega) hstep

private theorem checkAllM2_sound_aux (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    ∀ (rem k : ℕ), k + rem = 10 →
      checkAllM2 rem (headPrefMask L k)
        (((List.finRange 10).take k).reverse.map fun i => descAt headDescSpec (L.symm i)) = true →
      checkFailsM2 (scanOrderOfLabel headDescSpec .mode2 L) = true
  | 0, k, hkr, h => by
    have hk : k = 10 := by omega
    subst hk
    simp only [checkAllM2, List.take_of_length_le (by simp : (List.finRange 10).length ≤ 10)] at h
    simpa [scanOrderOfLabel, orderOfLabel, List.map_reverse] using h
  | rem + 1, k, hkr, h => by
    have hk : k < 10 := by omega
    simp only [checkAllM2, List.all_eq_true] at h
    set e : Fin 10 := L.symm ⟨k, hk⟩
    set d := descAt headDescSpec e
    have hstep := h d (List.getElem_mem _)
    obtain ⟨Ik, hIk_car, hIk_mask, hIk_rank⟩ := headPrefIdeal L hL k
    obtain ⟨Ik1, hIk1_car, hIk1_mask, hIk1_rank⟩ := headPrefIdeal L hL (k + 1)
    have he_not : e ∉ Ik := by change e ∉ Ik.carrier; rw [hIk_car]; simp [e]
    have hIk1_ins : Ik1.carrier = insert e Ik.carrier := by
      rw [hIk1_car, hIk_car]; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        by_cases heq : (L x).val = k
        · left; exact L.eq_symm_apply.mpr (Fin.ext heq)
        · right; omega
      · rintro (rfl | hlt)
        · simp [e]
        · omega
    have hcov : Covers headFence Ik Ik1 :=
      ⟨by rw [hIk1_ins]; exact Finset.subset_insert _ _, by rw [hIk_rank, hIk1_rank]; omega⟩
    have hcan : canAddDesc (headPrefMask L k) d = true := by
      rw [← hIk_mask]; exact (headDescSpec.canAdd_iff Ik e).mpr ⟨he_not, Ik1, hcov, hIk1_ins⟩
    simp only [hcan, ↓reduceIte] at hstep
    have hmask1 : headPrefMask L k + d.1 = headPrefMask L (k + 1) := by
      rw [headPrefMask_step L hk]; dsimp only [d, descAt]; rw [headDescSpec.pow_eq e]
    have hrev1 : d :: (((List.finRange 10).take k).reverse.map fun i => descAt headDescSpec (L.symm i)) =
        (((List.finRange 10).take (k + 1)).reverse.map fun i => descAt headDescSpec (L.symm i)) := by
      have htake : (List.finRange 10).take (k + 1) = (List.finRange 10).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    rw [hmask1, hrev1] at hstep
    exact checkAllM2_sound_aux L hL rem (k + 1) (by omega) hstep

private theorem headFence_univ_nonempty :
    (Finset.univ : Finset (OrderIdeal headFence)).Nonempty :=
  ⟨OrderIdeal.bot headFence, Finset.mem_univ _⟩

private theorem mode1_chain0_is_pref (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    let start := pickLexMin .mode1 L (Finset.univ.filter (fun I : OrderIdeal headFence =>
      I.rank = minRank Finset.univ headFence_univ_nonempty))
      (exists_mem_minRank Finset.univ headFence_univ_nonempty)
    let res := extendChain .mode1 headFence L start (Finset.univ.erase start)
    start = OrderIdeal.bot headFence ∧
    UsedMatches (headPrefUsed L 10) res.2 ∧
    (∀ I ∈ res.2, 1 ≤ I.rank) := by
  have hmin0 : minRank (Finset.univ : Finset (OrderIdeal headFence)) headFence_univ_nonempty = 0 := by
    apply Nat.eq_zero_of_le_zero
    have := minRank_le (P := headFence) headFence_univ_nonempty (Finset.mem_univ (OrderIdeal.bot headFence))
    simpa using this
  set cands0 := (Finset.univ : Finset (OrderIdeal headFence)).filter (fun I =>
    I.rank = minRank Finset.univ headFence_univ_nonempty)
  have hstart_bot : pickLexMin .mode1 L cands0 (exists_mem_minRank Finset.univ headFence_univ_nonempty) =
      OrderIdeal.bot headFence := by
    refine pickLexMin_eq_of_min .mode1 L _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hmin0]⟩) fun J hJ => ?_
    have hJr : J.rank = 0 := by rw [(Finset.mem_filter.mp hJ).2, hmin0]
    have hJbot : J = OrderIdeal.bot headFence := by
      ext x; simp [Finset.card_eq_zero.mp hJr, OrderIdeal.bot]
    rw [hJbot]
  have hpref_ext : ∀ (rem k : ℕ) (_hkr : k + rem = 10)
      (Ik : OrderIdeal headFence) (_hIk : Ik.carrier = Finset.univ.filter fun x : Fin 10 => (L x).val < k)
      (left : Finset (OrderIdeal headFence)),
      UsedMatches (headPrefUsed L k) left →
      (∀ I : OrderIdeal headFence, k < I.rank → I ∈ left) →
      UsedMatches (headPrefUsed L 10) (extendChain .mode1 headFence L Ik left).2 := by
    intro rem
    induction rem with
    | zero =>
      intro k hkr Ik hIk left hm _
      have hk : k = 10 := by omega
      subst hk
      have hIkrank : Ik.rank = 10 := by
        obtain ⟨I', hI'c, _, hI'r⟩ := headPrefIdeal L hL 10
        have : Ik = I' := OrderIdeal.ext (hIk.trans hI'c.symm)
        rw [this, hI'r]; decide
      have hnoups : ¬ (left.filter (fun J => Covers headFence Ik J)).Nonempty := by
        rintro ⟨J, hJ⟩
        have hcov := (Finset.mem_filter.mp hJ).2
        have := J.rank_le_card; rw [Fintype.card_fin] at this
        have := hcov.2; omega
      have hext : extendChain .mode1 headFence L Ik left = ([Ik], left) := by
        conv_lhs => rw [extendChain_eq]
        simp [hnoups]
      rw [hext]; exact hm
    | succ r ih =>
      intro k hkr Ik hIk left hm hall_gt
      have hk : k < 10 := by omega
      obtain ⟨Ik1, hIk1_car, hIk1_mask, hIk1_rank⟩ := headPrefIdeal L hL (k + 1)
      obtain ⟨Ik0, hIk0_car, _, hIk0_rank⟩ := headPrefIdeal L hL k
      have hIk_eq : Ik = Ik0 := OrderIdeal.ext (hIk.trans hIk0_car.symm)
      have hIk_rank : Ik.rank = k := by rw [hIk_eq, hIk0_rank]; omega
      set e := L.symm ⟨k, hk⟩
      have he_not : e ∉ Ik := by change e ∉ Ik.carrier; rw [hIk]; simp [e]
      have hIk1_ins : Ik1.carrier = insert e Ik.carrier := by
        rw [hIk1_car, hIk]; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases heq : (L x).val = k
          · left; exact L.eq_symm_apply.mpr (Fin.ext heq)
          · right; omega
        · rintro (rfl | hlt)
          · simp [e]
          · omega
      have hcov : Covers headFence Ik Ik1 := ⟨by rw [hIk1_ins]; exact Finset.subset_insert _ _, by
        rw [hIk_rank, hIk1_rank]; omega⟩
      have hIk1_left : Ik1 ∈ left := hall_gt Ik1 (by rw [hIk1_rank]; omega)
      set ups := left.filter (fun J => Covers headFence Ik J)
      have hIk1_ups : Ik1 ∈ ups := Finset.mem_filter.mpr ⟨hIk1_left, hcov⟩
      have hups : ups.Nonempty := ⟨Ik1, hIk1_ups⟩
      have hpick : pickLexMin .mode1 L ups hups = Ik1 := by
        refine pickLexMin_eq_of_min .mode1 L hups hIk1_ups fun J hJ => ?_
        obtain ⟨e', he', hcar'⟩ := covers_iff_exists_insert.mp (Finset.mem_filter.mp hJ).2
        by_cases hee' : e = e'
        · rw [OrderIdeal.ext (by rw [hcar', ← hee', hIk1_ins] : J.carrier = Ik1.carrier)]
        · apply le_of_lt
          rw [modeKey_insert_lt_iff .mode1 L he_not he' hIk1_ins hcar']
          have he'_ge : k ≤ (L e').val := by
            by_contra hlt
            exact he' (by rw [hIk]; simp; omega)
          have hne_val : (L e').val ≠ k := fun heq =>
            hee' (L.eq_symm_apply.mpr (Fin.ext heq)).symm
          simp only [e, Equiv.apply_symm_apply]
          exact Fin.lt_def.mpr (by change k < (L e').val; omega)
      have hext : extendChain .mode1 headFence L Ik left =
          (Ik :: (extendChain .mode1 headFence L Ik1 (left.erase Ik1)).1,
           (extendChain .mode1 headFence L Ik1 (left.erase Ik1)).2) := by
        conv_lhs => rw [extendChain_eq]
        simp [ups, hups, hpick]
      rw [hext]
      have hm1 : UsedMatches (headPrefUsed L (k + 1)) (left.erase Ik1) := by
        have hpu : headPrefUsed L (k + 1) = headPrefUsed L k + 2 ^ idealMask Ik1 := by
          unfold headPrefUsed; rw [Finset.sum_range_succ, hIk1_mask]
        rw [hpu]; exact usedMatches_erase hm hIk1_left
      exact ih (k + 1) (by omega) Ik1 hIk1_car (left.erase Ik1) hm1 fun I hIr =>
        Finset.mem_erase.mpr ⟨fun heq => by subst heq; rw [hIk1_rank] at hIr; omega,
          hall_gt I (by omega)⟩
  refine ⟨hstart_bot, ?_, ?_⟩
  · rw [hstart_bot]
    have hbot_car : (OrderIdeal.bot headFence).carrier =
        Finset.univ.filter (fun x : Fin 10 => (L x).val < 0) := by
      ext x; simp [OrderIdeal.bot]
    have hm0 : UsedMatches (headPrefUsed L 0) (Finset.univ.erase (OrderIdeal.bot headFence)) := by
      have : headPrefUsed L 0 = 0 + 2 ^ idealMask (OrderIdeal.bot headFence) := by
        simp [headPrefUsed, headPrefMask, idealMask_bot, finsetMask]
      rw [this]; exact usedMatches_erase usedMatches_univ (Finset.mem_univ _)
    exact hpref_ext 10 0 rfl (OrderIdeal.bot headFence) hbot_car _ hm0 fun I hIr =>
      Finset.mem_erase.mpr ⟨fun heq => by subst heq; simp at hIr, Finset.mem_univ _⟩
  · intro I hI
    rw [hstart_bot] at hI
    have hspec := extendChain_spec .mode1 headFence L (OrderIdeal.bot headFence)
      (Finset.univ.erase (OrderIdeal.bot headFence)) (Finset.notMem_erase _ _)
    have hIer := hspec.2.2.2.1 hI
    have hne : I ≠ OrderIdeal.bot headFence := (Finset.mem_erase.mp hIer).1
    by_contra hlt
    have hr0 : I.rank = 0 := by omega
    exact hne (by ext x; simp [Finset.card_eq_zero.mp hr0, OrderIdeal.bot])

private theorem head_minimal_iff_lo1_zero (e : Fin 10) :
    Nat.beq (descAt headDescSpec e).2.1 0 = true ↔
      ∃ I : OrderIdeal headFence, I.carrier = {e} := by
  have hcheck : ∀ x : Fin 10, (∃ I : OrderIdeal headFence, I.carrier = {x}) ↔
      isHeadIdealMask (2 ^ x.val) = true := by
    intro x
    have hmask : finsetMask ({x} : Finset (Fin 10)) = 2 ^ x.val := by simp [finsetMask]
    constructor
    · rintro ⟨I, hI⟩
      rw [← hmask, ← hI]; exact (isLower_headFence_iff_mask I.carrier).mp I.isLower
    · intro hm; exact ⟨⟨{x}, (isLower_headFence_iff_mask _).mpr (hmask ▸ hm)⟩, rfl⟩
  rw [hcheck e]
  fin_cases e <;> decide

private theorem head_rank1_singleton (I : OrderIdeal headFence) (hIr : I.rank = 1) :
    ∃ e : Fin 10, I.carrier = {e} ∧ idealMask I = 2 ^ e.val ∧ Nat.beq (descAt headDescSpec e).2.1 0 = true := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hIr
  refine ⟨e, he, by unfold idealMask finsetMask; rw [he]; simp, ?_⟩
  exact (head_minimal_iff_lo1_zero e).mpr ⟨I, he⟩

private theorem checkRank1_sound (mode : LexMode) (L : Fin 10 ≃ Fin 10) :
    ∀ (l : List (Fin 10)) (used : ℕ) (left : Finset (OrderIdeal headFence)),
      UsedMatches used left →
      (∀ I ∈ left, 1 ≤ I.rank) →
      (∀ I ∈ left, I.rank = 1 → ∃ i ∈ l, I.carrier = {L.symm i}) →
      l.Pairwise (fun i j => match mode with | .mode1 => i < j | .mode2 => j < i) →
      match checkRank1 (scanOrderOfLabel headDescSpec mode L)
          (l.map fun i => descAt headDescSpec (L.symm i)) used with
      | none =>
        ∃ c ∈ lcdAux mode headFence L left, c.botRank + c.topRank ≠ 10
      | some used1 =>
        ∃ left1 : Finset (OrderIdeal headFence),
          UsedMatches used1 left1 ∧
          (∀ I ∈ left1, 2 ≤ I.rank) ∧
          (∀ c ∈ lcdAux mode headFence L left1, c ∈ lcdAux mode headFence L left)
  | [], used, left, hm, hge1, hall1, _ => by
    simp only [List.map_nil, checkRank1]
    refine ⟨left, hm, fun I hI => ?_, fun _ hc => hc⟩
    have h1 := hge1 I hI
    have hne1 : I.rank ≠ 1 := by
      intro hr1
      obtain ⟨i, hi, _⟩ := hall1 I hI hr1
      exact List.not_mem_nil hi
    omega
  | a :: rest, used, left, hm, hge1, hall1, hord => by
    rcases List.pairwise_cons.mp hord with ⟨ha_lt, hord_rest⟩
    simp only [List.map_cons, checkRank1]
    set d := descAt headDescSpec (L.symm a)
    have hd1 : d.1 = 2 ^ (L.symm a).val := headDescSpec.pow_eq (L.symm a)
    cases hmin_a : Nat.beq d.2.1 0
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine checkRank1_sound mode L rest used left hm hge1 ?_ hord_rest
      intro I hI hIr
      obtain ⟨i, hi, hcar⟩ := hall1 I hI hIr
      rcases List.mem_cons.mp hi with rfl | hirest
      · exfalso
        have htrue := (head_minimal_iff_lo1_zero (L.symm i)).mpr ⟨I, hcar⟩
        rw [htrue] at hmin_a; exact Bool.noConfusion hmin_a
      · exact ⟨i, hirest, hcar⟩
    · obtain ⟨Ia, hIa_car⟩ := (head_minimal_iff_lo1_zero (L.symm a)).mp hmin_a
      have hIa_mask : idealMask Ia = d.1 := by
        rw [hd1]; unfold idealMask finsetMask; rw [hIa_car]; simp
      have hIa_rank : Ia.rank = 1 := by
        unfold OrderIdeal.rank; rw [hIa_car]; simp
      cases hused : usedBit used d.1
      · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        have hIa_left : Ia ∈ left := by
          have := hm Ia; rw [hIa_mask, hused] at this; simpa using this.symm
        have hne : left.Nonempty := ⟨Ia, hIa_left⟩
        have hmin1 : minRank left hne = 1 := by
          apply le_antisymm
          · rw [← hIa_rank]; exact minRank_le hne hIa_left
          · rcases exists_mem_minRank left hne with ⟨J, hJ⟩
            have := hge1 J (Finset.mem_filter.mp hJ).1
            have := (Finset.mem_filter.mp hJ).2; omega
        set cands := left.filter (fun I => I.rank = minRank left hne)
        have hIa_cands : Ia ∈ cands := Finset.mem_filter.mpr ⟨hIa_left, by rw [hIa_rank, hmin1]⟩
        have hpick : pickLexMin mode L cands (exists_mem_minRank left hne) = Ia := by
          refine pickLexMin_eq_of_min mode L _ hIa_cands fun J hJ => ?_
          have hJl := (Finset.mem_filter.mp hJ).1
          have hJr : J.rank = 1 := by rw [(Finset.mem_filter.mp hJ).2, hmin1]
          obtain ⟨j, hj, hJcar⟩ := hall1 J hJl hJr
          rcases List.mem_cons.mp hj with rfl | hjrest
          · rw [OrderIdeal.ext (hJcar.trans hIa_car.symm)]
          · apply le_of_lt
            have hIa_ins : Ia.carrier = insert (L.symm a) (OrderIdeal.bot headFence).carrier := by
              rw [hIa_car]; simp [OrderIdeal.bot]
            have hJ_ins : J.carrier = insert (L.symm j) (OrderIdeal.bot headFence).carrier := by
              rw [hJcar]; simp [OrderIdeal.bot]
            rw [modeKey_insert_lt_iff mode L (Finset.notMem_empty _) (Finset.notMem_empty _) hIa_ins hJ_ins]
            simpa using ha_lt j hjrest
        have hm_er : UsedMatches (used + 2 ^ idealMask Ia) (left.erase Ia) :=
          usedMatches_erase hm hIa_left
        have hrem_eq : removePow d.1 (scanOrderOfLabel headDescSpec mode L) =
            filterNotIn (idealMask Ia) (scanOrderOfLabel headDescSpec mode L) := by
          rw [hd1]
          cases mode with
          | mode1 =>
            exact removePow_map_singleton headDescSpec L hIa_car (List.finRange 10) (List.nodup_finRange 10)
          | mode2 =>
            simp only [scanOrderOfLabel, orderOfLabel, ← List.map_reverse]
            exact removePow_map_singleton headDescSpec L hIa_car (List.finRange 10).reverse
              (List.nodup_reverse.mpr (List.nodup_finRange 10))
        have hext := extendRem_sound headDescSpec mode L 9 Ia (used + 2 ^ idealMask Ia)
          (left.erase Ia) hm_er (Finset.notMem_erase Ia left) (by omega)
        set res := extendChain mode headFence L Ia (left.erase Ia)
        have hspec := extendChain_spec mode headFence L Ia (left.erase Ia) (Finset.notMem_erase Ia left)
        let ch : SaturatedChain headFence := ⟨res.1, hspec.1, hspec.2.2.1⟩
        have hbot : ch.botRank = 1 := by
          unfold SaturatedChain.botRank SaturatedChain.bot ch
          have hhd : res.1.head hspec.1 = Ia := by
            have := hspec.2.1
            rw [List.head?_eq_some_head hspec.1] at this
            exact Option.some.inj this
          rw [hhd, hIa_rank]
        have hcons : lcdAux mode headFence L left = ch :: lcdAux mode headFence L res.2 := by
          have hc := lcdAux_cons_of_nonempty mode headFence L hne
          simpa [cands, hpick, res, ch] using hc
        dsimp only at hext
        rw [← hrem_eq, hIa_mask, hIa_rank, show (2 : ℕ) ^ d.1 = Nat.pow 2 d.1 from rfl] at hext
        cases htop9 : Nat.beq (extendRem 9 d.1 1 (used + Nat.pow 2 d.1)
            (removePow d.1 (scanOrderOfLabel headDescSpec mode L))).1 9
        · simp only [Bool.not_false, ↓reduceIte]
          refine ⟨ch, by rw [hcons]; exact List.mem_cons_self .., ?_⟩
          have hne9 : ch.topRank ≠ 9 := by
            rw [← hext.1]
            exact decide_eq_false_iff_not.mp (nat_beq_eq_decide _ _ ▸ htop9)
          omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hge1' : ∀ I ∈ res.2, 1 ≤ I.rank := fun I hI =>
            hge1 I (Finset.mem_of_mem_erase (hspec.2.2.2.1 hI))
          have hall1' : ∀ I ∈ res.2, I.rank = 1 → ∃ i ∈ rest, I.carrier = {L.symm i} := by
            intro I hI hIr
            have hIer := hspec.2.2.2.1 hI
            have hIl := Finset.mem_of_mem_erase hIer
            have hIne : I ≠ Ia := (Finset.mem_erase.mp hIer).1
            obtain ⟨i, hi, hcar⟩ := hall1 I hIl hIr
            rcases List.mem_cons.mp hi with rfl | hirest
            · exact absurd (OrderIdeal.ext (hcar.trans hIa_car.symm)) hIne
            · exact ⟨i, hirest, hcar⟩
          have ih := checkRank1_sound mode L rest
            (extendRem 9 d.1 1 (used + Nat.pow 2 d.1)
              (removePow d.1 (scanOrderOfLabel headDescSpec mode L))).2
            res.2 hext.2 hge1' hall1' hord_rest
          cases hrec : checkRank1 (scanOrderOfLabel headDescSpec mode L)
              (rest.map fun i => descAt headDescSpec (L.symm i))
              (extendRem 9 d.1 1 (used + Nat.pow 2 d.1)
                (removePow d.1 (scanOrderOfLabel headDescSpec mode L))).2 with
          | none =>
            rw [hrec] at ih
            obtain ⟨c, hc, hbad⟩ := ih
            exact ⟨c, by rw [hcons]; exact List.mem_cons_of_mem ch hc, hbad⟩
          | some used1 =>
            rw [hrec] at ih
            obtain ⟨left1, hm1, hge2, hsub⟩ := ih
            exact ⟨left1, hm1, hge2, fun c hc => by
              rw [hcons]; exact List.mem_cons_of_mem ch (hsub c hc)⟩
      · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hIa_not : Ia ∉ left := by
          have := hm Ia; rw [hIa_mask, hused] at this
          exact of_decide_eq_true this.symm
        refine checkRank1_sound mode L rest used left hm hge1 ?_ hord_rest
        intro I hI hIr
        obtain ⟨i, hi, hcar⟩ := hall1 I hI hIr
        rcases List.mem_cons.mp hi with rfl | hirest
        · exact absurd (OrderIdeal.ext (hcar.trans hIa_car.symm) ▸ hI) hIa_not
        · exact ⟨i, hirest, hcar⟩

private theorem headByRank24_exact :
    ∀ k (hk : k < headByRank24.length) (m : ℕ),
      m ∈ headByRank24[k]'hk ↔
        ∃ I : OrderIdeal headFence, I.rank = 2 + k ∧ idealMask I = m := by
  have hdec :
      (List.range 3).all (fun k =>
        (List.range 1024).all fun m =>
          decide ((m ∈ headByRank24.getD k []) ↔
            (isHeadIdealMask m = true ∧ popcount10 m = 2 + k))) = true := by
    decide +kernel
  intro k hk m
  have hk3 : k < 3 := hk
  have hall_m := List.all_eq_true.mp hdec k (List.mem_range.mpr hk3)
  constructor
  · intro hmem
    have hlt : m < 1024 := by
      have hbound : headByRank24.all (fun b => b.all fun x => decide (x < 1024)) = true := by
        decide +kernel
      exact decide_eq_true_eq.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hbound (headByRank24[k]'hk) (List.getElem_mem hk)) m hmem)
    have hiff := decide_eq_true_eq.mp (List.all_eq_true.mp hall_m m (List.mem_range.mpr hlt))
    have hmem' : m ∈ headByRank24.getD k [] := by simpa [List.getD_eq_getElem?_getD, hk] using hmem
    obtain ⟨hmask, hpop⟩ := hiff.mp hmem'
    let I := headMaskEquiv.symm ⟨⟨m, hlt⟩, hmask⟩
    have hIm : idealMask I = m := finsetMask_maskToFinset hlt
    refine ⟨I, ?_, hIm⟩
    rw [← hpop, ← hIm]; unfold idealMask; rw [popcount10_finsetMask]; rfl
  · rintro ⟨I, hIr, rfl⟩
    have hlt : idealMask I < 1024 := finsetMask_lt I.carrier
    have hiff := decide_eq_true_eq.mp (List.all_eq_true.mp hall_m (idealMask I) (List.mem_range.mpr hlt))
    have hmem' : idealMask I ∈ headByRank24.getD k [] :=
      hiff.mpr ⟨(isLower_headFence_iff_mask I.carrier).mp I.isLower, by
        unfold idealMask; rw [popcount10_finsetMask]; exact hIr⟩
    simpa [List.getD_eq_getElem?_getD, hk] using hmem'

private theorem checkFailsSCDAux_sound (mode : LexMode) (L : Fin 10 ≃ Fin 10) :
    ∀ (fuel : ℕ) (r : ℕ) (curKeyed : List (ℕ × ℕ)) (restBuckets : List (List ℕ))
      (used : ℕ) (left : Finset (OrderIdeal headFence)),
      UsedMatches used left →
      (∀ I ∈ left, r ≤ I.rank) →
      KeyedBucketMatches L left r curKeyed →
      (∀ k (hk : k < restBuckets.length) (m : ℕ),
        m ∈ restBuckets[k]'hk ↔ ∃ I : OrderIdeal headFence, I.rank = r + 1 + k ∧ idealMask I = m) →
      checkFailsSCDAux (mode == .mode1) (orderOfLabel headDescSpec L)
        (scanOrderOfLabel headDescSpec mode L) fuel r curKeyed restBuckets used = true →
      ∃ c ∈ lcdAux mode headFence L left, c.botRank + c.topRank ≠ 10
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [checkFailsSCDAux] at h
  | fuel + 1, r, curKeyed, restBuckets, used, left, hm, hge, hk, hrest, htrue => by
    unfold checkFailsSCDAux at htrue
    have hfn := findNextRank_sound headDescSpec mode L hm restBuckets r curKeyed hge hk hrest
    cases hres : findNextRank (mode == .mode1) (orderOfLabel headDescSpec L) used r curKeyed restBuckets with
    | none => rw [hres] at htrue; exact Bool.noConfusion htrue
    | some tup =>
      rcases tup with ⟨r', startM, remKeyed, restBuckets'⟩
      rw [hres] at hfn htrue
      rcases hfn with ⟨hne, hr', _, hstartM, hge', hremK, hrest'⟩
      set cands := left.filter (fun I => I.rank = minRank left hne)
      set hcands := exists_mem_minRank left hne
      set start := pickLexMin mode L cands hcands
      have hstart_mem : start ∈ left := (Finset.mem_filter.mp (pickLexMin_mem mode L cands hcands)).1
      have hstart_rank : start.rank = r' := by
        rw [hr']; exact (Finset.mem_filter.mp (pickLexMin_mem mode L cands hcands)).2
      have hstartM_eq : startM = idealMask start := by subst hr'; exact hstartM
      have hm_er : UsedMatches (used + 2 ^ idealMask start) (left.erase start) :=
        usedMatches_erase hm hstart_mem
      have hext := extendRem_sound headDescSpec mode L (10 - start.rank) start (used + 2 ^ idealMask start)
        (left.erase start) hm_er (Finset.notMem_erase start left) le_rfl
      set res := extendChain mode headFence L start (left.erase start)
      have hspec := extendChain_spec mode headFence L start (left.erase start) (Finset.notMem_erase start left)
      let ch : SaturatedChain headFence := ⟨res.1, hspec.1, hspec.2.2.1⟩
      have hbot : ch.botRank = r' := by
        unfold SaturatedChain.botRank SaturatedChain.bot ch
        have hhd : res.1.head hspec.1 = start := by
          have := hspec.2.1
          rw [List.head?_eq_some_head hspec.1] at this
          exact Option.some.inj this
        rw [hhd, hstart_rank]
      have hcons : lcdAux mode headFence L left = ch :: lcdAux mode headFence L res.2 := by
        have hc := lcdAux_cons_of_nonempty mode headFence L hne
        simpa [cands, start, res, ch] using hc
      dsimp only at hext htrue
      rw [hstart_rank, ← hstartM_eq, show (2 : ℕ) ^ startM = Nat.pow 2 startM from rfl] at hext
      cases hsum10 : Nat.beq (r' + (extendRem (10 - r') startM r' (used + Nat.pow 2 startM)
          (filterNotIn startM (scanOrderOfLabel headDescSpec mode L))).1) 10
      · refine ⟨ch, by rw [hcons]; exact List.mem_cons_self .., ?_⟩
        have hne10 : r' + (extendRem (10 - r') startM r' (used + Nat.pow 2 startM)
            (filterNotIn startM (scanOrderOfLabel headDescSpec mode L))).1 ≠ 10 :=
          decide_eq_false_iff_not.mp (nat_beq_eq_decide _ _ ▸ hsum10)
        rw [hbot, ← hext.1]; exact hne10
      · rw [hsum10] at htrue
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htrue
        have hge_res2 : ∀ I ∈ res.2, r' ≤ I.rank := fun I hI =>
          hge' I (Finset.mem_of_mem_erase (hspec.2.2.2.1 hI))
        have hremK_res2 : KeyedBucketMatches L res.2 r' remKeyed := by
          have hremK' : KeyedBucketMatches L (left.erase start) r' remKeyed := by
            subst hr'; exact hremK
          exact ⟨hremK'.1, fun I hI hIr => hremK'.2 I (hspec.2.2.2.1 hI) hIr⟩
        obtain ⟨c, hc, hbad⟩ := checkFailsSCDAux_sound mode L fuel r' remKeyed restBuckets'
          (extendRem (10 - r') startM r' (used + Nat.pow 2 startM)
            (filterNotIn startM (scanOrderOfLabel headDescSpec mode L))).2
          res.2 hext.2 hge_res2 hremK_res2 hrest' htrue
        exact ⟨c, by rw [hcons]; exact List.mem_cons_of_mem ch hc, hbad⟩

private theorem headByRank24_tail_exact :
    ∀ k (hk : k < headByRank24.tail.length) (m : ℕ),
      m ∈ headByRank24.tail[k]'hk ↔
        ∃ I : OrderIdeal headFence, I.rank = 2 + 1 + k ∧ idealMask I = m := by
  intro k hk m
  have h := headByRank24_exact (k + 1) (by simp [headByRank24] at hk ⊢; omega) m
  have hget : headByRank24.tail[k]'hk = headByRank24[k + 1]'(by simp [headByRank24] at hk ⊢; omega) := by
    simp [headByRank24]
  rw [hget, h]
  have heq : 2 + (k + 1) = 2 + 1 + k := by omega
  rw [heq]

/-- Soundness of `checkAllM1`: a `true` result refutes SCD, BCD, TCD, and NCD for every linear
extension of `headFence` under Mode 1 (Elizalde–Sagan printed reading). -/
theorem refutation_mode1_of_checkAllM1 (hall : checkAllM1 10 0 1 [] = true)
    (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    ¬ IsSCD (lcd .mode1 headFence L) ∧ ¬ IsBCD (lcd .mode1 headFence L) ∧
    ¬ IsTCD (lcd .mode1 headFence L) ∧ ¬ IsNCD (lcd .mode1 headFence L) := by
  have h0 : headPrefMask L 0 = 0 := by simp [headPrefMask, finsetMask]
  have hu0 : headPrefUsed L 0 = 1 := by simp [headPrefUsed, h0]
  have hchk : checkFailsM1 (orderOfLabel headDescSpec L) (headPrefUsed L 10) = true :=
    checkAllM1_sound_aux L hL 10 0 rfl (by simpa [h0, hu0] using hall)
  have hnot_scd : ¬ IsSCD (lcd .mode1 headFence L) := by
    intro hscd
    have hcons0 := lcdAux_cons_of_nonempty .mode1 headFence L headFence_univ_nonempty
    have hch0 := mode1_chain0_is_pref L hL
    set start0 := pickLexMin .mode1 L (Finset.univ.filter (fun I : OrderIdeal headFence =>
      I.rank = minRank Finset.univ headFence_univ_nonempty))
      (exists_mem_minRank Finset.univ headFence_univ_nonempty)
    set res0 := extendChain .mode1 headFence L start0 (Finset.univ.erase start0)
    have hspec0 := extendChain_spec .mode1 headFence L start0 (Finset.univ.erase start0) (Finset.notMem_erase _ _)
    let ch0 : SaturatedChain headFence := ⟨res0.1, hspec0.1, hspec0.2.2.1⟩
    have hcons0' : lcdAux .mode1 headFence L Finset.univ = ch0 :: lcdAux .mode1 headFence L res0.2 := by
      simpa [start0, res0, ch0] using hcons0
    have hall1 : ∀ I ∈ res0.2, I.rank = 1 → ∃ i ∈ List.finRange 10, I.carrier = {L.symm i} := by
      intro I _ hIr
      obtain ⟨e, he, _, _⟩ := head_rank1_singleton I hIr
      exact ⟨L e, List.mem_finRange _, by simpa using he⟩
    have hr1 := checkRank1_sound .mode1 L (List.finRange 10) (headPrefUsed L 10) res0.2
      hch0.2.1 hch0.2.2 hall1 (List.pairwise_lt_finRange 10)
    unfold checkFailsM1 at hchk
    change (match checkRank1 (scanOrderOfLabel headDescSpec .mode1 L)
        ((List.finRange 10).map fun i => descAt headDescSpec (L.symm i)) (headPrefUsed L 10) with
      | none => true
      | some used1 => _) = true at hchk
    cases hcr1 : checkRank1 (scanOrderOfLabel headDescSpec .mode1 L)
        ((List.finRange 10).map fun i => descAt headDescSpec (L.symm i)) (headPrefUsed L 10) with
    | none =>
      rw [hcr1] at hr1
      obtain ⟨c, hc, hbad⟩ := hr1
      have hsum := hscd c (by change c ∈ lcdAux .mode1 headFence L Finset.univ; rw [hcons0']; exact List.mem_cons_of_mem ch0 hc)
      rw [Fintype.card_fin] at hsum; exact hbad hsum
    | some used1 =>
      rw [hcr1] at hr1 hchk
      obtain ⟨left1, hm1, hge2, hsub1⟩ := hr1
      have hraw2 : ∀ m : ℕ, m ∈ ([3, 9, 33, 40, 129, 136, 160, 384] : List ℕ) ↔
          ∃ I : OrderIdeal headFence, I.rank = 2 ∧ idealMask I = m := by
        intro m; simpa [headByRank24] using headByRank24_exact 0 (by decide) m
      have hk2 := keyBucket_matches headDescSpec L hm1 2 _ hraw2
      obtain ⟨c, hc, hbad⟩ := checkFailsSCDAux_sound .mode1 L 16 2
        (keyBucket (orderOfLabel headDescSpec L) used1 [3, 9, 33, 40, 129, 136, 160, 384])
        headByRank24.tail used1 left1 hm1 hge2 hk2 headByRank24_tail_exact hchk
      have hsum := hscd c (by
        change c ∈ lcdAux .mode1 headFence L Finset.univ
        rw [hcons0']; exact List.mem_cons_of_mem ch0 (hsub1 c hc))
      rw [Fintype.card_fin] at hsum; exact hbad hsum
  have heq := headFence_equiv_cd_classes (lcd .mode1 headFence L)
  exact ⟨hnot_scd, fun h => hnot_scd (heq.1.mp h), fun h => hnot_scd (heq.2.1.mp h),
    fun h => hnot_scd (heq.2.2.mp h)⟩

/-- Soundness of `checkAllM2`: a `true` result refutes SCD, BCD, TCD, and NCD for every linear
extension of `headFence` under Mode 2 (genuine 0/1-word reading, per `ERRATA.md`). -/
theorem refutation_mode2_of_checkAllM2 (hall : checkAllM2 10 0 [] = true)
    (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    ¬ IsSCD (lcd .mode2 headFence L) ∧ ¬ IsBCD (lcd .mode2 headFence L) ∧
    ¬ IsTCD (lcd .mode2 headFence L) ∧ ¬ IsNCD (lcd .mode2 headFence L) := by
  have h0 : headPrefMask L 0 = 0 := by simp [headPrefMask, finsetMask]
  have hchk : checkFailsM2 (scanOrderOfLabel headDescSpec .mode2 L) = true :=
    checkAllM2_sound_aux L hL 10 0 rfl (by simpa [h0] using hall)
  have hnot_scd : ¬ IsSCD (lcd .mode2 headFence L) := by
    intro hscd
    have hcons0 := lcdAux_cons_of_nonempty .mode2 headFence L headFence_univ_nonempty
    have hmin0 : minRank (Finset.univ : Finset (OrderIdeal headFence)) headFence_univ_nonempty = 0 := by
      apply Nat.eq_zero_of_le_zero
      have := minRank_le (P := headFence) headFence_univ_nonempty (Finset.mem_univ (OrderIdeal.bot headFence))
      simpa using this
    set cands0 := (Finset.univ : Finset (OrderIdeal headFence)).filter (fun I =>
      I.rank = minRank Finset.univ headFence_univ_nonempty)
    have hstart0 : pickLexMin .mode2 L cands0 (exists_mem_minRank Finset.univ headFence_univ_nonempty) =
        OrderIdeal.bot headFence := by
      refine pickLexMin_eq_of_min .mode2 L _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hmin0]⟩) fun J hJ => ?_
      have hJr : J.rank = 0 := by rw [(Finset.mem_filter.mp hJ).2, hmin0]
      have : J = OrderIdeal.bot headFence := by ext x; simp [Finset.card_eq_zero.mp hJr, OrderIdeal.bot]
      rw [this]
    set res0 := extendChain .mode2 headFence L (OrderIdeal.bot headFence)
      (Finset.univ.erase (OrderIdeal.bot headFence))
    have hspec0 := extendChain_spec .mode2 headFence L (OrderIdeal.bot headFence)
      (Finset.univ.erase (OrderIdeal.bot headFence)) (Finset.notMem_erase _ _)
    let ch0 : SaturatedChain headFence := ⟨res0.1, hspec0.1, hspec0.2.2.1⟩
    have hbot0 : ch0.botRank = 0 := by
      unfold SaturatedChain.botRank SaturatedChain.bot ch0
      have hhd : res0.1.head hspec0.1 = OrderIdeal.bot headFence := by
        have := hspec0.2.1
        rw [List.head?_eq_some_head hspec0.1] at this
        exact Option.some.inj this
      rw [hhd, OrderIdeal.rank_bot]
    have hcons0' : lcdAux .mode2 headFence L Finset.univ = ch0 :: lcdAux .mode2 headFence L res0.2 := by
      simpa [cands0, hstart0, res0, ch0] using hcons0
    have hfilt0 : filterNotIn 0 (scanOrderOfLabel headDescSpec .mode2 L) =
        scanOrderOfLabel headDescSpec .mode2 L := by
      have : ∀ ls : List ElemDesc, filterNotIn 0 ls = ls := by
        intro ls; induction ls with
        | nil => rfl
        | cons d tl ih =>
          unfold filterNotIn
          have h0 : Nat.beq (Nat.mod (Nat.div 0 d.1) 2) 0 = true := by
            change Nat.beq ((0 / d.1) % 2) 0 = true; simp
          rw [h0]; simp [ih]
      exact this _
    have hm0 : UsedMatches 1 (Finset.univ.erase (OrderIdeal.bot headFence)) := by
      have := usedMatches_erase (usedMatches_univ (P := headFence)) (Finset.mem_univ (OrderIdeal.bot headFence))
      simpa [idealMask_bot] using this
    have hext0 := extendRem_sound headDescSpec .mode2 L 10 (OrderIdeal.bot headFence) 1
      (Finset.univ.erase (OrderIdeal.bot headFence)) hm0 (Finset.notMem_erase _ _) (by omega)
    dsimp only at hext0
    rw [idealMask_bot, OrderIdeal.rank_bot, hfilt0] at hext0
    unfold checkFailsM2 at hchk
    dsimp only at hchk
    cases htop0 : Nat.beq (extendRem 10 0 0 1 (scanOrderOfLabel headDescSpec .mode2 L)).1 10
    · have hne10 : ch0.topRank ≠ 10 := by
        rw [← hext0.1]
        exact decide_eq_false_iff_not.mp (nat_beq_eq_decide _ _ ▸ htop0)
      have hbad : ch0.botRank + ch0.topRank ≠ 10 := by rw [hbot0]; omega
      have hsum := hscd ch0 (by change ch0 ∈ lcdAux .mode2 headFence L Finset.univ; rw [hcons0']; exact List.mem_cons_self ..)
      rw [Fintype.card_fin] at hsum; exact hbad hsum
    · rw [htop0] at hchk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hge1 : ∀ I ∈ res0.2, 1 ≤ I.rank := by
        intro I hI
        have hne_bot : I ≠ OrderIdeal.bot headFence := (Finset.mem_erase.mp (hspec0.2.2.2.1 hI)).1
        by_contra hlt
        have hr0 : I.rank = 0 := by omega
        exact hne_bot (by ext x; simp [Finset.card_eq_zero.mp hr0, OrderIdeal.bot])
      have hall1 : ∀ I ∈ res0.2, I.rank = 1 → ∃ i ∈ (List.finRange 10).reverse, I.carrier = {L.symm i} := by
        intro I _ hIr
        obtain ⟨e, he, _, _⟩ := head_rank1_singleton I hIr
        exact ⟨L e, by simp, by simpa using he⟩
      have hmap_rev : scanOrderOfLabel headDescSpec .mode2 L =
          (List.finRange 10).reverse.map (fun i => descAt headDescSpec (L.symm i)) := by
        simp [scanOrderOfLabel, orderOfLabel, List.map_reverse]
      have hrev_rev : (scanOrderOfLabel headDescSpec .mode2 L).reverse = orderOfLabel headDescSpec L := by
        simp [scanOrderOfLabel]
      have hr1 := checkRank1_sound .mode2 L (List.finRange 10).reverse
        (extendRem 10 0 0 1 (scanOrderOfLabel headDescSpec .mode2 L)).2 res0.2
        hext0.2 hge1 hall1 (List.pairwise_reverse.mpr (List.pairwise_lt_finRange 10))
      rw [← hmap_rev] at hr1
      cases hcr1 : checkRank1 (scanOrderOfLabel headDescSpec .mode2 L)
          (scanOrderOfLabel headDescSpec .mode2 L)
          (extendRem 10 0 0 1 (scanOrderOfLabel headDescSpec .mode2 L)).2 with
      | none =>
        rw [hcr1] at hr1
        obtain ⟨c, hc, hbad⟩ := hr1
        have hsum := hscd c (by change c ∈ lcdAux .mode2 headFence L Finset.univ; rw [hcons0']; exact List.mem_cons_of_mem ch0 hc)
        rw [Fintype.card_fin] at hsum; exact hbad hsum
      | some used1 =>
        rw [hcr1] at hr1 hchk
        dsimp only at hchk
        rw [hrev_rev] at hchk
        obtain ⟨left1, hm1, hge2, hsub1⟩ := hr1
        have hraw2 : ∀ m : ℕ, m ∈ ([3, 9, 33, 40, 129, 136, 160, 384] : List ℕ) ↔
            ∃ I : OrderIdeal headFence, I.rank = 2 ∧ idealMask I = m := by
          intro m; simpa [headByRank24] using headByRank24_exact 0 (by decide) m
        have hk2 := keyBucket_matches headDescSpec L hm1 2 _ hraw2
        obtain ⟨c, hc, hbad⟩ := checkFailsSCDAux_sound .mode2 L 16 2
          (keyBucket (orderOfLabel headDescSpec L) used1 [3, 9, 33, 40, 129, 136, 160, 384])
          headByRank24.tail used1 left1 hm1 hge2 hk2 headByRank24_tail_exact hchk
        have hsum := hscd c (by
          change c ∈ lcdAux .mode2 headFence L Finset.univ
          rw [hcons0']; exact List.mem_cons_of_mem ch0 (hsub1 c hc))
        rw [Fintype.card_fin] at hsum; exact hbad hsum
  have heq := headFence_equiv_cd_classes (lcd .mode2 headFence L)
  exact ⟨hnot_scd, fun h => hnot_scd (heq.1.mp h), fun h => hnot_scd (heq.2.1.mp h),
    fun h => hnot_scd (heq.2.2.mp h)⟩

/-! ## Section 6: MSS Conjecture 6.2 Survival Witness at `headFence` -/

/-- Complete rank-bucket table (`r = 0..10`) of `L(headFence)`. -/
def headByRankAll : List (List ℕ) :=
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

private theorem headByRankAll_exact :
    ∀ r (hr : r < headByRankAll.length) (m : ℕ),
      m ∈ headByRankAll[r]'hr ↔ ∃ I : OrderIdeal headFence, I.rank = r ∧ idealMask I = m := by
  have hdec :
      (List.range 11).all (fun r =>
        (List.range 1024).all fun m =>
          decide ((m ∈ headByRankAll.getD r []) ↔
            (isHeadIdealMask m = true ∧ popcount10 m = r))) = true := by
    decide +kernel
  intro r hr m
  have hr11 : r < 11 := hr
  have hall_m := List.all_eq_true.mp hdec r (List.mem_range.mpr hr11)
  constructor
  · intro hmem
    have hlt : m < 1024 := by
      have hbound : headByRankAll.all (fun b => b.all fun x => decide (x < 1024)) = true := by
        decide +kernel
      exact decide_eq_true_eq.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hbound (headByRankAll[r]'hr) (List.getElem_mem hr)) m hmem)
    have hiff := decide_eq_true_eq.mp (List.all_eq_true.mp hall_m m (List.mem_range.mpr hlt))
    have hmem' : m ∈ headByRankAll.getD r [] := by simpa [List.getD_eq_getElem?_getD, hr] using hmem
    obtain ⟨hmask, hpop⟩ := hiff.mp hmem'
    let I := headMaskEquiv.symm ⟨⟨m, hlt⟩, hmask⟩
    have hIm : idealMask I = m := finsetMask_maskToFinset hlt
    refine ⟨I, ?_, hIm⟩
    rw [← hpop, ← hIm]; unfold idealMask; rw [popcount10_finsetMask]; rfl
  · rintro ⟨I, hIr, rfl⟩
    have hlt : idealMask I < 1024 := finsetMask_lt I.carrier
    have hiff := decide_eq_true_eq.mp (List.all_eq_true.mp hall_m (idealMask I) (List.mem_range.mpr hlt))
    have hmem' : idealMask I ∈ headByRankAll.getD r [] :=
      hiff.mpr ⟨(isLower_headFence_iff_mask I.carrier).mp I.isLower, by
        unfold idealMask; rw [popcount10_finsetMask]; exact hIr⟩
    simpa [List.getD_eq_getElem?_getD, hr] using hmem'

/-- Helper constructing an equivalence `Fin n ≃ Fin n` from explicit forward and inverse lists. -/
def mkEquivFromLists {n : ℕ} (fwd inv : List (Fin n))
    (hl : (List.finRange n).all (fun e => decide (inv.getD (fwd.getD e.val e).val (fwd.getD e.val e) = e)) = true)
    (hr : (List.finRange n).all (fun i => decide (fwd.getD (inv.getD i.val i).val (inv.getD i.val i) = i)) = true) :
    Fin n ≃ Fin n where
  toFun e := fwd.getD e.val e
  invFun i := inv.getD i.val i
  left_inv e := decide_eq_true_eq.mp (List.all_eq_true.mp hl e (List.mem_finRange e))
  right_inv i := decide_eq_true_eq.mp (List.all_eq_true.mp hr i (List.mem_finRange i))

/-- Non-linear-extension witness labeling `x1,x2,x3,x5,x7,x8,x4,x9,x10,x6`
(0-based element order `[0, 1, 2, 4, 6, 7, 3, 8, 9, 5]`) for MSS Conjecture 6.2 at `headFence`. -/
def headWitnessLabeling : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists
    [(0 : Fin 10), 1, 2, 6, 3, 9, 4, 5, 7, 8]
    [(0 : Fin 10), 1, 2, 4, 6, 7, 3, 8, 9, 5]
    rfl rfl

/-- First lexicographic linear extension of `headFence`:
`[x_1, x_2, x_4, x_3, x_6, x_5, x_8, x_7, x_9, x_10]` (0-based `[0, 1, 3, 2, 5, 4, 7, 6, 8, 9]`). -/
def headFirstExt : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists
    [(0 : Fin 10), 1, 3, 2, 5, 4, 7, 6, 8, 9]
    [(0 : Fin 10), 1, 3, 2, 5, 4, 7, 6, 8, 9]
    rfl rfl

/-- Optimal Mode-1 linear extension `L_best` of `headFence`:
`[x_1, x_2, x_4, x_3, x_8, x_6, x_7, x_5, x_9, x_10]` (0-based `[0, 1, 3, 2, 7, 5, 6, 4, 8, 9]`). -/
def headBestExt : Fin 10 ≃ Fin 10 :=
  mkEquivFromLists
    [(0 : Fin 10), 1, 3, 2, 7, 5, 6, 4, 8, 9]
    [(0 : Fin 10), 1, 3, 2, 7, 5, 6, 4, 8, 9]
    rfl rfl

/-- `headWitnessLabeling` is NOT a linear extension of `headFence`. -/
theorem headWitness_not_linearExtension :
    ¬ IsLinearExtension headFence headWitnessLabeling := by
  intro hL
  have hle : headFence.le ⟨3, by decide⟩ ⟨2, by decide⟩ :=
    fenceLe_of_coverEdge (Or.inr ⟨rfl, headFence_edgeUp_vals.2.2.1⟩)
  exact absurd (hL _ _ hle) (by decide)

/-- **MSS Conjecture 6.2 Survival Witness at `headFence`:**
`headWitnessLabeling` is not a linear extension yet its Mode-1 LCD is an SCD and NCD with `19` chains. -/
theorem headWitness_mode1_scd_ncd :
    IsSCD (lcd .mode1 headFence headWitnessLabeling) ∧
    IsNCD (lcd .mode1 headFence headWitnessLabeling) ∧
    (lcd .mode1 headFence headWitnessLabeling).chains.length = 19 := by
  have hrun := runFullLCD_sound headDescSpec .mode1 headWitnessLabeling headByRankAll 105
    rfl (by rw [card_orderIdeal_headFence]) headByRankAll_exact
  have hcheck :
      let ivs := runFullLCD true 10 headByRankAll (orderOfLabel headDescSpec headWitnessLabeling) 105
      ivs.all (fun p => decide (p.1 + p.2 = 10)) = true ∧ ivs.length = 19 := by
    decide +kernel
  have hscd : IsSCD (lcd .mode1 headFence headWitnessLabeling) := by
    intro c hc
    have hmem : (c.botRank, c.topRank) ∈
        runFullLCD true 10 headByRankAll (orderOfLabel headDescSpec headWitnessLabeling) 105 := by
      rw [show (true : Bool) = (LexMode.mode1 == .mode1) from rfl, hrun]
      exact List.mem_map_of_mem hc
    rw [Fintype.card_fin]
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hcheck.1 _ hmem)
  have hlen : (lcd .mode1 headFence headWitnessLabeling).chains.length = 19 := by
    have := congrArg List.length hrun
    simp only [List.length_map] at this
    rw [← this]; exact hcheck.2
  exact ⟨hscd, hscd.isNCD, hlen⟩

/-! ## Section 7: Mode 1 vs Mode 2 Separation at `F(3, 2, 2, 3)` (`ERRATA.md` #1 & #3) -/

/-- The four-part fence composition `α = (3, 2, 2, 3)` (`n = 11`, `97` ideals). -/
def f3223Alpha : List ℕ := [3, 2, 2, 3]

/-- The 11-element fence `F(3, 2, 2, 3)`: `0 < 1 < 2 < 3 > 4 > 5 < 6 < 7 > 8 > 9 > 10`. -/
abbrev f3223Fence : FinPoset (Fin 11) := fencePoset f3223Alpha

/-- Element descriptors for `f3223Fence`. -/
def f3223Descs : List ElemDesc :=
  [ (1, 0, 0), (2, 1, 0), (4, 2, 0), (8, 4, 16), (16, 32, 0), (32, 0, 0),
    (64, 32, 0), (128, 64, 256), (256, 512, 0), (512, 1024, 0), (1024, 0, 0) ]

/-- Exact downward-closed bitmask predicate for `f3223Fence` (`m < 2048`). -/
def isF3223IdealMask (m : ℕ) : Bool :=
  Nat.blt m 2048 &&
  (!Nat.beq ((m / 2) % 2) 1 || Nat.beq (m % 2) 1) &&
  (!Nat.beq ((m / 4) % 2) 1 || Nat.beq ((m / 2) % 2) 1) &&
  (!Nat.beq ((m / 8) % 2) 1 || (Nat.beq ((m / 4) % 2) 1 && Nat.beq ((m / 16) % 2) 1)) &&
  (!Nat.beq ((m / 16) % 2) 1 || Nat.beq ((m / 32) % 2) 1) &&
  (!Nat.beq ((m / 64) % 2) 1 || Nat.beq ((m / 32) % 2) 1) &&
  (!Nat.beq ((m / 128) % 2) 1 || (Nat.beq ((m / 64) % 2) 1 && Nat.beq ((m / 256) % 2) 1)) &&
  (!Nat.beq ((m / 256) % 2) 1 || Nat.beq ((m / 512) % 2) 1) &&
  (!Nat.beq ((m / 512) % 2) 1 || Nat.beq ((m / 1024) % 2) 1)

/-- Popcount of an 11-bit integer. -/
def popcount11 (m : ℕ) : ℕ :=
  popcount10 m + ((m / 1024) % 2)

private theorem popcount11_finsetMask (s : Finset (Fin 11)) :
    popcount11 (finsetMask s) = s.card := by
  have hsum : s.card = ∑ x : Fin 11, if x ∈ s then 1 else 0 := by simp
  have huniv : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hsum, huniv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  unfold popcount11 popcount10
  have h0 := bit_finsetMask s ⟨0, by omega⟩; have h1 := bit_finsetMask s ⟨1, by omega⟩
  have h2 := bit_finsetMask s ⟨2, by omega⟩; have h3 := bit_finsetMask s ⟨3, by omega⟩
  have h4 := bit_finsetMask s ⟨4, by omega⟩; have h5 := bit_finsetMask s ⟨5, by omega⟩
  have h6 := bit_finsetMask s ⟨6, by omega⟩; have h7 := bit_finsetMask s ⟨7, by omega⟩
  have h8 := bit_finsetMask s ⟨8, by omega⟩; have h9 := bit_finsetMask s ⟨9, by omega⟩
  have h10 := bit_finsetMask s ⟨10, by omega⟩
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  omega

private theorem f3223Fence_edgeUp_vals :
    fenceEdgeUp f3223Alpha 0 = true ∧
    fenceEdgeUp f3223Alpha 1 = true ∧
    fenceEdgeUp f3223Alpha 2 = true ∧
    fenceEdgeUp f3223Alpha 3 = false ∧
    fenceEdgeUp f3223Alpha 4 = false ∧
    fenceEdgeUp f3223Alpha 5 = true ∧
    fenceEdgeUp f3223Alpha 6 = true ∧
    fenceEdgeUp f3223Alpha 7 = false ∧
    fenceEdgeUp f3223Alpha 8 = false ∧
    fenceEdgeUp f3223Alpha 9 = false := by
  decide

theorem isLower_f3223Fence_iff_mask (s : Finset (Fin 11)) :
    (∀ ⦃x y : Fin 11⦄, y ∈ s → f3223Fence.le x y → x ∈ s) ↔
      isF3223IdealMask (finsetMask s) = true := by
  have hadj_iff := fence_isLower_iff_adj f3223Alpha s
  refine hadj_iff.trans ?_
  have he := f3223Fence_edgeUp_vals
  have hlt : finsetMask s < 2048 := finsetMask_lt s
  have hb : ∀ k (hk : k < 11), (finsetMask s / 2 ^ k) % 2 = 1 ↔ (⟨k, hk⟩ : Fin 11) ∈ s := by
    intro k hk
    rw [bit_finsetMask s ⟨k, hk⟩]
    by_cases hm : (⟨k, hk⟩ : Fin 11) ∈ s <;> simp [hm]
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega); have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega); have h8 := hb 8 (by omega)
  have h9 := hb 9 (by omega); have h10 := hb 10 (by omega)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  unfold isF3223IdealMask
  simp only [nat_beq_eq_decide, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.blt_eq, decide_eq_true_eq, decide_eq_false_iff_not, hlt, true_and]
  constructor
  · intro hadj
    have e0 := hadj 0 (by decide); rw [he.1] at e0; simp only [↓reduceIte] at e0
    have e1 := hadj 1 (by decide); rw [he.2.1] at e1; simp only [↓reduceIte] at e1
    have e2 := hadj 2 (by decide); rw [he.2.2.1] at e2; simp only [↓reduceIte] at e2
    have e3 := hadj 3 (by decide); rw [he.2.2.2.1] at e3; simp only [Bool.false_eq_true, ↓reduceIte] at e3
    have e4 := hadj 4 (by decide); rw [he.2.2.2.2.1] at e4; simp only [Bool.false_eq_true, ↓reduceIte] at e4
    have e5 := hadj 5 (by decide); rw [he.2.2.2.2.2.1] at e5; simp only [↓reduceIte] at e5
    have e6 := hadj 6 (by decide); rw [he.2.2.2.2.2.2.1] at e6; simp only [↓reduceIte] at e6
    have e7 := hadj 7 (by decide); rw [he.2.2.2.2.2.2.2.1] at e7; simp only [Bool.false_eq_true, ↓reduceIte] at e7
    have e8 := hadj 8 (by decide); rw [he.2.2.2.2.2.2.2.2.1] at e8; simp only [Bool.false_eq_true, ↓reduceIte] at e8
    have e9 := hadj 9 (by decide); rw [he.2.2.2.2.2.2.2.2.2] at e9; simp only [Bool.false_eq_true, ↓reduceIte] at e9
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hm : (finsetMask s / 2) % 2 = 1
      · exact Or.inr (h0.mpr (e0 (h1.mp hm)))
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 4) % 2 = 1
      · exact Or.inr (h1.mpr (e1 (h2.mp hm)))
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 8) % 2 = 1
      · have h3m : (⟨3, by omega⟩ : Fin 11) ∈ s := h3.mp hm
        exact Or.inr ⟨h2.mpr (e2 h3m), h4.mpr (e3 h3m)⟩
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 16) % 2 = 1
      · exact Or.inr (h5.mpr (e4 (h4.mp hm)))
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 64) % 2 = 1
      · exact Or.inr (h5.mpr (e5 (h6.mp hm)))
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 128) % 2 = 1
      · have h7m : (⟨7, by omega⟩ : Fin 11) ∈ s := h7.mp hm
        exact Or.inr ⟨h6.mpr (e6 h7m), h8.mpr (e7 h7m)⟩
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 256) % 2 = 1
      · exact Or.inr (h9.mpr (e8 (h8.mp hm)))
      · exact Or.inl hm
    · by_cases hm : (finsetMask s / 512) % 2 = 1
      · exact Or.inr (h10.mpr (e9 (h9.mp hm)))
      · exact Or.inl hm
  · rintro ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c6⟩, c7⟩, c8⟩, c9⟩ i hi
    have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
      have : f3223Alpha.sum = 10 := rfl; omega
    rcases hic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [he.1]; simp only [↓reduceIte]; intro hm
      rcases c1 with hne | hok; exact absurd (h1.mpr hm) hne; exact h0.mp hok
    · rw [he.2.1]; simp only [↓reduceIte]; intro hm
      rcases c2 with hne | hok; exact absurd (h2.mpr hm) hne; exact h1.mp hok
    · rw [he.2.2.1]; simp only [↓reduceIte]; intro hm
      rcases c3 with hne | hok; exact absurd (h3.mpr hm) hne; exact h2.mp hok.1
    · rw [he.2.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; intro hm
      rcases c3 with hne | hok; exact absurd (h3.mpr hm) hne; exact h4.mp hok.2
    · rw [he.2.2.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; intro hm
      rcases c4 with hne | hok; exact absurd (h4.mpr hm) hne; exact h5.mp hok
    · rw [he.2.2.2.2.2.1]; simp only [↓reduceIte]; intro hm
      rcases c6 with hne | hok; exact absurd (h6.mpr hm) hne; exact h5.mp hok
    · rw [he.2.2.2.2.2.2.1]; simp only [↓reduceIte]; intro hm
      rcases c7 with hne | hok; exact absurd (h7.mpr hm) hne; exact h6.mp hok.1
    · rw [he.2.2.2.2.2.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; intro hm
      rcases c7 with hne | hok; exact absurd (h7.mpr hm) hne; exact h8.mp hok.2
    · rw [he.2.2.2.2.2.2.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; intro hm
      rcases c8 with hne | hok; exact absurd (h8.mpr hm) hne; exact h9.mp hok
    · rw [he.2.2.2.2.2.2.2.2.2]; simp only [Bool.false_eq_true, ↓reduceIte]; intro hm
      rcases c9 with hne | hok; exact absurd (h9.mpr hm) hne; exact h10.mp hok

/-- Bijection between `OrderIdeal f3223Fence` and valid 11-bit masks. -/
def f3223MaskEquiv : OrderIdeal f3223Fence ≃ { m : Fin 2048 // isF3223IdealMask m.val = true } where
  toFun I := ⟨⟨idealMask I, finsetMask_lt I.carrier⟩, (isLower_f3223Fence_iff_mask I.carrier).mp I.isLower⟩
  invFun x :=
    { carrier := maskToFinset 11 x.1.val
      isLower := (isLower_f3223Fence_iff_mask _).mpr (by rw [finsetMask_maskToFinset x.1.isLt]; exact x.2) }
  left_inv I := OrderIdeal.ext (maskToFinset_finsetMask I.carrier)
  right_inv x := Subtype.ext (Fin.ext (finsetMask_maskToFinset x.1.isLt))

/-- Exact ideal count for `F(3, 2, 2, 3)`: `|L(F(3, 2, 2, 3))| = 97`. -/
theorem card_orderIdeal_f3223 : Fintype.card (OrderIdeal f3223Fence) = 97 := by
  rw [Fintype.card_congr f3223MaskEquiv]
  decide +kernel

private theorem f3223CanAdd_check :
    (List.range 2048).all (fun m =>
      if !isF3223IdealMask m then true
      else (List.finRange 11).all fun e =>
        decide (canAddDesc m (f3223Descs[e.val]'(by simp [f3223Descs])) = true ↔
          ((m / 2 ^ e.val) % 2 = 0 ∧ isF3223IdealMask (m + 2 ^ e.val) = true))) = true := by
  decide +kernel

theorem f3223DescSpec : FenceDescSpec f3223Fence f3223Descs where
  len_eq := rfl
  pow_eq e := by fin_cases e <;> rfl
  canAdd_iff I e := by
    have hI : isF3223IdealMask (idealMask I) = true :=
      (isLower_f3223Fence_iff_mask I.carrier).mp I.isLower
    have hlt : idealMask I < 2048 := finsetMask_lt I.carrier
    have h1 := List.all_eq_true.mp f3223CanAdd_check (idealMask I) (List.mem_range.mpr hlt)
    simp only [hI, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := decide_eq_true_eq.mp (List.all_eq_true.mp h1 e (List.mem_finRange e))
    rw [h2]
    have hbit0 : (idealMask I / 2 ^ e.val) % 2 = 0 ↔ e ∉ I := by
      rw [bit_idealMask I e]; by_cases hm : e ∈ I <;> simp [hm]
    rw [hbit0]
    constructor
    · rintro ⟨hne, hmask⟩
      have hcar_mask : finsetMask (insert e I.carrier) = idealMask I + 2 ^ e.val := by
        unfold idealMask finsetMask; rw [Finset.sum_insert hne, Nat.add_comm]
      let J : OrderIdeal f3223Fence :=
        { carrier := insert e I.carrier
          isLower := (isLower_f3223Fence_iff_mask _).mpr (hcar_mask ▸ hmask) }
      refine ⟨hne, J, ⟨Finset.subset_insert e I.carrier, ?_⟩, rfl⟩
      unfold OrderIdeal.rank; exact Finset.card_insert_of_notMem hne
    · rintro ⟨hne, J, _, hJcar⟩
      refine ⟨hne, ?_⟩
      rw [← idealMask_insert hne hJcar]
      exact (isLower_f3223Fence_iff_mask J.carrier).mp J.isLower

/-- Complete rank-bucket table (`r = 0..11`) of `L(F(3, 2, 2, 3))`. -/
def f3223ByRankAll : List (List ℕ) :=
  [ [0],
    [1, 32, 1024],
    [3, 33, 48, 96, 1025, 1056, 1536],
    [7, 35, 49, 97, 112, 1027, 1057, 1072, 1120, 1537, 1568, 1792],
    [39, 51, 99, 113, 1031, 1059, 1073, 1121, 1136, 1539, 1569, 1584, 1632, 1793, 1824],
    [55, 103, 115, 1063, 1075, 1123, 1137, 1543, 1571, 1585, 1633, 1648, 1795, 1825, 1840, 1888],
    [63, 119, 1079, 1127, 1139, 1575, 1587, 1635, 1649, 1799, 1827, 1841, 1889, 1904, 2016],
    [127, 1087, 1143, 1591, 1639, 1651, 1831, 1843, 1891, 1905, 2017, 2032],
    [1151, 1599, 1655, 1847, 1895, 1907, 2019, 2033],
    [1663, 1855, 1911, 2023, 2035],
    [1919, 2039],
    [2047] ]

private theorem f3223ByRankAll_exact :
    ∀ r (hr : r < f3223ByRankAll.length) (m : ℕ),
      m ∈ f3223ByRankAll[r]'hr ↔ ∃ I : OrderIdeal f3223Fence, I.rank = r ∧ idealMask I = m := by
  have hdec :
      (List.range 12).all (fun r =>
        (List.range 2048).all fun m =>
          decide ((m ∈ f3223ByRankAll.getD r []) ↔
            (isF3223IdealMask m = true ∧ popcount11 m = r))) = true := by
    decide +kernel
  intro r hr m
  have hr12 : r < 12 := hr
  have hall_m := List.all_eq_true.mp hdec r (List.mem_range.mpr hr12)
  constructor
  · intro hmem
    have hlt : m < 2048 := by
      have hbound : f3223ByRankAll.all (fun b => b.all fun x => decide (x < 2048)) = true := by
        decide +kernel
      exact decide_eq_true_eq.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hbound (f3223ByRankAll[r]'hr) (List.getElem_mem hr)) m hmem)
    have hiff := decide_eq_true_eq.mp (List.all_eq_true.mp hall_m m (List.mem_range.mpr hlt))
    have hmem' : m ∈ f3223ByRankAll.getD r [] := by simpa [List.getD_eq_getElem?_getD, hr] using hmem
    obtain ⟨hmask, hpop⟩ := hiff.mp hmem'
    let I := f3223MaskEquiv.symm ⟨⟨m, hlt⟩, hmask⟩
    have hIm : idealMask I = m := finsetMask_maskToFinset hlt
    refine ⟨I, ?_, hIm⟩
    rw [← hpop, ← hIm]; unfold idealMask; rw [popcount11_finsetMask]; rfl
  · rintro ⟨I, hIr, rfl⟩
    have hlt : idealMask I < 2048 := finsetMask_lt I.carrier
    have hiff := decide_eq_true_eq.mp (List.all_eq_true.mp hall_m (idealMask I) (List.mem_range.mpr hlt))
    have hmem' : idealMask I ∈ f3223ByRankAll.getD r [] :=
      hiff.mpr ⟨(isLower_f3223Fence_iff_mask I.carrier).mp I.isLower, by
        unfold idealMask; rw [popcount11_finsetMask]; exact hIr⟩
    simpa [List.getD_eq_getElem?_getD, hr] using hmem'

/-- Explicit linear extension `[0, 1, 2, 5, 10, 4, 3, 9, 6, 8, 7]` of `F(3, 2, 2, 3)` whose
**Mode-2** (genuine 0/1-word) LCD is a nested BCD (`16` chains), witnessing the Mode 1 vs Mode 2
separation documented in `ERRATA.md` #1 & #3. -/
def f3223Mode2Labeling : Fin 11 ≃ Fin 11 :=
  mkEquivFromLists
    [(0 : Fin 11), 1, 2, 6, 5, 3, 8, 10, 9, 7, 4]
    [(0 : Fin 11), 1, 2, 5, 10, 4, 3, 9, 6, 8, 7]
    rfl rfl

/-- `f3223Mode2Labeling` IS a valid linear extension of `F(3, 2, 2, 3)`. -/
theorem f3223Mode2_isLinearExtension :
    IsLinearExtension f3223Fence f3223Mode2Labeling := by
  refine (isLinearExtension_fence_iff (α := f3223Alpha) f3223Mode2Labeling).mpr ?_
  have hall : (List.finRange 10).all (fun i =>
      decide (if fenceEdgeUp f3223Alpha i.val = true
        then f3223Mode2Labeling ⟨i.val, by omega⟩ < f3223Mode2Labeling ⟨i.val + 1, by omega⟩
        else f3223Mode2Labeling ⟨i.val + 1, by omega⟩ < f3223Mode2Labeling ⟨i.val, by omega⟩)) = true := by
    decide +kernel
  intro i hi
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hall ⟨i, hi⟩ (List.mem_finRange _))

/-- **Mode-2 Success Witness at `F(3, 2, 2, 3)` (`ERRATA.md` #1 & #3):**
The linear extension `f3223Mode2Labeling` yields a nested BCD (`16` chains) under Mode 2. -/
theorem f3223Mode2_bcd_ncd :
    IsBCD (lcd .mode2 f3223Fence f3223Mode2Labeling) ∧
    IsNCD (lcd .mode2 f3223Fence f3223Mode2Labeling) ∧
    (lcd .mode2 f3223Fence f3223Mode2Labeling).chains.length = 16 := by
  have hrun := runFullLCD_sound f3223DescSpec .mode2 f3223Mode2Labeling f3223ByRankAll 97
    rfl (by rw [card_orderIdeal_f3223]) f3223ByRankAll_exact
  have hcheck :
      let ivs := runFullLCD false 11 f3223ByRankAll (orderOfLabel f3223DescSpec f3223Mode2Labeling) 97
      ivs.all (fun p => decide (p.1 + p.2 = 11 ∨ p.1 + p.2 + 1 = 11)) = true ∧ ivs.length = 16 := by
    decide +kernel
  have hbcd : IsBCD (lcd .mode2 f3223Fence f3223Mode2Labeling) := by
    intro c hc
    have hmem : (c.botRank, c.topRank) ∈
        runFullLCD false 11 f3223ByRankAll (orderOfLabel f3223DescSpec f3223Mode2Labeling) 97 := by
      rw [show (false : Bool) = (LexMode.mode2 == .mode1) from rfl, hrun]
      exact List.mem_map_of_mem hc
    rw [Fintype.card_fin]
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hcheck.1 _ hmem)
  have hlen : (lcd .mode2 f3223Fence f3223Mode2Labeling).chains.length = 16 := by
    have := congrArg List.length hrun
    simp only [List.length_map] at this
    rw [← this]; exact hcheck.2
  exact ⟨hbcd, hbcd.isNCD, hlen⟩

/-- Non-linear-extension witness labeling `R_3` (`[0, 1, 2, 3, 5, 7, 9, 10, 4, 8, 6]`) at `F(3, 2, 2, 3)`. -/
def f3223R3Labeling : Fin 11 ≃ Fin 11 :=
  mkEquivFromLists
    [(0 : Fin 11), 1, 2, 3, 8, 4, 10, 5, 9, 6, 7]
    [(0 : Fin 11), 1, 2, 3, 5, 7, 9, 10, 4, 8, 6]
    rfl rfl

/-- `f3223R3Labeling` (`R_3`) is NOT a linear extension of `F(3, 2, 2, 3)`. -/
theorem f3223R3_not_linearExtension :
    ¬ IsLinearExtension f3223Fence f3223R3Labeling := by
  intro hL
  have hle : f3223Fence.le ⟨4, by decide⟩ ⟨3, by decide⟩ :=
    fenceLe_of_coverEdge (Or.inr ⟨rfl, f3223Fence_edgeUp_vals.2.2.2.1⟩)
  exact absurd (hL _ _ hle) (by decide)

/-- **Mode-1 Non-Linear-Extension Witness `R_3` at `F(3, 2, 2, 3)`:**
`f3223R3Labeling` is not a linear extension yet its Mode-1 LCD is a nested BCD (`16` chains). -/
theorem f3223R3_mode1_bcd_ncd :
    IsBCD (lcd .mode1 f3223Fence f3223R3Labeling) ∧
    IsNCD (lcd .mode1 f3223Fence f3223R3Labeling) ∧
    (lcd .mode1 f3223Fence f3223R3Labeling).chains.length = 16 := by
  have hrun := runFullLCD_sound f3223DescSpec .mode1 f3223R3Labeling f3223ByRankAll 97
    rfl (by rw [card_orderIdeal_f3223]) f3223ByRankAll_exact
  have hcheck :
      let ivs := runFullLCD true 11 f3223ByRankAll (orderOfLabel f3223DescSpec f3223R3Labeling) 97
      ivs.all (fun p => decide (p.1 + p.2 = 11 ∨ p.1 + p.2 + 1 = 11)) = true ∧ ivs.length = 16 := by
    decide +kernel
  have hbcd : IsBCD (lcd .mode1 f3223Fence f3223R3Labeling) := by
    intro c hc
    have hmem : (c.botRank, c.topRank) ∈
        runFullLCD true 11 f3223ByRankAll (orderOfLabel f3223DescSpec f3223R3Labeling) 97 := by
      rw [show (true : Bool) = (LexMode.mode1 == .mode1) from rfl, hrun]
      exact List.mem_map_of_mem hc
    rw [Fintype.card_fin]
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hcheck.1 _ hmem)
  have hlen : (lcd .mode1 f3223Fence f3223R3Labeling).chains.length = 16 := by
    have := congrArg List.length hrun
    simp only [List.length_map] at this
    rw [← this]; exact hcheck.2
  exact ⟨hbcd, hbcd.isNCD, hlen⟩

end FenceLexCounterexample
