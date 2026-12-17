/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.Basic
public import FenceLexCounterexample.LexChainDecomp
public import FenceLexCounterexample.HeadKernel
public import FenceLexCounterexample.HeadBridge
public import FenceLexCounterexample.MaxLeanKernel
import Mathlib.Tactic
import FenceLexCounterexample.HeadCounterexample -- serialize CI lake build RAM

/-!
# General Soundness Bridge for `MaxLeanKernel` (Arbitrary Fences, Census, Symmetry & Counting)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Connects every zero-Mathlib checker in `FenceLexCounterexample.MaxLeanKernel` to the mathematical
definitions in `Basic.lean`, `LexChainDecomp.lean`, and `HeadBridge.lean`:
1. Universal fence descriptor soundness `fenceDescs_spec (α : List ℕ)`.
2. Universal edge-by-edge DP order-ideal enumeration soundness `kGenIdeals_exact`, `kByRank_exact`,
   `card_orderIdeal_eq_kGenIdeals`, `rankCount_eq_kRankSeq`, and `kCheckInterlacing_sound`.
3. Composition enumeration completeness `mem_kComps_iff` and `kComps_nodup`.
4. Positive linear-extension witness soundness `kCheckWitness_sound` and `kCheckWitnessBatch_sound`.
5. General exhaustive Mode-1 / Mode-2 refutation soundness `refutation_mode1_of_kCheckAllM1`,
   `refutation_mode1_of_kCheckAllM1Sym` (halving even-length palindromic fences via
   `fencePosetReverseIso` + `lcd_mapChainDecomp`), and `refutation_mode2_of_kCheckAllM2`.
6. Exact DFS summation soundness for `kCountGoodAux` and `kDiagHeadM1Aux`, plus general DP
   linear-extension counting `card_linearExtension_of_dp`.
-/

@[expose] public section

namespace FenceLexCounterexample

open HeadKernel MaxLeanKernel

/-! ## Section 1: Target Classes & Interlacing Predicates -/

/-- Mathematical chain-decomposition predicate matching `CDGoal`. -/
def SatisfiesGoal {V : Type*} [Fintype V] [DecidableEq V] {P : FinPoset V}
    (g : CDGoal) (cd : ChainDecomp P) : Prop :=
  CDGoal.casesOn g (IsSCD cd) (IsBCD cd) (IsTCD cd)

theorem SatisfiesGoal.isNCD {V : Type*} [Fintype V] [DecidableEq V] {P : FinPoset V}
    {g : CDGoal} {cd : ChainDecomp P} (h : SatisfiesGoal g cd) : IsNCD cd := by
  cases g with
  | scd => exact IsSCD.isNCD h
  | bcd => exact IsBCD.isNCD h
  | tcd => exact IsTCD.isNCD h

theorem PosetIso.mapChainDecomp_satisfiesGoal {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {P : FinPoset V} {Q : FinPoset W}
    (e : PosetIso P Q) {g : CDGoal} {cd : ChainDecomp P} (h : SatisfiesGoal g cd) :
    SatisfiesGoal g (e.mapChainDecomp cd) := by
  cases g with
  | scd => exact e.mapChainDecomp_isSCD h
  | bcd => exact e.mapChainDecomp_isBCD h
  | tcd => exact e.mapChainDecomp_isTCD h

private theorem nat_beq_eq_decide' (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · cases hb : Nat.beq a b
    · simp [h]
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem usedBit_eq_decide' (u m : ℕ) :
    usedBit u m = decide ((u / 2 ^ m) % 2 = 1) := by
  unfold usedBit
  exact nat_beq_eq_decide' ((u / 2 ^ m) % 2) 1

theorem goalOk_iff_prop (n : ℕ) (g : CDGoal) (u v : ℕ) :
    goalOk n g u v = true ↔
      match g with
      | .scd => u + v = n
      | .bcd => u + v = n ∨ u + v + 1 = n
      | .tcd => u + v = n ∨ u + v = n + 1 := by
  cases g <;> simp [goalOk, nat_beq_eq_decide']

theorem satisfiesGoal_iff_all_goalOk {V : Type*} [Fintype V] [DecidableEq V] {P : FinPoset V}
    (g : CDGoal) (cd : ChainDecomp P) :
    SatisfiesGoal g cd ↔ ∀ c ∈ cd.chains, goalOk (Fintype.card V) g c.botRank c.topRank = true := by
  cases g <;> simp [SatisfiesGoal, IsSCD, IsBCD, IsTCD, goalOk_iff_prop]

/-- Bottom-interlacing rank sequence: `r_n ≤ r_0 ≤ r_{n-1} ≤ r_1 ≤ ...`. -/
def HasBottomInterlacingRanks {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) : Prop :=
  let n := Fintype.card V
  (∀ k : ℕ, 2 * k < n → rankCount P (n - k) ≤ rankCount P k) ∧
  (∀ k : ℕ, 2 * k + 1 < n → rankCount P k ≤ rankCount P (n - 1 - k))

/-- Top-interlacing rank sequence: `r_0 ≤ r_n ≤ r_1 ≤ r_{n-1} ≤ ...`. -/
def HasTopInterlacingRanks {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) : Prop :=
  let n := Fintype.card V
  (∀ k : ℕ, 2 * k < n → rankCount P k ≤ rankCount P (n - k)) ∧
  (∀ k : ℕ, 2 * k + 1 < n → rankCount P (n - k) ≤ rankCount P (k + 1))

/-- Rank-interlacing property matching Oğuz–Ravichandran Theorem 1.2 target `g`. -/
def HasGoalInterlacing {V : Type*} [Fintype V] [DecidableEq V] (P : FinPoset V) (g : CDGoal) : Prop :=
  CDGoal.casesOn g (HasSymmetricRanks P) (HasBottomInterlacingRanks P) (HasTopInterlacingRanks P)

/-! ## Section 2: Universal Fence Geometry & Descriptor Specification (`fenceDescs_spec`) -/

theorem kEdgeDirsAux_eq (α : List ℕ) (up : Bool) :
    kEdgeDirsAux α up = fenceEdgeDirsAux α up := by
  induction α generalizing up with
  | nil => rfl
  | cons a rest ih => simp [kEdgeDirsAux, fenceEdgeDirsAux, ih]

theorem kEdgeDirs_eq (α : List ℕ) : kEdgeDirs α = fenceEdgeDirs α :=
  kEdgeDirsAux_eq α true

theorem kEdgeUp_eq (α : List ℕ) (k : ℕ) :
    kEdgeUp (kEdgeDirs α) k = fenceEdgeUp α k := by
  simp [kEdgeUp, fenceEdgeUp, kEdgeDirs_eq]

private theorem hasLo_kFenceDescs_iff (α : List ℕ) (s : Finset (Fin (α.sum + 1)))
    (e : Fin (α.sum + 1)) :
    hasLo (finsetMask s)
      ((kFenceDescs α)[e.val]'(by
        simp [kFenceDescs, kFenceDescsFromDirs, kEdgeDirs_eq, fenceEdgeDirs_length]; omega)) = true ↔
      (∀ hpos : 0 < e.val, fenceEdgeUp α (e.val - 1) = true → (⟨e.val - 1, by omega⟩ : Fin (α.sum + 1)) ∈ s) ∧
      (∀ hlt : e.val < α.sum, fenceEdgeUp α e.val = false → (⟨e.val + 1, by omega⟩ : Fin (α.sum + 1)) ∈ s) := by
  have hlen : (kEdgeDirs α).length = α.sum := by rw [kEdgeDirs_eq]; exact fenceEdgeDirs_length α
  have hget : (kFenceDescs α)[e.val]'(by simp [kFenceDescs, kFenceDescsFromDirs, hlen]; omega) =
      (Nat.pow 2 e.val,
       if Nat.blt 0 e.val && kEdgeUp (kEdgeDirs α) (e.val - 1) then Nat.pow 2 (e.val - 1) else 0,
       if Nat.blt e.val α.sum && !kEdgeUp (kEdgeDirs α) e.val then Nat.pow 2 (e.val + 1) else 0) := by
    simp [kFenceDescs, kFenceDescsFromDirs, hlen]
  rw [hget]
  unfold hasLo
  simp only [kEdgeUp_eq, Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_decide', decide_eq_true_eq,
    Nat.blt_eq, Bool.not_eq_true']
  have hpow_ne : ∀ j : ℕ, Nat.pow 2 j ≠ 0 := fun j => Nat.ne_of_gt (Nat.two_pow_pos j)
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro hpos hup
      simp only [hpos, hup, and_self, ↓reduceIte] at h1
      rcases h1 with hbad | hbit
      · exact absurd hbad (hpow_ne _)
      · have hb := bit_finsetMask s ⟨e.val - 1, by omega⟩
        change (finsetMask s / 2 ^ (e.val - 1)) % 2 = 1 at hbit
        rw [hb] at hbit
        by_contra hnot; simp [hnot] at hbit
    · intro hlt hdn
      simp only [hlt, hdn, and_self, ↓reduceIte] at h2
      rcases h2 with hbad | hbit
      · exact absurd hbad (hpow_ne _)
      · have hb := bit_finsetMask s ⟨e.val + 1, by omega⟩
        change (finsetMask s / 2 ^ (e.val + 1)) % 2 = 1 at hbit
        rw [hb] at hbit
        by_contra hnot; simp [hnot] at hbit
  · rintro ⟨hL, hR⟩
    constructor
    · by_cases h1 : 0 < e.val ∧ fenceEdgeUp α (e.val - 1) = true
      · simp only [h1]; right
        have hmem := hL h1.1 h1.2
        have hb := bit_finsetMask s ⟨e.val - 1, by omega⟩
        simp only [hmem, ↓reduceIte] at hb
        exact hb
      · left; simp only [h1, ↓reduceIte]
    · by_cases h2 : e.val < α.sum ∧ fenceEdgeUp α e.val = false
      · simp only [h2]; right
        have hmem := hR h2.1 h2.2
        have hb := bit_finsetMask s ⟨e.val + 1, by omega⟩
        simp only [hmem, ↓reduceIte] at hb
        exact hb
      · left; simp only [h2, ↓reduceIte]

/-- **Universal Descriptor Specification:** `kFenceDescs α` satisfies `FenceDescSpec` for EVERY
rising-first fence `fencePoset α`. -/
theorem fenceDescs_spec (α : List ℕ) : FenceDescSpec (fencePoset α) (kFenceDescs α) where
  len_eq := by simp [kFenceDescs, kFenceDescsFromDirs, kEdgeDirs_eq, fenceEdgeDirs_length]
  pow_eq e := by
    simp [kFenceDescs, kFenceDescsFromDirs, kEdgeDirs_eq, fenceEdgeDirs_length]
  canAdd_iff I e := by
    have hlen : (kFenceDescs α).length = α.sum + 1 := by
      simp [kFenceDescs, kFenceDescsFromDirs, kEdgeDirs_eq, fenceEdgeDirs_length]
    have hpow : ((kFenceDescs α)[e.val]'(by rw [hlen]; exact e.isLt)).1 = 2 ^ e.val := by
      simp [kFenceDescs, kFenceDescsFromDirs, kEdgeDirs_eq, fenceEdgeDirs_length]
    unfold canAddDesc
    simp only [Bool.and_eq_true, nat_beq_eq_decide', decide_eq_true_eq]
    have hlo_eq : hasLo (idealMask I) ((kFenceDescs α)[e.val]'(by rw [hlen]; exact e.isLt)) =
        hasLo (finsetMask I.carrier) ((kFenceDescs α)[e.val]'(by simp [kFenceDescs, kFenceDescsFromDirs, kEdgeDirs_eq, fenceEdgeDirs_length]; omega)) := rfl
    rw [hpow, show Nat.mod (Nat.div (idealMask I) (2 ^ e.val)) 2 = (idealMask I / 2 ^ e.val) % 2 from rfl,
      bit_idealMask I e, hlo_eq, hasLo_kFenceDescs_iff α I.carrier e]
    constructor
    · rintro ⟨hbit0, hL, hR⟩
      have he_not : e ∉ I := by
        by_contra hm; simp [hm] at hbit0
      have hlow : ∀ ⦃x y : Fin (α.sum + 1)⦄, y ∈ insert e I.carrier →
          (fencePoset α).le x y → x ∈ insert e I.carrier := by
        rw [fence_isLower_iff_adj]
        intro i hi
        have hIadj := (fence_isLower_iff_adj α I.carrier).mp I.isLower i hi
        cases hup : fenceEdgeUp α i
        · rw [hup] at hIadj
          simp only [Bool.false_eq_true, ↓reduceIte] at hIadj ⊢
          intro hm
          rcases Finset.mem_insert.mp hm with heq | hmem
          · have hei : e.val = i := by simpa using congrArg Fin.val heq.symm
            have hmem' := hR (by omega) (by rw [hei]; exact hup)
            have hfin : (⟨i + 1, by omega⟩ : Fin (α.sum + 1)) = ⟨e.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin]; exact Finset.mem_insert_of_mem hmem'
          · exact Finset.mem_insert_of_mem (hIadj hmem)
        · rw [hup] at hIadj
          simp only [↓reduceIte] at hIadj ⊢
          intro hm
          rcases Finset.mem_insert.mp hm with heq | hmem
          · have hei : e.val = i + 1 := by simpa using congrArg Fin.val heq.symm
            have hsub : e.val - 1 = i := by omega
            have hmem' := hL (by omega) (by rw [hsub]; exact hup)
            have hfin : (⟨i, by omega⟩ : Fin (α.sum + 1)) = ⟨e.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin]; exact Finset.mem_insert_of_mem hmem'
          · exact Finset.mem_insert_of_mem (hIadj hmem)
      let J : OrderIdeal (fencePoset α) := ⟨insert e I.carrier, hlow⟩
      refine ⟨he_not, J, ⟨Finset.subset_insert _ _, ?_⟩, rfl⟩
      unfold OrderIdeal.rank; exact Finset.card_insert_of_notMem he_not
    · rintro ⟨he_not, J, _, hJcar⟩
      refine ⟨by simp [he_not], ?_, ?_⟩
      · intro hpos hup
        have hJadj := (fence_isLower_iff_adj α J.carrier).mp J.isLower (e.val - 1) (by omega)
        rw [hup] at hJadj; simp only [↓reduceIte] at hJadj
        have heJ : (⟨e.val - 1 + 1, by omega⟩ : Fin (α.sum + 1)) ∈ J.carrier := by
          have : (⟨e.val - 1 + 1, by omega⟩ : Fin (α.sum + 1)) = e := Fin.ext (by dsimp; omega)
          rw [this, hJcar]; exact Finset.mem_insert_self e I.carrier
        have hprev := hJadj heJ
        rw [hJcar] at hprev
        rcases Finset.mem_insert.mp hprev with hbad | hok
        · exfalso; have := congrArg Fin.val hbad; dsimp at this; omega
        · exact hok
      · intro hlt hdn
        have hJadj := (fence_isLower_iff_adj α J.carrier).mp J.isLower e.val hlt
        rw [hdn] at hJadj; simp only [Bool.false_eq_true, ↓reduceIte] at hJadj
        have heJ : (⟨e.val, by omega⟩ : Fin (α.sum + 1)) ∈ J.carrier := by
          have : (⟨e.val, by omega⟩ : Fin (α.sum + 1)) = e := Fin.eta e e.isLt
          rw [this, hJcar]; exact Finset.mem_insert_self e I.carrier
        have hnext := hJadj heJ
        rw [hJcar] at hnext
        rcases Finset.mem_insert.mp hnext with hbad | hok
        · exfalso; have := congrArg Fin.val hbad; dsimp at this; omega
        · exact hok

/-- Minimal element characterization for any fence descriptor list `kFenceDescs α`. -/
theorem fence_minimal_iff_lo_zero (α : List ℕ) (e : Fin (α.sum + 1)) :
    (Nat.beq (descAt (fenceDescs_spec α) e).2.1 0 &&
     Nat.beq (descAt (fenceDescs_spec α) e).2.2 0) = true ↔
      ∃ I : OrderIdeal (fencePoset α), I.carrier = {e} := by
  have hcan := (fenceDescs_spec α).canAdd_iff (OrderIdeal.bot (fencePoset α)) e
  have hbot0 : idealMask (OrderIdeal.bot (fencePoset α)) = 0 := idealMask_bot
  have hdiv0 : ∀ x : ℕ, Nat.mod (Nat.div 0 x) 2 = 0 := fun x => by
    change (0 / x) % 2 = 0; simp
  have hbit0 : Nat.beq (Nat.mod (Nat.div 0 (descAt (fenceDescs_spec α) e).1) 2) 0 = true := by
    rw [hdiv0]; rfl
  have hlo_iff : (Nat.beq (descAt (fenceDescs_spec α) e).2.1 0 &&
      Nat.beq (descAt (fenceDescs_spec α) e).2.2 0) = true ↔
      hasLo 0 (descAt (fenceDescs_spec α) e) = true := by
    unfold hasLo
    rw [hdiv0, hdiv0]
    simp [nat_beq_eq_decide']
  rw [hlo_iff]
  have hcan_eq : canAddDesc (idealMask (OrderIdeal.bot (fencePoset α))) (descAt (fenceDescs_spec α) e) =
      hasLo 0 (descAt (fenceDescs_spec α) e) := by
    unfold canAddDesc; rw [hbot0, hbit0, Bool.true_and]
  rw [← hcan_eq]
  change canAddDesc (idealMask (OrderIdeal.bot (fencePoset α)))
    ((kFenceDescs α)[e.val]'(by rw [(fenceDescs_spec α).len_eq]; exact e.isLt)) = true ↔ _
  rw [hcan]
  constructor
  · rintro ⟨_, J, _, hJ⟩
    exact ⟨J, by simpa [OrderIdeal.bot] using hJ⟩
  · rintro ⟨I, hI⟩
    refine ⟨Finset.notMem_empty e, I, ⟨Finset.empty_subset _, ?_⟩, by simpa [OrderIdeal.bot] using hI⟩
    unfold OrderIdeal.rank; rw [hI]; simp [OrderIdeal.bot]

/-! ## Section 3: Universal DP Ideal Generator Soundness (`kGenIdeals`, `kByRank`) -/

/-- Valid bitmask predicate for a prefix edge list `dirs` (on `dirs.length + 1` vertices). -/
private def IsValidDirMask (dirs : List Bool) (m : ℕ) : Prop :=
  m < 2 ^ (dirs.length + 1) ∧
  ∀ i (hi : i < dirs.length),
    if dirs[i]'hi then
      (m / 2 ^ (i + 1)) % 2 = 1 → (m / 2 ^ i) % 2 = 1
    else
      (m / 2 ^ i) % 2 = 1 → (m / 2 ^ (i + 1)) % 2 = 1

private theorem bit_add_two_pow_top {m k : ℕ} (hm : m < 2 ^ k) (j : ℕ) :
    ((m + 2 ^ k) / 2 ^ j) % 2 = if j = k then 1 else (m / 2 ^ j) % 2 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hm]
  · simp only [hjk, ↓reduceIte]
    by_cases hlt : j < k
    · have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
        calc 2 ^ k = 2 ^ (j + (k - j)) := by congr 1; omega
          _ = 2 ^ j * 2 ^ (k - j) := Nat.pow_add 2 j (k - j)
          _ = 2 ^ j * 2 ^ ((k - j - 1) + 1) := by congr 2; omega
          _ = 2 ^ j * (2 ^ (k - j - 1) * 2) := by rw [Nat.pow_succ]
          _ = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by ring
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      omega
    · have hgt : k < j := by omega
      have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hgt
      have hlt1 : m + 2 ^ k < 2 ^ j := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      have hlt2 : m < 2 ^ j := by omega
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

private theorem card_maskToFinset_succ {k m : ℕ} (hm : m < 2 ^ k) :
    (maskToFinset (k + 1) m).card = (maskToFinset k m).card ∧
    (maskToFinset (k + 1) (m + 2 ^ k)).card = (maskToFinset k m).card + 1 := by
  have hbit_top_m : (m / 2 ^ k) % 2 = 0 := by rw [Nat.div_eq_of_lt hm]
  have h1 : (maskToFinset (k + 1) m).card = (maskToFinset k m).card := by
    refine Finset.card_bij (fun x hx => ⟨x.val, by
      have hmem := (Finset.mem_filter.mp hx).2
      have hne : x.val ≠ k := by intro heq; rw [heq, hbit_top_m] at hmem; omega
      omega⟩) ?_ ?_ ?_
    · intro x hx
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro y hy
      refine ⟨⟨y.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
  have h2 : (maskToFinset (k + 1) (m + 2 ^ k)) =
      insert ⟨k, Nat.lt_succ_self k⟩ ((maskToFinset k m).map Fin.castSuccEmb) := by
    ext x
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Fin.castSuccEmb_apply, bit_add_two_pow_top hm x.val]
    by_cases hxk : x.val = k
    · have hx_eq : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hxk
      subst hx_eq; simp
    · simp only [hxk, ↓reduceIte]
      constructor
      · intro hbit
        right
        refine ⟨⟨x.val, by omega⟩, hbit, Fin.ext rfl⟩
      · rintro (hbad | ⟨y, hy, rfl⟩)
        · exact absurd (congrArg Fin.val hbad) hxk
        · exact hy
  have hnotmem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉ (maskToFinset k m).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro y _ hbad; have := congrArg Fin.val hbad; dsimp at this; omega
  refine ⟨h1, ?_⟩
  rw [h2, Finset.card_insert_of_notMem hnotmem, Finset.card_map]

private theorem kGenIdealsLoop_append (d1 d2 : List Bool) (pow : ℕ) (cur : List (ℕ × ℕ × Bool)) :
    kGenIdealsLoop (d1 ++ d2) pow cur =
      kGenIdealsLoop d2 (pow * 2 ^ d1.length) (kGenIdealsLoop d1 pow cur) := by
  induction d1 generalizing pow cur with
  | nil => simp [kGenIdealsLoop]
  | cons u rest ih =>
    simp only [List.cons_append, kGenIdealsLoop, List.length_cons, ih]
    congr 1; rw [Nat.pow_succ]; ring

private theorem mem_kGenIdealsStep_iff (pow : ℕ) (up : Bool) (cur : List (ℕ × ℕ × Bool))
    (t : ℕ × ℕ × Bool) :
    t ∈ kGenIdealsStep pow up cur ↔
      ∃ m r prev, (m, r, prev) ∈ cur ∧
        ((t = (m, r, false) ∧ (up = true ∨ prev = false)) ∨
         (t = (m + pow, r + 1, true) ∧ (up = false ∨ prev = true))) := by
  induction cur with
  | nil => simp [kGenIdealsStep]
  | cons x rest ih =>
    rcases x with ⟨m, r, prev⟩
    cases up <;> cases prev <;> simp [kGenIdealsStep, ih] <;> aesop

private theorem kGenIdealsStep_nodup_fst {pow : ℕ} {cur : List (ℕ × ℕ × Bool)}
    (hbound : ∀ x ∈ cur, x.1 < pow) (hnd : (cur.map Prod.fst).Nodup) (up : Bool) :
    ((kGenIdealsStep pow up cur).map Prod.fst).Nodup := by
  induction cur with
  | nil => simp [kGenIdealsStep]
  | cons x rest ih =>
    rcases x with ⟨m, r, prev⟩
    rcases List.nodup_cons.mp hnd with ⟨hm_not, hnd_rest⟩
    have hm_lt : m < pow := hbound (m, r, prev) (List.mem_cons_self ..)
    have hrest_lt : ∀ y ∈ rest, y.1 < pow := fun y hy => hbound y (List.mem_cons_of_mem _ hy)
    have ih' := ih hrest_lt hnd_rest
    have hmem_step : ∀ v ∈ (kGenIdealsStep pow up rest).map Prod.fst,
        (v < pow → v ∈ rest.map Prod.fst) ∧ (pow ≤ v → v - pow ∈ rest.map Prod.fst) := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨t, ht, rfl⟩
      rcases (mem_kGenIdealsStep_iff pow up rest t).mp ht with ⟨m', r', p', hmem', hcase⟩
      have hm'_lt : m' < pow := hrest_lt _ hmem'
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨fun _ => List.mem_map.mpr ⟨(m', r', p'), hmem', rfl⟩, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => by
          have : m' + pow - pow = m' := by omega
          rw [this]; exact List.mem_map.mpr ⟨(m', r', p'), hmem', rfl⟩⟩
    have hnot_m : m ∉ (kGenIdealsStep pow up rest).map Prod.fst := fun h =>
      hm_not ((hmem_step m h).1 hm_lt)
    have hnot_mp : m + pow ∉ (kGenIdealsStep pow up rest).map Prod.fst := fun h => by
      have h1 := (hmem_step (m + pow) h).2 (by omega)
      have : m + pow - pow = m := by omega
      rw [this] at h1; exact hm_not h1
    cases up <;> cases prev <;>
      simp only [kGenIdealsStep, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
    · refine ⟨?_, hnot_mp, ih'⟩
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, hnot_m⟩
    · exact ⟨hnot_mp, ih'⟩
    · exact ⟨hnot_m, ih'⟩
    · refine ⟨?_, hnot_mp, ih'⟩
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, hnot_m⟩

private theorem kGenIdealsLoop_spec (dirs : List Bool) :
    let out := kGenIdealsLoop dirs 2 [(0, 0, false), (1, 1, true)]
    (out.map Prod.fst).Nodup ∧
    ∀ t : ℕ × ℕ × Bool, t ∈ out ↔
      IsValidDirMask dirs t.1 ∧
      t.2.1 = (maskToFinset (dirs.length + 1) t.1).card ∧
      t.2.2 = decide ((t.1 / 2 ^ dirs.length) % 2 = 1) := by
  induction dirs using List.reverseRecOn with
  | nil =>
    constructor
    · decide
    · rintro ⟨m, r, b⟩
      simp only [kGenIdealsLoop, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        IsValidDirMask, List.length_nil, zero_add, pow_one, pow_zero, Nat.div_one]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · refine ⟨⟨by decide, fun _ hi => by omega⟩, by decide, by decide⟩
        · refine ⟨⟨by decide, fun _ hi => by omega⟩, by decide, by decide⟩
      · rintro ⟨⟨hlt, _⟩, hr, hb⟩
        have hcases : m = 0 ∨ m = 1 := by omega
        rcases hcases with rfl | rfl
        · left; refine ⟨rfl, ?_, ?_⟩
          · rw [hr]; decide
          · rw [hb]; decide
        · right; refine ⟨rfl, ?_, ?_⟩
          · rw [hr]; decide
          · rw [hb]; decide
  | append_singleton rest up ih =>
    rcases ih with ⟨hnd_prev, hmem_prev⟩
    set prevOut := kGenIdealsLoop rest 2 [(0, 0, false), (1, 1, true)]
    have hloop : kGenIdealsLoop (rest ++ [up]) 2 [(0, 0, false), (1, 1, true)] =
        kGenIdealsStep (2 ^ (rest.length + 1)) up prevOut := by
      rw [kGenIdealsLoop_append]
      have hpow : 2 * 2 ^ rest.length = 2 ^ (rest.length + 1) := by rw [Nat.pow_succ]; ring
      rw [hpow]; rfl
    dsimp only
    rw [hloop]
    have hbound : ∀ x ∈ prevOut, x.1 < 2 ^ (rest.length + 1) := fun x hx =>
      ((hmem_prev x).mp hx).1.1
    refine ⟨kGenIdealsStep_nodup_fst hbound hnd_prev up, fun t => ?_⟩
    rw [mem_kGenIdealsStep_iff]
    set k := rest.length
    have hlen_app : (rest ++ [up]).length = k + 1 := by simp [k]
    have hpow2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
    constructor
    · rintro ⟨m, r, prev, hm_in, hcase⟩
      obtain ⟨⟨hm_lt, hm_adj⟩, hr_eq, hp_eq⟩ := (hmem_prev (m, r, prev)).mp hm_in
      dsimp only at hm_lt hm_adj hr_eq hp_eq
      have hm_lt' : m < 2 ^ (k + 1) := hm_lt
      have hcard := card_maskToFinset_succ hm_lt'
      rcases hcase with ⟨rfl, hok⟩ | ⟨rfl, hok⟩
      · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hlen_app, hpow2]; omega
        · intro i hi
          rw [hlen_app] at hi
          by_cases hik : i < k
          · have hget : (rest ++ [up])[i]'(by rw [hlen_app]; exact hi) = rest[i]'hik :=
              List.getElem_append_left hik
            rw [hget]; exact hm_adj i hik
          · have heq : i = k := by omega
            subst heq
            have hget : (rest ++ [up])[k]'(by rw [hlen_app]; omega) = up := by simp [k]
            rw [hget]
            have hbit_top : (m / 2 ^ (k + 1)) % 2 = 0 := by rw [Nat.div_eq_of_lt hm_lt']
            cases up
            · simp only [Bool.false_eq_true, ↓reduceIte]
              intro hbitk
              rcases hok with hbad | hp0
              · exact Bool.noConfusion hbad
              · rw [hp0] at hp_eq
                have := of_decide_eq_false hp_eq.symm
                exact absurd hbitk this
            · simp only [↓reduceIte]; intro hbad; omega
        · rw [hlen_app, hcard.1, hr_eq]
        · rw [hlen_app, Nat.div_eq_of_lt hm_lt']; rfl
      · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hlen_app, hpow2]; omega
        · intro i hi
          rw [hlen_app] at hi
          by_cases hik : i < k
          · have hget : (rest ++ [up])[i]'(by rw [hlen_app]; exact hi) = rest[i]'hik :=
              List.getElem_append_left hik
            rw [hget]
            have hne1 : i ≠ k + 1 := by omega
            have hne2 : i + 1 ≠ k + 1 := by omega
            have hb1 : ((m + 2 ^ (k + 1)) / 2 ^ i) % 2 = (m / 2 ^ i) % 2 := by
              rw [bit_add_two_pow_top hm_lt' i]; simp only [hne1, ↓reduceIte]
            have hb2 : ((m + 2 ^ (k + 1)) / 2 ^ (i + 1)) % 2 = (m / 2 ^ (i + 1)) % 2 := by
              rw [bit_add_two_pow_top hm_lt' (i + 1)]; simp only [hne2, ↓reduceIte]
            rw [hb1, hb2]; exact hm_adj i hik
          · have heq : i = k := by omega
            subst heq
            have hget : (rest ++ [up])[k]'(by rw [hlen_app]; omega) = up := by simp [k]
            rw [hget]
            have hne1 : k ≠ k + 1 := by omega
            have hb1 : ((m + 2 ^ (k + 1)) / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by
              rw [bit_add_two_pow_top hm_lt' k]; simp only [hne1, ↓reduceIte]
            have hb2 : ((m + 2 ^ (k + 1)) / 2 ^ (k + 1)) % 2 = 1 := by
              rw [bit_add_two_pow_top hm_lt' (k + 1)]; simp only [↓reduceIte]
            cases up
            · simp only [Bool.false_eq_true, ↓reduceIte]; intro _; exact hb2
            · simp only [↓reduceIte]; intro _
              rw [hb1]
              rcases hok with hbad | hp1
              · exact Bool.noConfusion hbad
              · rw [hp1] at hp_eq
                exact of_decide_eq_true hp_eq.symm
        · rw [hlen_app, hcard.2, hr_eq]
        · rw [hlen_app, bit_add_two_pow_top hm_lt' (k + 1)]; simp only [↓reduceIte]; rfl
    · rintro ⟨⟨ht_lt, ht_adj⟩, hr_eq, hb_eq⟩
      rcases t with ⟨M, R, B⟩
      dsimp only at ht_lt ht_adj hr_eq hb_eq
      rw [hlen_app] at ht_lt hr_eq hb_eq
      set m := M % 2 ^ (k + 1)
      have hm_lt : m < 2 ^ (k + 1) := Nat.mod_lt M (Nat.two_pow_pos _)
      have hdiv_lt : M / 2 ^ (k + 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        rw [hpow2] at ht_lt; omega
      have htop_cases : M / 2 ^ (k + 1) = 0 ∨ M / 2 ^ (k + 1) = 1 := by
        generalize hq : M / 2 ^ (k + 1) = q at hdiv_lt ⊢
        omega
      have hdm : 2 ^ (k + 1) * (M / 2 ^ (k + 1)) + m = M := Nat.div_add_mod M (2 ^ (k + 1))
      have hm_adj : ∀ i (hi : i < k),
          if rest[i]'hi then (m / 2 ^ (i + 1)) % 2 = 1 → (m / 2 ^ i) % 2 = 1
          else (m / 2 ^ i) % 2 = 1 → (m / 2 ^ (i + 1)) % 2 = 1 := by
        intro i hi
        have h1 := ht_adj i (by rw [hlen_app]; omega)
        have hget : (rest ++ [up])[i]'(by rw [hlen_app]; omega) = rest[i]'hi :=
          List.getElem_append_left hi
        rw [hget] at h1
        rcases htop_cases with h0 | h1top
        · have hMeq : M = m := by rw [h0, mul_zero, zero_add] at hdm; exact hdm.symm
          rwa [← hMeq]
        · have hMeq : M = m + 2 ^ (k + 1) := by rw [h1top, mul_one] at hdm; omega
          rw [hMeq, bit_add_two_pow_top hm_lt i, bit_add_two_pow_top hm_lt (i + 1)] at h1
          have hne1 : i ≠ k + 1 := by omega
          have hne2 : i + 1 ≠ k + 1 := by omega
          simp only [hne1, hne2, ↓reduceIte] at h1
          exact h1
      have hcard := card_maskToFinset_succ hm_lt
      set prevB := decide ((m / 2 ^ k) % 2 = 1)
      have hm_in : (m, (maskToFinset (k + 1) m).card, prevB) ∈ prevOut :=
        (hmem_prev _).mpr ⟨⟨hm_lt, hm_adj⟩, rfl, rfl⟩
      have hlast := ht_adj k (by rw [hlen_app]; omega)
      have hget_last : (rest ++ [up])[k]'(by rw [hlen_app]; omega) = up := by simp [k]
      rw [hget_last] at hlast
      rcases htop_cases with h0 | h1top
      · have hMeq : M = m := by rw [h0, mul_zero, zero_add] at hdm; exact hdm.symm
        have hB : B = false := by rw [hb_eq, h0]; rfl
        have hR : R = (maskToFinset (k + 1) m).card := by rw [hr_eq, hMeq, hcard.1]
        refine ⟨m, (maskToFinset (k + 1) m).card, prevB, hm_in, Or.inl ⟨by rw [hMeq, hB, hR], ?_⟩⟩
        cases up
        · right
          simp only [Bool.false_eq_true, ↓reduceIte] at hlast
          have hnotk : (m / 2 ^ k) % 2 ≠ 1 := fun hk1 => by
            have := hlast (hMeq ▸ hk1); rw [h0] at this; omega
          simp [prevB, hnotk]
        · left; rfl
      · have hMeq : M = m + 2 ^ (k + 1) := by rw [h1top, mul_one] at hdm; omega
        have hB : B = true := by rw [hb_eq, hMeq, bit_add_two_pow_top hm_lt (k + 1)]; simp
        have hR : R = (maskToFinset (k + 1) m).card + 1 := by rw [hr_eq, hMeq, hcard.2]
        refine ⟨m, (maskToFinset (k + 1) m).card, prevB, hm_in, Or.inr ⟨by rw [hMeq, hB, hR], ?_⟩⟩
        cases up
        · left; rfl
        · right
          simp only [↓reduceIte] at hlast
          have htop1 : (M / 2 ^ (k + 1)) % 2 = 1 := by rw [hMeq, bit_add_two_pow_top hm_lt (k + 1)]; simp
          have hk1 := hlast htop1
          rw [hMeq, bit_add_two_pow_top hm_lt k, ite_eq_right_iff.mpr (fun h => by omega)] at hk1
          simp [prevB, hk1]

/-- **Universal DP Ideal Enumeration Soundness:** `kGenIdeals α` contains every
`(idealMask I, I.rank)` of `fencePoset α` with no duplicates. -/
theorem kGenIdeals_exact (α : List ℕ) :
    ((kGenIdeals α).map Prod.fst).Nodup ∧
    ∀ m r : ℕ, (m, r) ∈ kGenIdeals α ↔
      ∃ I : OrderIdeal (fencePoset α), idealMask I = m ∧ I.rank = r := by
  have hspec := kGenIdealsLoop_spec (kEdgeDirs α)
  have hlen : (kEdgeDirs α).length = α.sum := by rw [kEdgeDirs_eq]; exact fenceEdgeDirs_length α
  unfold kGenIdeals
  constructor
  · have : ((kGenIdealsLoop (kEdgeDirs α) 2 [(0, 0, false), (1, 1, true)]).map
        (fun t => (t.1, t.2.1))).map Prod.fst =
        (kGenIdealsLoop (kEdgeDirs α) 2 [(0, 0, false), (1, 1, true)]).map Prod.fst := by
      simp [List.map_map, Function.comp_def]
    rw [this]; exact hspec.1
  · intro m r
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨m', r', b⟩, hmem, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      obtain ⟨⟨hlt, hadj⟩, hrcard, _⟩ := (hspec.2 (m', r', b)).mp hmem
      dsimp only at hlt hadj hrcard
      rw [hlen] at hlt hrcard
      let s := maskToFinset (α.sum + 1) m'
      have hs_mask : finsetMask s = m' := finsetMask_maskToFinset hlt
      have hlow : ∀ ⦃x y : Fin (α.sum + 1)⦄, y ∈ s → (fencePoset α).le x y → x ∈ s := by
        rw [fence_isLower_iff_adj]
        intro i hi
        have h1 := hadj i (by omega)
        have hdir : (kEdgeDirs α)[i]'(by omega) = fenceEdgeUp α i := by
          rw [← kEdgeUp_eq α i]; simp [kEdgeUp, List.getElem?_eq_getElem (by omega : i < (kEdgeDirs α).length)]
        rw [hdir] at h1
        have hmem_s : ∀ j (hj : j < α.sum + 1), (⟨j, hj⟩ : Fin (α.sum + 1)) ∈ s ↔ (m' / 2 ^ j) % 2 = 1 := by
          intro j hj; simp [s, maskToFinset]
        cases hu : fenceEdgeUp α i <;> simp only [hu, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
        · intro hm; exact (hmem_s (i + 1) (by omega)).mpr (h1 ((hmem_s i (by omega)).mp hm))
        · intro hm; exact (hmem_s i (by omega)).mpr (h1 ((hmem_s (i + 1) (by omega)).mp hm))
      exact ⟨⟨s, hlow⟩, hs_mask, hrcard.symm⟩
    · rintro ⟨I, rfl, rfl⟩
      set b := decide ((idealMask I / 2 ^ (kEdgeDirs α).length) % 2 = 1)
      refine ⟨(idealMask I, I.rank, b), (hspec.2 _).mpr ⟨⟨?_, ?_⟩, ?_, rfl⟩, rfl⟩
      · rw [hlen]; exact finsetMask_lt I.carrier
      · intro i hi
        have hi' : i < α.sum := by omega
        have hdir : (kEdgeDirs α)[i]'hi = fenceEdgeUp α i := by
          rw [← kEdgeUp_eq α i]; simp [kEdgeUp, List.getElem?_eq_getElem hi]
        rw [hdir]
        have hIadj := (fence_isLower_iff_adj α I.carrier).mp I.isLower i hi'
        have hbit : ∀ j (hj : j < α.sum + 1), (idealMask I / 2 ^ j) % 2 = 1 ↔ (⟨j, hj⟩ : Fin (α.sum + 1)) ∈ I.carrier := by
          intro j hj; rw [bit_idealMask I ⟨j, hj⟩]; by_cases hm : (⟨j, hj⟩ : Fin (α.sum + 1)) ∈ I <;> simp [hm]
        cases hu : fenceEdgeUp α i <;> simp only [hu, ↓reduceIte, Bool.false_eq_true] at hIadj ⊢
        · intro h1; exact (hbit (i + 1) (by omega)).mpr (hIadj ((hbit i (by omega)).mp h1))
        · intro h1; exact (hbit i (by omega)).mpr (hIadj ((hbit (i + 1) (by omega)).mp h1))
      · rw [hlen]; unfold idealMask OrderIdeal.rank; rw [maskToFinset_finsetMask]

/-- **Universal Exact Ideal Count:** `|L(fencePoset α)| = (kGenIdeals α).length`. -/
theorem card_orderIdeal_eq_kGenIdeals (α : List ℕ) :
    Fintype.card (OrderIdeal (fencePoset α)) = (kGenIdeals α).length := by
  have ⟨hnd, hex⟩ := kGenIdeals_exact α
  have hcard_eq : (Finset.univ : Finset (OrderIdeal (fencePoset α))).card =
      ((kGenIdeals α).map Prod.fst).toFinset.card := by
    refine Finset.card_bij (fun I _ => idealMask I) ?_ ?_ ?_
    · intro I _
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨(idealMask I, I.rank), (hex _ _).mpr ⟨I, rfl, rfl⟩, rfl⟩
    · intro I₁ _ I₂ _ h; exact idealMask_injective h
    · intro m hm
      rw [List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨⟨m', r⟩, hmem, rfl⟩
      obtain ⟨I, hIm, _⟩ := (hex m' r).mp hmem
      exact ⟨I, Finset.mem_univ _, hIm⟩
  rw [Finset.card_univ] at hcard_eq
  rw [hcard_eq, List.toFinset_card_of_nodup hnd, List.length_map]

/-- **Universal Exact Rank-Bucket Specification:** `kByRank α` lists the exact ideal masks at each rank `0..n`. -/
theorem kByRank_exact (α : List ℕ) :
    ∀ r (hr : r < (kByRank α).length) (m : ℕ),
      m ∈ (kByRank α)[r]'hr ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = r ∧ idealMask I = m := by
  have ⟨_, hex⟩ := kGenIdeals_exact α
  intro r hr m
  have hr' : r < α.sum + 2 := by simpa [kByRank] using hr
  simp only [kByRank, List.getElem_map, List.getElem_range, List.mem_map, List.mem_filter,
    nat_beq_eq_decide', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨m', r'⟩, ⟨hmem, rfl⟩, rfl⟩
    obtain ⟨I, hIm, hIr⟩ := (hex m' r').mp hmem
    exact ⟨I, hIr, hIm⟩
  · rintro ⟨I, rfl, rfl⟩
    exact ⟨(idealMask I, I.rank), ⟨(hex _ _).mpr ⟨I, rfl, rfl⟩, rfl⟩, rfl⟩

/-- **Universal Exact Rank-Count Formula:** `rankCount (fencePoset α) r = (kRankSeq α).getD r 0`. -/
theorem rankCount_eq_kRankSeq (α : List ℕ) (r : ℕ) (hr : r ≤ α.sum + 1) :
    rankCount (fencePoset α) r = (kRankSeq α)[r]'(by simp [kRankSeq, kByRank]; omega) := by
  have ⟨hnd, hex⟩ := kGenIdeals_exact α
  have hr_len : r < (kByRank α).length := by simp [kByRank]; omega
  have hnd_r : ((kByRank α)[r]'hr_len).Nodup := by
    have hsub : ((kByRank α)[r]'hr_len).Sublist ((kGenIdeals α).map Prod.fst) := by
      simp only [kByRank, List.getElem_map, List.getElem_range]
      exact (List.filter_sublist).map Prod.fst
    exact hnd.sublist hsub
  have hcard : rankCount (fencePoset α) r = ((kByRank α)[r]'hr_len).toFinset.card := by
    unfold rankCount
    refine Finset.card_bij (fun I _ => idealMask I) ?_ ?_ ?_
    · intro I hI
      rw [List.mem_toFinset, kByRank_exact α r hr_len]
      exact ⟨I, (Finset.mem_filter.mp hI).2, rfl⟩
    · intro I₁ _ I₂ _ h; exact idealMask_injective h
    · intro m hm
      rw [List.mem_toFinset, kByRank_exact α r hr_len] at hm
      obtain ⟨I, hIr, hIm⟩ := hm
      exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIr⟩, hIm⟩
  rw [hcard, List.toFinset_card_of_nodup hnd_r]
  simp [kRankSeq]

/-- Soundness of `kCheckInterlacing`: proves `HasGoalInterlacing (fencePoset α) (kTheorem12Goal α)`. -/
theorem kCheckInterlacing_sound (α : List ℕ) (h : kCheckInterlacing α = true) :
    HasGoalInterlacing (fencePoset α) (kTheorem12Goal α) := by
  set n := α.sum + 1
  have hcardV : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hrs_len : (kRankSeq α).length = n + 1 := by simp [kRankSeq, kByRank, n]
  have hgetD : ∀ j ≤ n, (kRankSeq α).getD j 0 = rankCount (fencePoset α) j := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < (kRankSeq α).length),
      Option.getD_some, rankCount_eq_kRankSeq α j hj]
  unfold kCheckInterlacing at h
  dsimp only at h
  cases hg : kTheorem12Goal α
  · rw [hg] at h
    dsimp only at h
    unfold HasGoalInterlacing HasSymmetricRanks
    rw [hcardV]
    intro r hr
    unfold kIsSymRanks at h
    dsimp only at h
    rw [hrs_len] at h
    have hstep := List.all_eq_true.mp h r (List.mem_range.mpr (by omega))
    simp only [nat_beq_eq_decide', decide_eq_true_eq, Nat.add_sub_cancel] at hstep
    rw [← hgetD r hr, ← hgetD (n - r) (by omega)]
    exact hstep
  · rw [hg] at h
    dsimp only at h
    unfold HasGoalInterlacing HasBottomInterlacingRanks
    rw [hcardV]
    unfold kIsBotInterlacing at h
    dsimp only at h
    rw [hrs_len] at h
    simp only [Nat.add_sub_cancel] at h
    have hgo : ∀ (fuel k : ℕ),
        kIsBotInterlacing.go (kRankSeq α) n fuel k = true →
        (∀ j, k ≤ j → j < k + fuel → 2 * j < n →
          (kRankSeq α).getD (n - j) 0 ≤ (kRankSeq α).getD j 0) ∧
        (∀ j, k ≤ j → j < k + fuel → 2 * j + 1 < n →
          (kRankSeq α).getD j 0 ≤ (kRankSeq α).getD (n - 1 - j) 0) := by
      intro fuel
      induction fuel with
      | zero => intro k _; exact ⟨fun _ _ _ => by omega, fun _ _ _ => by omega⟩
      | succ f ih =>
        intro k hok
        unfold kIsBotInterlacing.go at hok
        dsimp only at hok
        by_cases hgt : n - k < k
        · exact ⟨fun j hj _ h2 => by omega, fun j hj _ h2 => by omega⟩
        · by_cases heq : n - k = k
          · exact ⟨fun j hj _ h2 => by omega, fun j hj _ h2 => by omega⟩
          · have hblt_false : ∀ a b : ℕ, Nat.blt a b = false ↔ b ≤ a := fun a b => by
              rw [← Bool.not_eq_true, Nat.blt_eq]; omega
            have hblt : Nat.blt (n - k) k = false := (hblt_false _ _).mpr (by omega)
            have hbeq : Nat.beq (n - k) k = false := by rw [nat_beq_eq_decide']; simp [heq]
            rw [hblt, hbeq] at hok
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
              hblt_false] at hok
            rcases hok with ⟨⟨hok1, hok2⟩, hrest⟩
            have ih' := ih (k + 1) hrest
            constructor
            · intro j hkj hjf h2j
              by_cases hjk : j = k
              · subst hjk; exact hok1
              · exact ih'.1 j (by omega) (by omega) h2j
            · intro j hkj hjf h2j
              by_cases hjk : j = k
              · subst hjk
                have hlt1 : Nat.blt (j + 1) (n - j) = true := Nat.blt_eq.mpr (by omega)
                simp only [hlt1, ↓reduceIte, Bool.not_eq_true', hblt_false] at hok2
                have hsub : n - j - 1 = n - 1 - j := by omega
                rw [hsub] at hok2; exact hok2
              · exact ih'.2 j (by omega) (by omega) h2j
    have hres := hgo (n + 1) 0 h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [← hgetD (n - k) (by omega), ← hgetD k (by omega)]
      exact hres.1 k (Nat.zero_le _) (by omega) hk
    · rw [← hgetD k (by omega), ← hgetD (n - 1 - k) (by omega)]
      exact hres.2 k (Nat.zero_le _) (by omega) hk
  · rw [hg] at h
    dsimp only at h
    unfold HasGoalInterlacing HasTopInterlacingRanks
    rw [hcardV]
    unfold kIsTopInterlacing kIsBotInterlacing at h
    dsimp only at h
    rw [List.length_reverse, hrs_len] at h
    simp only [Nat.add_sub_cancel] at h
    have hgetRev : ∀ j ≤ n, (kRankSeq α).reverse.getD j 0 = rankCount (fencePoset α) (n - j) := by
      intro j hj
      have hjlt : j < (kRankSeq α).reverse.length := by rw [List.length_reverse, hrs_len]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some,
        List.getElem_reverse]
      have hidx : (kRankSeq α).length - 1 - j = n - j := by rw [hrs_len]; omega
      simp only [hidx]
      exact (rankCount_eq_kRankSeq α (n - j) (by omega)).symm
    have hgo : ∀ (fuel k : ℕ),
        kIsBotInterlacing.go (kRankSeq α).reverse n fuel k = true →
        (∀ j, k ≤ j → j < k + fuel → 2 * j < n →
          (kRankSeq α).reverse.getD (n - j) 0 ≤ (kRankSeq α).reverse.getD j 0) ∧
        (∀ j, k ≤ j → j < k + fuel → 2 * j + 1 < n →
          (kRankSeq α).reverse.getD j 0 ≤ (kRankSeq α).reverse.getD (n - 1 - j) 0) := by
      intro fuel
      induction fuel with
      | zero => intro k _; exact ⟨fun _ _ _ => by omega, fun _ _ _ => by omega⟩
      | succ f ih =>
        intro k hok
        unfold kIsBotInterlacing.go at hok
        dsimp only at hok
        by_cases hgt : n - k < k
        · exact ⟨fun j hj _ h2 => by omega, fun j hj _ h2 => by omega⟩
        · by_cases heq : n - k = k
          · exact ⟨fun j hj _ h2 => by omega, fun j hj _ h2 => by omega⟩
          · have hblt_false : ∀ a b : ℕ, Nat.blt a b = false ↔ b ≤ a := fun a b => by
              rw [← Bool.not_eq_true, Nat.blt_eq]; omega
            have hblt : Nat.blt (n - k) k = false := (hblt_false _ _).mpr (by omega)
            have hbeq : Nat.beq (n - k) k = false := by rw [nat_beq_eq_decide']; simp [heq]
            rw [hblt, hbeq] at hok
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
              hblt_false] at hok
            rcases hok with ⟨⟨hok1, hok2⟩, hrest⟩
            have ih' := ih (k + 1) hrest
            constructor
            · intro j hkj hjf h2j
              by_cases hjk : j = k
              · subst hjk; exact hok1
              · exact ih'.1 j (by omega) (by omega) h2j
            · intro j hkj hjf h2j
              by_cases hjk : j = k
              · subst hjk
                have hlt1 : Nat.blt (j + 1) (n - j) = true := Nat.blt_eq.mpr (by omega)
                simp only [hlt1, ↓reduceIte, Bool.not_eq_true', hblt_false] at hok2
                have hsub : n - j - 1 = n - 1 - j := by omega
                rw [hsub] at hok2; exact hok2
              · exact ih'.2 j (by omega) (by omega) h2j
    have hres := hgo (n + 1) 0 h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have h1 := hres.1 k (Nat.zero_le _) (by omega) hk
      rw [hgetRev (n - k) (by omega), hgetRev k (by omega)] at h1
      have hsub : n - (n - k) = k := by omega
      rwa [hsub] at h1
    · have h2 := hres.2 k (Nat.zero_le _) (by omega) hk
      rw [hgetRev k (by omega), hgetRev (n - 1 - k) (by omega)] at h2
      have hsub : n - (n - 1 - k) = k + 1 := by omega
      rwa [hsub] at h2

/-! ## Section 4: Composition Enumeration Completeness (`kComps`) -/

private theorem mem_kCompsAux_iff :
    ∀ (fuel m : ℕ) (α : List ℕ), m ≤ fuel →
      (α ∈ kCompsAux fuel m ↔ IsComposition α ∧ α.sum = m)
  | 0, 0, α, _ => by
    simp only [kCompsAux, List.mem_singleton, IsComposition]
    constructor
    · rintro rfl; exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
    · rintro ⟨hcomp, hsum⟩
      cases α with
      | nil => rfl
      | cons a _ => have := hcomp a (List.mem_cons_self ..); simp at hsum; omega
  | 0, _ + 1, _, hle => by omega
  | _ + 1, 0, α, _ => by
    simp only [kCompsAux, List.mem_singleton, IsComposition]
    constructor
    · rintro rfl; exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
    · rintro ⟨hcomp, hsum⟩
      cases α with
      | nil => rfl
      | cons a _ => have := hcomp a (List.mem_cons_self ..); simp at hsum; omega
  | fuel + 1, m + 1, α, hle => by
    simp only [kCompsAux, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨j, hj, rest, hrest, rfl⟩
      have ⟨hcomp, hsum⟩ := (mem_kCompsAux_iff fuel (m + 1 - (j + 1)) rest (by omega)).mp hrest
      refine ⟨fun x hx => ?_, by simp; omega⟩
      rcases List.mem_cons.mp hx with rfl | hxrest
      · omega
      · exact hcomp x hxrest
    · rintro ⟨hcomp, hsum⟩
      cases α with
      | nil => simp at hsum
      | cons a rest =>
        have ha : 1 ≤ a := hcomp a (List.mem_cons_self ..)
        simp only [List.sum_cons] at hsum
        refine ⟨a - 1, by omega, rest, ?_, by congr 1; omega⟩
        rw [mem_kCompsAux_iff fuel (m + 1 - (a - 1 + 1)) rest (by omega)]
        exact ⟨fun x hx => hcomp x (List.mem_cons_of_mem a hx), by omega⟩

theorem mem_kComps_iff (m : ℕ) (α : List ℕ) :
    α ∈ kComps m ↔ IsComposition α ∧ α.sum = m :=
  mem_kCompsAux_iff m m α le_rfl

/-! ## Section 5: Positive Linear-Extension Witness Soundness (`kCheckWitness`) -/

private theorem kIdxOf_lt_length_iff {x : ℕ} :
    ∀ {l : List ℕ}, kIdxOf x l < l.length ↔ x ∈ l
  | [] => by simp [kIdxOf]
  | a :: rest => by
    simp only [kIdxOf, List.length_cons, List.mem_cons, nat_beq_eq_decide']
    by_cases hax : a = x
    · subst hax; simp
    · simp only [hax, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne : x ≠ a := fun h => hax h.symm
      rw [Nat.add_comm 1 (kIdxOf x rest), Nat.succ_lt_succ_iff, kIdxOf_lt_length_iff]
      simp [hne]

private theorem getElem_kIdxOf {x : ℕ} :
    ∀ {l : List ℕ} (h : kIdxOf x l < l.length), l[kIdxOf x l]'h = x
  | [], h => by simp [kIdxOf] at h
  | a :: rest, h => by
    simp only [kIdxOf, nat_beq_eq_decide'] at h ⊢
    by_cases hax : a = x
    · subst hax; simp
    · simp only [hax, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have h' : kIdxOf x rest < rest.length := by simp only [List.length_cons] at h; omega
      have hget : (a :: rest)[1 + kIdxOf x rest]'h = rest[kIdxOf x rest]'h' := by
        have hcomm : 1 + kIdxOf x rest = kIdxOf x rest + 1 := Nat.add_comm 1 (kIdxOf x rest)
        simp only [hcomm, List.getElem_cons_succ]
      rw [hget]
      exact getElem_kIdxOf h'

private theorem kIdxOf_getElem_of_nodup :
    ∀ {l : List ℕ}, l.Nodup → ∀ (i : ℕ) (hi : i < l.length), kIdxOf (l[i]'hi) l = i
  | [], _, _, hi => by simp at hi
  | a :: rest, hnd, 0, _ => by simp [kIdxOf]
  | a :: rest, hnd, i + 1, hi => by
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_rest⟩
    have hi' : i < rest.length := by simpa using hi
    have hne : a ≠ rest[i]'hi' := fun h => ha_not (h ▸ List.getElem_mem hi')
    simp only [List.getElem_cons_succ, kIdxOf, nat_beq_eq_decide', hne, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [kIdxOf_getElem_of_nodup hnd_rest i hi']
    omega

private theorem nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.toFinset.card = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hcard => by
    by_cases ha : a ∈ rest
    · have h1 : (a :: rest).toFinset = rest.toFinset := by
        ext x; simp [ha]
      have h2 : rest.toFinset.card ≤ rest.length := List.toFinset_card_le rest
      rw [h1, List.length_cons] at hcard; omega
    · have ha' : a ∉ rest.toFinset := by simpa using ha
      rw [List.toFinset_cons, Finset.card_insert_of_notMem ha', List.length_cons] at hcard
      exact List.nodup_cons.mpr ⟨ha, nodup_of_toFinset_card_eq (by omega)⟩

/-- Construct an equivalence `L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)` from a validated
`kCheckLinExt α inv = true`, proving `IsLinearExtension (fencePoset α) L` and
`orderOfLabel (fenceDescs_spec α) L = kOrderFromInv (kFenceDescs α) inv`. -/
theorem kCheckLinExt_sound (α inv : List ℕ) (h : kCheckLinExt α inv = true) :
    ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      orderOfLabel (fenceDescs_spec α) L = kOrderFromInv (kFenceDescs α) inv := by
  set n := α.sum + 1
  unfold kCheckLinExt at h
  simp only [Bool.and_eq_true, nat_beq_eq_decide', decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.blt_eq] at h
  rcases h with ⟨⟨hlen, hall_mem⟩, hedge⟩
  have hmem_all : ∀ e < n, e ∈ inv := fun e he =>
    kIdxOf_lt_length_iff.mp (by rw [hlen]; exact hall_mem e he)
  have hnd_inv : inv.Nodup := by
    have hsub : (List.range n).toFinset ⊆ inv.toFinset := by
      intro e he
      rw [List.mem_toFinset, List.mem_range] at he
      exact List.mem_toFinset.mpr (hmem_all e he)
    have hcard_ge : n ≤ inv.toFinset.card := by
      have := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup (List.nodup_range), List.length_range] at this
    have hcard_le : inv.toFinset.card ≤ inv.length := List.toFinset_card_le inv
    have hcard_eq : inv.toFinset.card = inv.length := by omega
    exact nodup_of_toFinset_card_eq hcard_eq
  have hlt_all : ∀ i (hi : i < inv.length), inv[i]'hi < n := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨i, hi, hge⟩
    have hsub : (List.range n).toFinset ⊆ inv.toFinset := by
      intro e he
      rw [List.mem_toFinset, List.mem_range] at he
      exact List.mem_toFinset.mpr (hmem_all e he)
    have hnot_in : inv[i]'hi ∉ (List.range n).toFinset := by
      rw [List.mem_toFinset, List.mem_range]; omega
    have hssub : (List.range n).toFinset ⊂ inv.toFinset :=
      Finset.ssubset_iff_of_subset hsub |>.mpr ⟨inv[i]'hi, List.mem_toFinset.mpr (List.getElem_mem hi), hnot_in⟩
    have hlt := Finset.card_lt_card hssub
    rw [List.toFinset_card_of_nodup (List.nodup_range), List.length_range,
      List.toFinset_card_of_nodup hnd_inv, hlen] at hlt
    omega
  let L : Fin n ≃ Fin n :=
    { toFun := fun e => ⟨kIdxOf e.val inv, hall_mem e.val e.isLt⟩
      invFun := fun i => ⟨inv[i.val]'(by omega), hlt_all i.val (by omega)⟩
      left_inv := fun e => Fin.ext (getElem_kIdxOf (by rw [hlen]; exact hall_mem e.val e.isLt))
      right_inv := fun i => Fin.ext (kIdxOf_getElem_of_nodup hnd_inv i.val (by omega)) }
  refine ⟨L, ?_, ?_⟩
  · rw [isLinearExtension_fence_iff]
    intro i hi
    have h1 := hedge i hi
    rw [kEdgeUp_eq α i] at h1
    cases hup : fenceEdgeUp α i <;> simp only [hup, ↓reduceIte, Bool.false_eq_true, Nat.blt_eq] at h1 ⊢
    · exact Fin.lt_def.mpr h1
    · exact Fin.lt_def.mpr h1
  · unfold orderOfLabel kOrderFromInv
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    have hi_n : i < inv.length := by simpa using hi2
    simp only [List.getElem_map, List.getElem_finRange]
    have hdesc_len : (kFenceDescs α).length = n := (fenceDescs_spec α).len_eq
    have hval_lt : inv[i]'hi_n < (kFenceDescs α).length := by
      rw [hdesc_len]; exact hlt_all i hi_n
    simp only [descAt, L, Equiv.coe_fn_symm_mk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hval_lt]
    rfl

theorem kFullLCD_eq_runFullLCD (isMode1 : Bool) (n : ℕ) (byRank : List (List ℕ))
    (order : List ElemDesc) (fuel : ℕ) :
    kFullLCD isMode1 n byRank order fuel = runFullLCD isMode1 n byRank order fuel := by
  have haux : ∀ (order scanOrder : List ElemDesc) (fuel r : ℕ)
      (curKeyed : List (ℕ × ℕ)) (restBuckets : List (List ℕ)) (used : ℕ),
      kFullLCDAux isMode1 n order scanOrder fuel r curKeyed restBuckets used =
        runFullLCDAux isMode1 n order scanOrder fuel r curKeyed restBuckets used := by
    intro order scanOrder fuel
    induction fuel with
    | zero => intros; rfl
    | succ f ih =>
      intro r curKeyed restBuckets used
      unfold kFullLCDAux runFullLCDAux
      cases findNextRank isMode1 order used r curKeyed restBuckets with
      | none => rfl
      | some tup =>
        rcases tup with ⟨r', start, remKeyed, restBuckets'⟩
        dsimp only; rw [ih]
  unfold kFullLCD runFullLCD
  cases byRank with
  | nil => rfl
  | cons b0 rest => exact haux _ _ _ _ _ _ _

/-- **Universal Positive Witness Soundness:** if `kCheckWitness (mode == .mode1) α inv = true`,
then there exists a linear extension `L` of `fencePoset α` whose `lcd mode` satisfies
`kTheorem12Goal α`. -/
theorem kCheckWitness_sound (mode : LexMode) (α inv : List ℕ)
    (h : kCheckWitness (mode == .mode1) α inv = true) :
    ∃ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1),
      IsLinearExtension (fencePoset α) L ∧
      SatisfiesGoal (kTheorem12Goal α) (lcd mode (fencePoset α) L) := by
  unfold kCheckWitness at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hlin, hgood⟩
  obtain ⟨L, hL, hord⟩ := kCheckLinExt_sound α inv hlin
  refine ⟨L, hL, ?_⟩
  rw [satisfiesGoal_iff_all_goalOk]
  have hrun := runFullLCD_sound (fenceDescs_spec α) mode L (kByRank α) (kGenIdeals α).length
    (by simp [kByRank]) (by rw [card_orderIdeal_eq_kGenIdeals α]) (kByRank_exact α)
  rw [← kFullLCD_eq_runFullLCD, hord] at hrun
  have hby_eq : (List.range (α.sum + 1 + 1)).map
      (fun r => ((kGenIdeals α).filter fun p => Nat.beq p.2 r).map Prod.fst) = kByRank α := rfl
  rw [hby_eq, hrun] at hgood
  intro c hc
  rw [Fintype.card_fin]
  exact List.all_eq_true.mp hgood (c.botRank, c.topRank) (List.mem_map_of_mem hc)

/-- Batch witness soundness: every `(α, inv)` in a verified batch has a good linear extension. -/
theorem kCheckWitnessBatch_sound (mode : LexMode) (entries : List (List ℕ × List ℕ))
    (h : kCheckWitnessBatch (mode == .mode1) entries = true) :
    ∀ p ∈ entries, ∃ L : Fin (p.1.sum + 1) ≃ Fin (p.1.sum + 1),
      IsLinearExtension (fencePoset p.1) L ∧
      SatisfiesGoal (kTheorem12Goal p.1) (lcd mode (fencePoset p.1) L) := by
  intro p hp
  exact kCheckWitness_sound mode p.1 p.2 (List.all_eq_true.mp h p hp)

/-! ## Section 6: General Exhaustive Refutation Soundness (Mode 1, Mode 2, Palindromic Half) -/

private theorem modeKey_insert_lt_iff' {n : ℕ} {P : FinPoset (Fin n)} (mode : LexMode)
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
  | mode1 => simp only [lexLT, hJ₁, hJ₂]; exact lexIncLT_insert_iff L I.carrier he₁ he₂
  | mode2 => simp only [lexLT, hJ₁, hJ₂]; exact lexWordLT_insert_iff L I.carrier he₁ he₂

private theorem filterNotIn_map' {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (L : Fin n ≃ Fin n) (I : OrderIdeal P) :
    ∀ (l : List (Fin n)),
      filterNotIn (idealMask I) (l.map fun i => descAt spec (L.symm i)) =
        (l.filter fun i => decide (L.symm i ∉ I)).map (fun i => descAt spec (L.symm i))
  | [] => rfl
  | a :: rest => by
    simp only [List.map_cons, filterNotIn, List.filter_cons]
    have hbit : Nat.beq (Nat.mod (Nat.div (idealMask I) (descAt spec (L.symm a)).1) 2) 0 =
        decide (L.symm a ∉ I) := by
      rw [nat_beq_eq_decide']
      change decide ((idealMask I / (descAt spec (L.symm a)).1) % 2 = 0) = _
      rw [descAt, spec.pow_eq (L.symm a), bit_idealMask I (L.symm a)]
      by_cases hm : L.symm a ∈ I <;> simp [hm]
    rw [hbit]
    cases decide (L.symm a ∉ I) <;> simp [filterNotIn_map' spec L I rest]

private theorem removePow_map_singleton' {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (L : Fin n ≃ Fin n) {I : OrderIdeal P} {e : Fin n}
    (hcar : I.carrier = {e}) :
    ∀ (l : List (Fin n)), l.Nodup →
      removePow (2 ^ e.val) (l.map fun i => descAt spec (L.symm i)) =
        filterNotIn (idealMask I) (l.map fun i => descAt spec (L.symm i))
  | [], _ => rfl
  | a :: rest, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_rest⟩
    rw [filterNotIn_map' spec L I (a :: rest)]
    simp only [List.map_cons, removePow, List.filter_cons]
    have hpow : (descAt spec (L.symm a)).1 = 2 ^ (L.symm a).val := spec.pow_eq (L.symm a)
    have hmem_iff : ∀ x : Fin n, L.symm x ∉ I ↔ L.symm x ≠ e := fun x => by
      change L.symm x ∉ I.carrier ↔ _; rw [hcar]; simp
    have hbeq : Nat.beq (descAt spec (L.symm a)).1 (2 ^ e.val) = decide (L.symm a = e) := by
      rw [nat_beq_eq_decide', hpow]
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
        rw [hmem_iff j]; intro hj_eq
        have : j = a := L.symm.injective (hj_eq.trans heq.symm)
        subst this; exact ha_not hj
      rw [List.filter_eq_self.mpr fun j hj => decide_eq_true_eq.mpr (hall_ne j hj)]
    · have hdec : decide (L.symm a ∉ I) = true := decide_eq_true_eq.mpr ((hmem_iff a).mpr heq)
      simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hdec, List.map_cons]
      rw [removePow_map_singleton' spec L hcar rest hnd_rest, filterNotIn_map' spec L I rest]

private theorem findNextRank_sound' {n : ℕ} {P : FinPoset (Fin n)} {descs : List ElemDesc}
    (spec : FenceDescSpec P descs) (mode : LexMode) (L : Fin n ≃ Fin n)
    {used : ℕ} {left : Finset (OrderIdeal P)} (hm : UsedMatches used left) :
    ∀ (restBuckets : List (List ℕ)) (r : ℕ) (curKeyed : List (ℕ × ℕ)),
      (∀ I ∈ left, r ≤ I.rank) →
      KeyedBucketMatches L left r curKeyed →
      (∀ k (hk : k < restBuckets.length) (m : ℕ),
        m ∈ restBuckets[k]'hk ↔ ∃ I : OrderIdeal P, I.rank = r + 1 + k ∧ idealMask I = m) →
      match findNextRank (mode == .mode1) (orderOfLabel spec L) used r curKeyed restBuckets with
      | none => ∀ I ∈ left, r + restBuckets.length < I.rank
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
      have hne : left.Nonempty := by rcases hcands with ⟨I, hI⟩; exact ⟨I, (Finset.mem_filter.mp hI).1⟩
      have hr_eq : r = minRank left hne := by
        apply le_antisymm
        · rcases exists_mem_minRank left hne with ⟨I, hI⟩
          rw [← (Finset.mem_filter.mp hI).2]; exact hge I (Finset.mem_filter.mp hI).1
        · rcases hcands with ⟨I, hI⟩
          rw [← (Finset.mem_filter.mp hI).2]; exact minRank_le hne (Finset.mem_filter.mp hI).1
      have hstartM' : startM = idealMask (pickLexMin mode L
          (left.filter (fun I => I.rank = minRank left hne)) (exists_mem_minRank left hne)) := by
        convert hstartM using 2; congr 1; ext I; simp [hr_eq]
      have hremK' : KeyedBucketMatches L (left.erase (pickLexMin mode L
          (left.filter (fun I => I.rank = minRank left hne)) (exists_mem_minRank left hne)))
          r remKeyed := by
        have hpeq : pickLexMin mode L (left.filter (fun I => I.rank = minRank left hne))
            (exists_mem_minRank left hne) = pickLexMin mode L (left.filter (fun I => I.rank = r)) hcands := by
          congr 1; ext I; simp [hr_eq]
        rw [hpeq]; exact hremK
      exact ⟨hne, hr_eq, rfl, hstartM', hge, hremK', hrest⟩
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
          simp only [List.getElem_cons_zero, Nat.add_zero] at h
          exact h
        have hk1 := keyBucket_matches spec L hm (r + 1) nextRaw hraw0
        have htail : ∀ k (hk' : k < tail.length) (m : ℕ),
            m ∈ tail[k]'hk' ↔ ∃ I : OrderIdeal P, I.rank = (r + 1) + 1 + k ∧ idealMask I = m := by
          intro k hk' m
          have h := hrest (k + 1) (by simp; omega) m
          simp only [List.getElem_cons_succ] at h
          have heq : r + 1 + (k + 1) = (r + 1) + 1 + k := by omega
          rwa [heq] at h
        have ih := findNextRank_sound' spec mode L hm tail (r + 1)
          (keyBucket (orderOfLabel spec L) used nextRaw) hge1 hk1 htail
        cases hfn : findNextRank (mode == .mode1) (orderOfLabel spec L) used (r + 1)
            (keyBucket (orderOfLabel spec L) used nextRaw) tail with
        | none =>
          dsimp only; rw [hfn]; rw [hfn] at ih
          intro I hI; have := ih I hI; simp only [List.length_cons]; omega
        | some tup =>
          dsimp only; rw [hfn]; rcases tup with ⟨r', sm, rk, rb'⟩
          rw [hfn] at ih; rcases ih with ⟨hne, hr', hlen', hsm, hge', hrk, hrb'⟩
          exact ⟨hne, hr', by simp only [List.length_cons]; omega, hsm, hge', hrk, hrb'⟩

/-- Prefix bitmask `finsetMask { x | L x < k }` for any `L : Fin n ≃ Fin n`. -/
def prefMask {n : ℕ} (L : Fin n ≃ Fin n) (k : ℕ) : ℕ :=
  finsetMask (Finset.univ.filter fun x : Fin n => (L x).val < k)

/-- Prefix chain-0 used bitset `∑_{j=0}^k 2^{prefMask L j}`. -/
def prefUsed {n : ℕ} (L : Fin n ≃ Fin n) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), 2 ^ prefMask L j

private theorem prefMask_step {n : ℕ} (L : Fin n ≃ Fin n) {k : ℕ} (hk : k < n) :
    prefMask L (k + 1) = prefMask L k + 2 ^ (L.symm ⟨k, hk⟩).val := by
  unfold prefMask
  have hset : (Finset.univ.filter fun x : Fin n => (L x).val < k + 1) =
      insert (L.symm ⟨k, hk⟩) (Finset.univ.filter fun x : Fin n => (L x).val < k) := by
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
  have hnot : L.symm ⟨k, hk⟩ ∉ Finset.univ.filter (fun x : Fin n => (L x).val < k) := by simp
  rw [hset]; unfold finsetMask; rw [Finset.sum_insert hnot, Nat.add_comm]

private theorem prefIdeal {n : ℕ} {P : FinPoset (Fin n)} (L : Fin n ≃ Fin n)
    (hL : IsLinearExtension P L) (k : ℕ) :
    ∃ I : OrderIdeal P,
      I.carrier = Finset.univ.filter (fun x : Fin n => (L x).val < k) ∧
      idealMask I = prefMask L k ∧
      I.rank = min k n := by
  let s := Finset.univ.filter (fun x : Fin n => (L x).val < k)
  have hlow : ∀ ⦃x y : Fin n⦄, y ∈ s → P.le x y → x ∈ s := by
    intro x y hy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (Fin.le_def.mp (hL x y hxy)) (Finset.mem_filter.mp hy).2⟩
  refine ⟨⟨s, hlow⟩, rfl, rfl, ?_⟩
  unfold OrderIdeal.rank
  have hbij : s.card = (Finset.univ.filter fun i : Fin n => i.val < k).card := by
    refine Finset.card_bij (fun x _ => L x)
      (fun x hx => by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
      (fun _ _ _ _ h => L.injective h)
      (fun i hi => ⟨L.symm i, by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hi ⊢
        exact hi, L.apply_symm_apply i⟩)
  rw [hbij]
  have : (Finset.univ.filter fun i : Fin n => i.val < k).card = (Finset.range (min k n)).card := by
    refine Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hi).2 i.isLt))
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => by
        rw [Finset.mem_range] at hj
        exact ⟨⟨j, lt_of_lt_of_le hj (Nat.min_le_right k n)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hj (Nat.min_le_left k n)⟩, rfl⟩)
  rw [this, Finset.card_range]

private theorem mode1_chain0_is_pref_gen {n : ℕ} {P : FinPoset (Fin n)}
    (L : Fin n ≃ Fin n) (hL : IsLinearExtension P L) :
    have hne : (Finset.univ : Finset (OrderIdeal P)).Nonempty := ⟨OrderIdeal.bot P, Finset.mem_univ _⟩
    let start := pickLexMin .mode1 L (Finset.univ.filter (fun I : OrderIdeal P =>
      I.rank = minRank Finset.univ hne)) (exists_mem_minRank Finset.univ hne)
    let res := extendChain .mode1 P L start (Finset.univ.erase start)
    start = OrderIdeal.bot P ∧
    UsedMatches (prefUsed L n) res.2 ∧
    (∀ I ∈ res.2, 1 ≤ I.rank) := by
  have hne : (Finset.univ : Finset (OrderIdeal P)).Nonempty := ⟨OrderIdeal.bot P, Finset.mem_univ _⟩
  have hmin0 : minRank (Finset.univ : Finset (OrderIdeal P)) hne = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa using minRank_le (P := P) hne (Finset.mem_univ (OrderIdeal.bot P))
  set cands0 := (Finset.univ : Finset (OrderIdeal P)).filter (fun I => I.rank = minRank Finset.univ hne)
  have hstart_bot : pickLexMin .mode1 L cands0 (exists_mem_minRank Finset.univ hne) = OrderIdeal.bot P := by
    refine pickLexMin_eq_of_min .mode1 L _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hmin0]⟩) fun J hJ => ?_
    have hJr : J.rank = 0 := by rw [(Finset.mem_filter.mp hJ).2, hmin0]
    have hJbot : J = OrderIdeal.bot P := by ext x; simp [Finset.card_eq_zero.mp hJr, OrderIdeal.bot]
    rw [hJbot]
  have hpref_ext : ∀ (rem k : ℕ) (_hkr : k + rem = n)
      (Ik : OrderIdeal P) (_hIk : Ik.carrier = Finset.univ.filter fun x : Fin n => (L x).val < k)
      (left : Finset (OrderIdeal P)),
      UsedMatches (prefUsed L k) left →
      (∀ I : OrderIdeal P, k < I.rank → I ∈ left) →
      UsedMatches (prefUsed L n) (extendChain .mode1 P L Ik left).2 := by
    intro rem
    induction rem with
    | zero =>
      intro k hkr Ik hIk left hm _
      have hk : k = n := by omega
      have hIkrank : Ik.rank = n := by
        obtain ⟨I', hI'c, _, hI'r⟩ := prefIdeal L hL n
        have : Ik = I' := OrderIdeal.ext (by rw [hIk, hk, hI'c])
        rw [this, hI'r]; exact min_self n
      have hnoups : ¬ (left.filter (fun J => Covers P Ik J)).Nonempty := by
        rintro ⟨J, hJ⟩
        have hcov := (Finset.mem_filter.mp hJ).2
        have := J.rank_le_card; rw [Fintype.card_fin] at this
        have := hcov.2; omega
      have hext : extendChain .mode1 P L Ik left = ([Ik], left) := by
        conv_lhs => rw [extendChain_eq]
        simp [hnoups]
      rw [hext]; dsimp only
      have hpu : prefUsed L k = prefUsed L n := congrArg (prefUsed L) hk
      rwa [← hpu]
    | succ r ih =>
      intro k hkr Ik hIk left hm hall_gt
      have hk : k < n := by omega
      obtain ⟨Ik1, hIk1_car, hIk1_mask, hIk1_rank⟩ := prefIdeal L hL (k + 1)
      obtain ⟨Ik0, hIk0_car, _, hIk0_rank⟩ := prefIdeal L hL k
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
      have hcov : Covers P Ik Ik1 :=
        ⟨by rw [hIk1_ins]; exact Finset.subset_insert _ _, by rw [hIk_rank, hIk1_rank]; omega⟩
      have hIk1_left : Ik1 ∈ left := hall_gt Ik1 (by rw [hIk1_rank]; omega)
      set ups := left.filter (fun J => Covers P Ik J)
      have hIk1_ups : Ik1 ∈ ups := Finset.mem_filter.mpr ⟨hIk1_left, hcov⟩
      have hups : ups.Nonempty := ⟨Ik1, hIk1_ups⟩
      have hpick : pickLexMin .mode1 L ups hups = Ik1 := by
        refine pickLexMin_eq_of_min .mode1 L hups hIk1_ups fun J hJ => ?_
        obtain ⟨e', he', hcar'⟩ := covers_iff_exists_insert.mp (Finset.mem_filter.mp hJ).2
        by_cases hee' : e = e'
        · rw [OrderIdeal.ext (by rw [hcar', ← hee', hIk1_ins] : J.carrier = Ik1.carrier)]
        · apply le_of_lt
          rw [modeKey_insert_lt_iff' .mode1 L he_not he' hIk1_ins hcar']
          have he'_ge : k ≤ (L e').val := by
            by_contra hlt; exact he' (by rw [hIk]; simp; omega)
          have hne_val : (L e').val ≠ k := fun heq =>
            hee' (L.eq_symm_apply.mpr (Fin.ext heq)).symm
          simp only [e, Equiv.apply_symm_apply]
          exact Fin.lt_def.mpr (by change k < (L e').val; omega)
      have hext : extendChain .mode1 P L Ik left =
          (Ik :: (extendChain .mode1 P L Ik1 (left.erase Ik1)).1,
           (extendChain .mode1 P L Ik1 (left.erase Ik1)).2) := by
        conv_lhs => rw [extendChain_eq]
        simp [ups, hups, hpick]
      rw [hext]
      have hm1 : UsedMatches (prefUsed L (k + 1)) (left.erase Ik1) := by
        have hpu : prefUsed L (k + 1) = prefUsed L k + 2 ^ idealMask Ik1 := by
          unfold prefUsed; rw [Finset.sum_range_succ, hIk1_mask]
        rw [hpu]; exact usedMatches_erase hm hIk1_left
      exact ih (k + 1) (by omega) Ik1 hIk1_car (left.erase Ik1) hm1 fun I hIr =>
        Finset.mem_erase.mpr ⟨fun heq => by subst heq; rw [hIk1_rank] at hIr; omega, hall_gt I (by omega)⟩
  refine ⟨hstart_bot, ?_, ?_⟩
  · rw [hstart_bot]
    have hbot_car : (OrderIdeal.bot P).carrier = Finset.univ.filter (fun x : Fin n => (L x).val < 0) := by
      ext x; simp [OrderIdeal.bot]
    have hm0 : UsedMatches (prefUsed L 0) (Finset.univ.erase (OrderIdeal.bot P)) := by
      have : prefUsed L 0 = 0 + 2 ^ idealMask (OrderIdeal.bot P) := by
        simp [prefUsed, prefMask, idealMask_bot, finsetMask]
      rw [this]; exact usedMatches_erase usedMatches_univ (Finset.mem_univ _)
    exact hpref_ext n 0 (Nat.zero_add n) (OrderIdeal.bot P) hbot_car _ hm0 fun I hIr =>
      Finset.mem_erase.mpr ⟨fun heq => by subst heq; simp at hIr, Finset.mem_univ _⟩
  · intro I hI
    rw [hstart_bot] at hI
    have hspec := extendChain_spec .mode1 P L (OrderIdeal.bot P)
      (Finset.univ.erase (OrderIdeal.bot P)) (Finset.notMem_erase _ _)
    have hne : I ≠ OrderIdeal.bot P := (Finset.mem_erase.mp (hspec.2.2.2.1 hI)).1
    by_contra hlt
    have hr0 : I.rank = 0 := by omega
    exact hne (by ext x; simp [Finset.card_eq_zero.mp hr0, OrderIdeal.bot])

private theorem kCheckRank1_sound (α : List ℕ) (g : CDGoal) (mode : LexMode)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) :
    ∀ (l : List (Fin (α.sum + 1))) (used : ℕ) (left : Finset (OrderIdeal (fencePoset α))),
      UsedMatches used left →
      (∀ I ∈ left, 1 ≤ I.rank) →
      (∀ I ∈ left, I.rank = 1 → ∃ i ∈ l, I.carrier = {L.symm i}) →
      l.Pairwise (fun i j => match mode with | .mode1 => i < j | .mode2 => j < i) →
      match kCheckRank1 (α.sum + 1) g (scanOrderOfLabel (fenceDescs_spec α) mode L)
          (l.map fun i => descAt (fenceDescs_spec α) (L.symm i)) used with
      | none =>
        ∃ c ∈ lcdAux mode (fencePoset α) L left, goalOk (α.sum + 1) g c.botRank c.topRank = false
      | some used1 =>
        ∃ left1 : Finset (OrderIdeal (fencePoset α)),
          UsedMatches used1 left1 ∧
          (∀ I ∈ left1, 2 ≤ I.rank) ∧
          (∀ c ∈ lcdAux mode (fencePoset α) L left1, c ∈ lcdAux mode (fencePoset α) L left)
  | [], used, left, hm, hge1, hall1, _ => by
    simp only [List.map_nil, kCheckRank1]
    refine ⟨left, hm, fun I hI => ?_, fun _ hc => hc⟩
    have h1 := hge1 I hI
    have hne1 : I.rank ≠ 1 := by
      intro hr1; obtain ⟨_, hi, _⟩ := hall1 I hI hr1; exact List.not_mem_nil hi
    omega
  | a :: rest, used, left, hm, hge1, hall1, hord => by
    rcases List.pairwise_cons.mp hord with ⟨ha_lt, hord_rest⟩
    simp only [List.map_cons, kCheckRank1]
    set d := descAt (fenceDescs_spec α) (L.symm a)
    have hd1 : d.1 = 2 ^ (L.symm a).val := (fenceDescs_spec α).pow_eq (L.symm a)
    cases hmin_a : (Nat.beq d.2.1 0 && Nat.beq d.2.2 0)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine kCheckRank1_sound α g mode L rest used left hm hge1 ?_ hord_rest
      intro I hI hIr
      obtain ⟨i, hi, hcar⟩ := hall1 I hI hIr
      rcases List.mem_cons.mp hi with rfl | hirest
      · exfalso
        have htrue := (fence_minimal_iff_lo_zero α (L.symm i)).mpr ⟨I, hcar⟩
        rw [htrue] at hmin_a; exact Bool.noConfusion hmin_a
      · exact ⟨i, hirest, hcar⟩
    · obtain ⟨Ia, hIa_car⟩ := (fence_minimal_iff_lo_zero α (L.symm a)).mp hmin_a
      have hIa_mask : idealMask Ia = d.1 := by rw [hd1]; unfold idealMask finsetMask; rw [hIa_car]; simp
      have hIa_rank : Ia.rank = 1 := by unfold OrderIdeal.rank; rw [hIa_car]; simp
      cases hused : usedBit used d.1
      · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        have hIa_left : Ia ∈ left := by
          have := hm Ia; rw [hIa_mask, hused] at this; simpa using this.symm
        have hne : left.Nonempty := ⟨Ia, hIa_left⟩
        have hmin1 : minRank left hne = 1 := by
          apply le_antisymm
          · calc minRank left hne ≤ Ia.rank := minRank_le hne hIa_left
              _ = 1 := hIa_rank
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
            have hIa_ins : Ia.carrier = insert (L.symm a) (OrderIdeal.bot (fencePoset α)).carrier := by
              rw [hIa_car]; simp [OrderIdeal.bot]
            have hJ_ins : J.carrier = insert (L.symm j) (OrderIdeal.bot (fencePoset α)).carrier := by
              rw [hJcar]; simp [OrderIdeal.bot]
            rw [modeKey_insert_lt_iff' mode L (Finset.notMem_empty _) (Finset.notMem_empty _) hIa_ins hJ_ins]
            simpa using ha_lt j hjrest
        have hm_er : UsedMatches (used + 2 ^ idealMask Ia) (left.erase Ia) :=
          usedMatches_erase hm hIa_left
        have hrem_eq : removePow d.1 (scanOrderOfLabel (fenceDescs_spec α) mode L) =
            filterNotIn (idealMask Ia) (scanOrderOfLabel (fenceDescs_spec α) mode L) := by
          rw [hd1]
          cases mode with
          | mode1 =>
            exact removePow_map_singleton' (fenceDescs_spec α) L hIa_car
              (List.finRange (α.sum + 1)) (List.nodup_finRange _)
          | mode2 =>
            simp only [scanOrderOfLabel, orderOfLabel, ← List.map_reverse]
            exact removePow_map_singleton' (fenceDescs_spec α) L hIa_car
              (List.finRange (α.sum + 1)).reverse (List.nodup_reverse.mpr (List.nodup_finRange _))
        have hext := extendRem_sound (fenceDescs_spec α) mode L (α.sum + 1 - 1) Ia
          (used + 2 ^ idealMask Ia) (left.erase Ia) hm_er (Finset.notMem_erase Ia left) (by omega)
        set res := extendChain mode (fencePoset α) L Ia (left.erase Ia)
        have hspec := extendChain_spec mode (fencePoset α) L Ia (left.erase Ia) (Finset.notMem_erase Ia left)
        let ch : SaturatedChain (fencePoset α) := ⟨res.1, hspec.1, hspec.2.2.1⟩
        have hbot : ch.botRank = 1 := by
          unfold SaturatedChain.botRank SaturatedChain.bot ch
          have hhd : res.1.head hspec.1 = Ia := by
            have := hspec.2.1; rw [List.head?_eq_some_head hspec.1] at this; exact Option.some.inj this
          rw [hhd, hIa_rank]
        have hcons : lcdAux mode (fencePoset α) L left = ch :: lcdAux mode (fencePoset α) L res.2 := by
          simpa [cands, hpick, res, ch] using lcdAux_cons_of_nonempty mode (fencePoset α) L hne
        dsimp only at hext
        rw [← hrem_eq, hIa_mask, hIa_rank, show (2 : ℕ) ^ d.1 = Nat.pow 2 d.1 from rfl] at hext
        cases hok : goalOk (α.sum + 1) g 1 (extendRem (α.sum + 1 - 1) d.1 1 (used + Nat.pow 2 d.1)
            (removePow d.1 (scanOrderOfLabel (fenceDescs_spec α) mode L))).1
        · simp only [Bool.not_false, ↓reduceIte]
          exact ⟨ch, by rw [hcons]; exact List.mem_cons_self .., by rw [hbot, ← hext.1]; exact hok⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hge1' : ∀ I ∈ res.2, 1 ≤ I.rank := fun I hI =>
            hge1 I (Finset.mem_of_mem_erase (hspec.2.2.2.1 hI))
          have hall1' : ∀ I ∈ res.2, I.rank = 1 → ∃ i ∈ rest, I.carrier = {L.symm i} := by
            intro I hI hIr
            have hIer := hspec.2.2.2.1 hI
            obtain ⟨i, hi, hcar⟩ := hall1 I (Finset.mem_of_mem_erase hIer) hIr
            rcases List.mem_cons.mp hi with rfl | hirest
            · exact absurd (OrderIdeal.ext (hcar.trans hIa_car.symm)) (Finset.mem_erase.mp hIer).1
            · exact ⟨i, hirest, hcar⟩
          have ih := kCheckRank1_sound α g mode L rest
            (extendRem (α.sum + 1 - 1) d.1 1 (used + Nat.pow 2 d.1)
              (removePow d.1 (scanOrderOfLabel (fenceDescs_spec α) mode L))).2
            res.2 hext.2 hge1' hall1' hord_rest
          cases hrec : kCheckRank1 (α.sum + 1) g (scanOrderOfLabel (fenceDescs_spec α) mode L)
              (rest.map fun i => descAt (fenceDescs_spec α) (L.symm i))
              (extendRem (α.sum + 1 - 1) d.1 1 (used + Nat.pow 2 d.1)
                (removePow d.1 (scanOrderOfLabel (fenceDescs_spec α) mode L))).2 with
          | none =>
            rw [hrec] at ih; obtain ⟨c, hc, hbad⟩ := ih
            exact ⟨c, by rw [hcons]; exact List.mem_cons_of_mem ch hc, hbad⟩
          | some used1 =>
            rw [hrec] at ih; obtain ⟨left1, hm1, hge2, hsub⟩ := ih
            exact ⟨left1, hm1, hge2, fun c hc => by rw [hcons]; exact List.mem_cons_of_mem ch (hsub c hc)⟩
      · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hIa_not : Ia ∉ left := by
          have := hm Ia; rw [hIa_mask, hused] at this; exact of_decide_eq_true this.symm
        refine kCheckRank1_sound α g mode L rest used left hm hge1 ?_ hord_rest
        intro I hI hIr
        obtain ⟨i, hi, hcar⟩ := hall1 I hI hIr
        rcases List.mem_cons.mp hi with rfl | hirest
        · exact absurd (OrderIdeal.ext (hcar.trans hIa_car.symm) ▸ hI) hIa_not
        · exact ⟨i, hirest, hcar⟩

private theorem kCheckFailsAux_sound (α : List ℕ) (g : CDGoal) (mode : LexMode)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) :
    ∀ (fuel r : ℕ) (curKeyed : List (ℕ × ℕ)) (restBuckets : List (List ℕ))
      (used : ℕ) (left : Finset (OrderIdeal (fencePoset α))),
      UsedMatches used left →
      (∀ I ∈ left, r ≤ I.rank) →
      KeyedBucketMatches L left r curKeyed →
      (∀ k (hk : k < restBuckets.length) (m : ℕ),
        m ∈ restBuckets[k]'hk ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = r + 1 + k ∧ idealMask I = m) →
      kCheckFailsAux (mode == .mode1) (α.sum + 1) g (orderOfLabel (fenceDescs_spec α) L)
        (scanOrderOfLabel (fenceDescs_spec α) mode L) fuel r curKeyed restBuckets used = true →
      ∃ c ∈ lcdAux mode (fencePoset α) L left, goalOk (α.sum + 1) g c.botRank c.topRank = false
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [kCheckFailsAux] at h
  | fuel + 1, r, curKeyed, restBuckets, used, left, hm, hge, hk, hrest, htrue => by
    unfold kCheckFailsAux at htrue
    have hfn := findNextRank_sound' (fenceDescs_spec α) mode L hm restBuckets r curKeyed hge hk hrest
    cases hres : findNextRank (mode == .mode1) (orderOfLabel (fenceDescs_spec α) L) used r curKeyed restBuckets with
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
      have hext := extendRem_sound (fenceDescs_spec α) mode L (α.sum + 1 - start.rank) start
        (used + 2 ^ idealMask start) (left.erase start) hm_er (Finset.notMem_erase start left) le_rfl
      set res := extendChain mode (fencePoset α) L start (left.erase start)
      have hspec := extendChain_spec mode (fencePoset α) L start (left.erase start) (Finset.notMem_erase start left)
      let ch : SaturatedChain (fencePoset α) := ⟨res.1, hspec.1, hspec.2.2.1⟩
      have hbot : ch.botRank = r' := by
        unfold SaturatedChain.botRank SaturatedChain.bot ch
        have hhd : res.1.head hspec.1 = start := by
          have := hspec.2.1; rw [List.head?_eq_some_head hspec.1] at this; exact Option.some.inj this
        rw [hhd, hstart_rank]
      have hcons : lcdAux mode (fencePoset α) L left = ch :: lcdAux mode (fencePoset α) L res.2 := by
        simpa [cands, start, res, ch] using lcdAux_cons_of_nonempty mode (fencePoset α) L hne
      dsimp only at hext htrue
      rw [hstart_rank, ← hstartM_eq, show (2 : ℕ) ^ startM = Nat.pow 2 startM from rfl] at hext
      cases hok : goalOk (α.sum + 1) g r' (extendRem (α.sum + 1 - r') startM r' (used + Nat.pow 2 startM)
          (filterNotIn startM (scanOrderOfLabel (fenceDescs_spec α) mode L))).1
      · exact ⟨ch, by rw [hcons]; exact List.mem_cons_self .., by rw [hbot, ← hext.1]; exact hok⟩
      · rw [hok] at htrue
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htrue
        have hge_res2 : ∀ I ∈ res.2, r' ≤ I.rank := fun I hI =>
          hge' I (Finset.mem_of_mem_erase (hspec.2.2.2.1 hI))
        have hremK_res2 : KeyedBucketMatches L res.2 r' remKeyed := by
          have hremK' : KeyedBucketMatches L (left.erase start) r' remKeyed := by subst hr'; exact hremK
          exact ⟨hremK'.1, fun I hI hIr => hremK'.2 I (hspec.2.2.2.1 hI) hIr⟩
        obtain ⟨c, hc, hbad⟩ := kCheckFailsAux_sound α g mode L fuel r' remKeyed restBuckets'
          (extendRem (α.sum + 1 - r') startM r' (used + Nat.pow 2 startM)
            (filterNotIn startM (scanOrderOfLabel (fenceDescs_spec α) mode L))).2
          res.2 hext.2 hge_res2 hremK_res2 hrest' htrue
        exact ⟨c, by rw [hcons]; exact List.mem_cons_of_mem ch hc, hbad⟩

private theorem kCheckAllM1_sound_aux (α : List ℕ) (g : CDGoal) (byRank2 : List (List ℕ)) (fuel : ℕ)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) (hL : IsLinearExtension (fencePoset α) L) :
    ∀ (rem k : ℕ), k + rem = α.sum + 1 →
      kCheckAllM1 (α.sum + 1) g (kFenceDescs α) byRank2 fuel rem (prefMask L k) (prefUsed L k)
        (((List.finRange (α.sum + 1)).take k).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)) = true →
      kCheckFailsM1 (α.sum + 1) g byRank2 fuel (orderOfLabel (fenceDescs_spec α) L) (prefUsed L (α.sum + 1)) = true
  | 0, k, hkr, h => by
    have hk : k = α.sum + 1 := by omega
    subst hk
    simp only [kCheckAllM1, List.take_of_length_le (by simp : (List.finRange (α.sum + 1)).length ≤ α.sum + 1),
      ← List.map_reverse, List.reverse_reverse] at h
    exact h
  | rem + 1, k, hkr, h => by
    have hk : k < α.sum + 1 := by omega
    simp only [kCheckAllM1, List.all_eq_true] at h
    set e : Fin (α.sum + 1) := L.symm ⟨k, hk⟩
    set d := descAt (fenceDescs_spec α) e
    have hstep := h d (List.getElem_mem _)
    obtain ⟨Ik, hIk_car, hIk_mask, hIk_rank⟩ := prefIdeal L hL k
    obtain ⟨Ik1, hIk1_car, hIk1_mask, hIk1_rank⟩ := prefIdeal L hL (k + 1)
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
    have hcov : Covers (fencePoset α) Ik Ik1 :=
      ⟨by rw [hIk1_ins]; exact Finset.subset_insert _ _, by rw [hIk_rank, hIk1_rank]; omega⟩
    have hcan : canAddDesc (prefMask L k) d = true := by
      rw [← hIk_mask]; exact ((fenceDescs_spec α).canAdd_iff Ik e).mpr ⟨he_not, Ik1, hcov, hIk1_ins⟩
    simp only [hcan, ↓reduceIte] at hstep
    have hmask1 : prefMask L k + d.1 = prefMask L (k + 1) := by
      rw [prefMask_step L hk]; dsimp only [d, descAt]; rw [(fenceDescs_spec α).pow_eq e]
    have hused1 : prefUsed L k + Nat.pow 2 (prefMask L k + d.1) = prefUsed L (k + 1) := by
      rw [hmask1]; unfold prefUsed; rw [Finset.sum_range_succ (n := k + 1)]; rfl
    have hrev1 : d :: (((List.finRange (α.sum + 1)).take k).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)) =
        (((List.finRange (α.sum + 1)).take (k + 1)).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)) := by
      have htake : (List.finRange (α.sum + 1)).take (k + 1) = (List.finRange (α.sum + 1)).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    rw [hused1, hmask1, hrev1] at hstep
    exact kCheckAllM1_sound_aux α g byRank2 fuel L hL rem (k + 1) (by omega) hstep

private theorem kCheckAllM1Sym_sound_aux (α : List ℕ) (g : CDGoal) (byRank2 : List (List ℕ)) (fuel : ℕ)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) (hL : IsLinearExtension (fencePoset α) L)
    (h0lt : L ⟨0, by omega⟩ < L ⟨α.sum, by omega⟩) :
    ∀ (rem k : ℕ), k + rem = α.sum + 1 →
      kCheckAllM1Sym (α.sum + 1) g (kFenceDescs α) byRank2 fuel (2 ^ α.sum) rem (prefMask L k) (prefUsed L k)
        (((List.finRange (α.sum + 1)).take k).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)) = true →
      kCheckFailsM1 (α.sum + 1) g byRank2 fuel (orderOfLabel (fenceDescs_spec α) L) (prefUsed L (α.sum + 1)) = true
  | 0, k, hkr, h => by
    have hk : k = α.sum + 1 := by omega
    subst hk
    simp only [kCheckAllM1Sym, List.take_of_length_le (by simp : (List.finRange (α.sum + 1)).length ≤ α.sum + 1),
      ← List.map_reverse, List.reverse_reverse] at h
    exact h
  | rem + 1, k, hkr, h => by
    have hk : k < α.sum + 1 := by omega
    simp only [kCheckAllM1Sym, List.all_eq_true] at h
    set e : Fin (α.sum + 1) := L.symm ⟨k, hk⟩
    set d := descAt (fenceDescs_spec α) e
    have hstep := h d (List.getElem_mem _)
    obtain ⟨Ik, hIk_car, hIk_mask, hIk_rank⟩ := prefIdeal L hL k
    obtain ⟨Ik1, hIk1_car, hIk1_mask, hIk1_rank⟩ := prefIdeal L hL (k + 1)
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
    have hcov : Covers (fencePoset α) Ik Ik1 :=
      ⟨by rw [hIk1_ins]; exact Finset.subset_insert _ _, by rw [hIk_rank, hIk1_rank]; omega⟩
    have hcan : canAddDesc (prefMask L k) d = true := by
      rw [← hIk_mask]; exact ((fenceDescs_spec α).canAdd_iff Ik e).mpr ⟨he_not, Ik1, hcov, hIk1_ins⟩
    simp only [hcan, ↓reduceIte] at hstep
    have hnot_skip : (Nat.beq d.1 (2 ^ α.sum) && Nat.beq (prefMask L k % 2) 0) = false := by
      rw [Bool.and_eq_false_iff, nat_beq_eq_decide', nat_beq_eq_decide']
      by_cases hlast : e.val = α.sum
      · right
        have h0_lt_k : (L ⟨0, by omega⟩).val < k := by
          have heq : e = ⟨α.sum, by omega⟩ := Fin.ext hlast
          have hLk : (L ⟨α.sum, by omega⟩).val = k := by
            rw [← heq]; simp [e]
          have := Fin.lt_def.mp h0lt; omega
        have h0mem : (⟨0, by omega⟩ : Fin (α.sum + 1)) ∈ Ik := by
          change (⟨0, by omega⟩ : Fin (α.sum + 1)) ∈ Ik.carrier
          rw [hIk_car, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h0_lt_k⟩
        have hb := bit_idealMask Ik ⟨0, by omega⟩
        rw [hIk_mask, pow_zero, Nat.div_one] at hb
        simp only [h0mem, ↓reduceIte] at hb
        simp [hb]
      · left
        have hd1 : d.1 = 2 ^ e.val := (fenceDescs_spec α).pow_eq e
        rw [hd1]
        have hne : 2 ^ e.val ≠ 2 ^ α.sum := fun h => hlast ((Nat.pow_right_injective (by omega : 2 ≤ 2)) h)
        simp [hne]
    simp only [hnot_skip, Bool.false_eq_true, ↓reduceIte] at hstep
    have hmask1 : prefMask L k + d.1 = prefMask L (k + 1) := by
      rw [prefMask_step L hk]; dsimp only [d, descAt]; rw [(fenceDescs_spec α).pow_eq e]
    have hused1 : prefUsed L k + Nat.pow 2 (prefMask L k + d.1) = prefUsed L (k + 1) := by
      rw [hmask1]; unfold prefUsed; rw [Finset.sum_range_succ (n := k + 1)]; rfl
    have hrev1 : d :: (((List.finRange (α.sum + 1)).take k).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)) =
        (((List.finRange (α.sum + 1)).take (k + 1)).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)) := by
      have htake : (List.finRange (α.sum + 1)).take (k + 1) = (List.finRange (α.sum + 1)).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    rw [hused1, hmask1, hrev1] at hstep
    exact kCheckAllM1Sym_sound_aux α g byRank2 fuel L hL h0lt rem (k + 1) (by omega) hstep

private theorem kCheckAllM2_sound_aux (α : List ℕ) (g : CDGoal) (byRank2 : List (List ℕ)) (fuel : ℕ)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) (hL : IsLinearExtension (fencePoset α) L) :
    ∀ (rem k : ℕ), k + rem = α.sum + 1 →
      kCheckAllM2 (α.sum + 1) g (kFenceDescs α) byRank2 fuel rem (prefMask L k)
        (((List.finRange (α.sum + 1)).take k).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)) = true →
      kCheckFailsM2 (α.sum + 1) g byRank2 fuel (scanOrderOfLabel (fenceDescs_spec α) .mode2 L) = true
  | 0, k, hkr, h => by
    have hk : k = α.sum + 1 := by omega
    subst hk
    simp only [kCheckAllM2, List.take_of_length_le (by simp : (List.finRange (α.sum + 1)).length ≤ α.sum + 1)] at h
    simpa [scanOrderOfLabel, orderOfLabel, List.map_reverse] using h
  | rem + 1, k, hkr, h => by
    have hk : k < α.sum + 1 := by omega
    simp only [kCheckAllM2, List.all_eq_true] at h
    set e : Fin (α.sum + 1) := L.symm ⟨k, hk⟩
    set d := descAt (fenceDescs_spec α) e
    have hstep := h d (List.getElem_mem _)
    obtain ⟨Ik, hIk_car, hIk_mask, hIk_rank⟩ := prefIdeal L hL k
    obtain ⟨Ik1, hIk1_car, hIk1_mask, hIk1_rank⟩ := prefIdeal L hL (k + 1)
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
    have hcov : Covers (fencePoset α) Ik Ik1 :=
      ⟨by rw [hIk1_ins]; exact Finset.subset_insert _ _, by rw [hIk_rank, hIk1_rank]; omega⟩
    have hcan : canAddDesc (prefMask L k) d = true := by
      rw [← hIk_mask]; exact ((fenceDescs_spec α).canAdd_iff Ik e).mpr ⟨he_not, Ik1, hcov, hIk1_ins⟩
    simp only [hcan, ↓reduceIte] at hstep
    have hmask1 : prefMask L k + d.1 = prefMask L (k + 1) := by
      rw [prefMask_step L hk]; dsimp only [d, descAt]; rw [(fenceDescs_spec α).pow_eq e]
    have hrev1 : d :: (((List.finRange (α.sum + 1)).take k).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)) =
        (((List.finRange (α.sum + 1)).take (k + 1)).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)) := by
      have htake : (List.finRange (α.sum + 1)).take (k + 1) = (List.finRange (α.sum + 1)).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    rw [hmask1, hrev1] at hstep
    exact kCheckAllM2_sound_aux α g byRank2 fuel L hL rem (k + 1) (by omega) hstep

private theorem refutation_of_kCheckFailsM1 (α : List ℕ) (g : CDGoal) (byRank2 : List (List ℕ))
    (fuel : ℕ)
    (hby : ∀ k (hk : k < byRank2.length) (m : ℕ),
      m ∈ byRank2[k]'hk ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = 2 + k ∧ idealMask I = m)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) (hL : IsLinearExtension (fencePoset α) L)
    (hchk : kCheckFailsM1 (α.sum + 1) g byRank2 fuel (orderOfLabel (fenceDescs_spec α) L)
      (prefUsed L (α.sum + 1)) = true) :
    ¬ SatisfiesGoal g (lcd .mode1 (fencePoset α) L) := by
  intro hgood
  rw [satisfiesGoal_iff_all_goalOk] at hgood
  have hne : (Finset.univ : Finset (OrderIdeal (fencePoset α))).Nonempty :=
    ⟨OrderIdeal.bot _, Finset.mem_univ _⟩
  have hcons0 := lcdAux_cons_of_nonempty .mode1 (fencePoset α) L hne
  have hch0 := mode1_chain0_is_pref_gen L hL
  set start0 := pickLexMin .mode1 L (Finset.univ.filter (fun I : OrderIdeal (fencePoset α) =>
    I.rank = minRank Finset.univ hne)) (exists_mem_minRank Finset.univ hne)
  set res0 := extendChain .mode1 (fencePoset α) L start0 (Finset.univ.erase start0)
  have hspec0 := extendChain_spec .mode1 (fencePoset α) L start0 (Finset.univ.erase start0) (Finset.notMem_erase _ _)
  let ch0 : SaturatedChain (fencePoset α) := ⟨res0.1, hspec0.1, hspec0.2.2.1⟩
  have hcons0' : lcdAux .mode1 (fencePoset α) L Finset.univ = ch0 :: lcdAux .mode1 (fencePoset α) L res0.2 := by
    simpa [start0, res0, ch0] using hcons0
  have hall1 : ∀ I ∈ res0.2, I.rank = 1 → ∃ i ∈ List.finRange (α.sum + 1), I.carrier = {L.symm i} := by
    intro I _ hIr
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hIr
    exact ⟨L e, List.mem_finRange _, by simpa using he⟩
  have hr1 := kCheckRank1_sound α g .mode1 L (List.finRange (α.sum + 1)) (prefUsed L (α.sum + 1)) res0.2
    hch0.2.1 hch0.2.2 hall1 (List.pairwise_lt_finRange _)
  unfold kCheckFailsM1 at hchk
  change (match kCheckRank1 (α.sum + 1) g (scanOrderOfLabel (fenceDescs_spec α) .mode1 L)
      ((List.finRange (α.sum + 1)).map fun i => descAt (fenceDescs_spec α) (L.symm i))
      (prefUsed L (α.sum + 1)) with
    | none => true
    | some used1 => _) = true at hchk
  cases hcr1 : kCheckRank1 (α.sum + 1) g (scanOrderOfLabel (fenceDescs_spec α) .mode1 L)
      ((List.finRange (α.sum + 1)).map fun i => descAt (fenceDescs_spec α) (L.symm i))
      (prefUsed L (α.sum + 1)) with
  | none =>
    rw [hcr1] at hr1
    obtain ⟨c, hc, hbad⟩ := hr1
    have hok := hgood c (by change c ∈ lcdAux .mode1 (fencePoset α) L Finset.univ; rw [hcons0']; exact List.mem_cons_of_mem ch0 hc)
    rw [Fintype.card_fin] at hok; rw [hok] at hbad; exact Bool.noConfusion hbad
  | some used1 =>
    rw [hcr1] at hr1 hchk
    obtain ⟨left1, hm1, hge2, hsub1⟩ := hr1
    cases hbr : byRank2 with
    | nil => rw [hbr] at hchk; exact Bool.noConfusion hchk
    | cons b2 tail =>
      rw [hbr] at hchk
      have hraw2 : ∀ m : ℕ, m ∈ b2 ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = 2 ∧ idealMask I = m := by
        intro m; simpa [hbr] using hby 0 (by simp [hbr]) m
      have htail : ∀ k (hk : k < tail.length) (m : ℕ),
          m ∈ tail[k]'hk ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = 2 + 1 + k ∧ idealMask I = m := by
        intro k hk m
        have h := hby (k + 1) (by simp [hbr]; omega) m
        simp only [hbr, List.getElem_cons_succ] at h
        have heq : 2 + (k + 1) = 2 + 1 + k := by omega
        rwa [heq] at h
      have hk2 := keyBucket_matches (fenceDescs_spec α) L hm1 2 b2 hraw2
      obtain ⟨c, hc, hbad⟩ := kCheckFailsAux_sound α g .mode1 L fuel 2
        (keyBucket (orderOfLabel (fenceDescs_spec α) L) used1 b2) tail used1 left1 hm1 hge2 hk2 htail hchk
      have hok := hgood c (by
        change c ∈ lcdAux .mode1 (fencePoset α) L Finset.univ
        rw [hcons0']; exact List.mem_cons_of_mem ch0 (hsub1 c hc))
      rw [Fintype.card_fin] at hok; rw [hok] at hbad; exact Bool.noConfusion hbad

/-- **Universal Mode-1 Exhaustive Refutation Soundness** for any fence `α` and target `g`. -/
theorem refutation_mode1_of_kCheckAllM1 (α : List ℕ) (g : CDGoal) (byRank2 : List (List ℕ))
    (fuel : ℕ)
    (hby : ∀ k (hk : k < byRank2.length) (m : ℕ),
      m ∈ byRank2[k]'hk ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = 2 + k ∧ idealMask I = m)
    (hall : kCheckAllM1 (α.sum + 1) g (kFenceDescs α) byRank2 fuel (α.sum + 1) 0 1 [] = true)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) (hL : IsLinearExtension (fencePoset α) L) :
    ¬ SatisfiesGoal g (lcd .mode1 (fencePoset α) L) := by
  have h0 : prefMask L 0 = 0 := by simp [prefMask, finsetMask]
  have hu0 : prefUsed L 0 = 1 := by simp [prefUsed, h0]
  have hchk := kCheckAllM1_sound_aux α g byRank2 fuel L hL (α.sum + 1) 0 (Nat.zero_add _)
    (by simpa [h0, hu0] using hall)
  exact refutation_of_kCheckFailsM1 α g byRank2 fuel hby L hL hchk

/-- **Universal Palindromic Half-Symmetry Mode-1 Refutation Soundness:** for any even-length
palindromic fence `α` (`α.length % 2 = 0`, `α.reverse = α`, `α.sum ≥ 1`), checking ONLY the half
`L(0) < L(α.sum)` refutes `SatisfiesGoal g` across ALL linear extensions of `fencePoset α`. -/
theorem refutation_mode1_of_kCheckAllM1Sym (α : List ℕ) (heven : α.length % 2 = 0)
    (hpal : α.reverse = α) (hpos : 0 < α.sum)
    (g : CDGoal) (byRank2 : List (List ℕ)) (fuel : ℕ)
    (hby : ∀ k (hk : k < byRank2.length) (m : ℕ),
      m ∈ byRank2[k]'hk ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = 2 + k ∧ idealMask I = m)
    (hall : kCheckAllM1Sym (α.sum + 1) g (kFenceDescs α) byRank2 fuel (2 ^ α.sum) (α.sum + 1) 0 1 [] = true)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) (hL : IsLinearExtension (fencePoset α) L) :
    ¬ SatisfiesGoal g (lcd .mode1 (fencePoset α) L) := by
  have h0 : prefMask L 0 = 0 := by simp [prefMask, finsetMask]
  have hu0 : prefUsed L 0 = 1 := by simp [prefUsed, h0]
  have hne : (⟨0, by omega⟩ : Fin (α.sum + 1)) ≠ ⟨α.sum, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hLne : L ⟨0, by omega⟩ ≠ L ⟨α.sum, by omega⟩ := fun h => hne (L.injective h)
  rcases lt_or_gt_of_ne hLne with h0lt | hlastlt
  · have hchk := kCheckAllM1Sym_sound_aux α g byRank2 fuel L hL h0lt (α.sum + 1) 0 (Nat.zero_add _)
      (by simpa [h0, hu0] using hall)
    exact refutation_of_kCheckFailsM1 α g byRank2 fuel hby L hL hchk
  · -- Transport across the palindromic automorphism `fencePosetReverseIso α heven`
    let e0 : PosetIso (fencePoset α) (fencePoset α.reverse) := fencePosetReverseIso α heven
    let e : PosetIso (fencePoset α) (fencePoset α) :=
      { toEquiv :=
          { toFun := fun i => ⟨α.sum - i.val, by omega⟩
            invFun := fun i => ⟨α.sum - i.val, by omega⟩
            left_inv := fun i => Fin.ext (by dsimp; omega)
            right_inv := fun i => Fin.ext (by dsimp; omega) }
        map_rel_iff' := fun u v => by
          have h := e0.map_rel_iff u v
          simp only [e0, fencePosetReverseIso] at h
          have hcast : ∀ (x y : Fin (α.sum + 1)),
              (fencePoset α.reverse).le ⟨x.val, by rw [List.sum_reverse]; exact x.isLt⟩
                ⟨y.val, by rw [List.sum_reverse]; exact y.isLt⟩ ↔
              (fencePoset α).le x y := by
            intro x y
            change fenceLe α.reverse _ _ ↔ fenceLe α x y
            unfold fenceLe
            simp only [fenceEdgeUp, fenceEdgeDirs, hpal]
          exact (hcast ⟨α.sum - u.val, by omega⟩ ⟨α.sum - v.val, by omega⟩).symm.trans h }
    let L' : Fin (α.sum + 1) ≃ Fin (α.sum + 1) := e.toEquiv.symm.trans L
    have hL' : IsLinearExtension (fencePoset α) L' := by
      intro x y hxy
      exact hL _ _ ((e.symm.map_rel_iff x y).mpr hxy)
    have h0lt' : L' ⟨0, by omega⟩ < L' ⟨α.sum, by omega⟩ := by
      have h1 : e.toEquiv.symm ⟨0, by omega⟩ = ⟨α.sum, by omega⟩ := Fin.ext (by simp [e])
      have h2 : e.toEquiv.symm ⟨α.sum, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [e])
      simp only [L', Equiv.trans_apply, h1, h2]
      exact hlastlt
    have h0' : prefMask L' 0 = 0 := by simp [prefMask, finsetMask]
    have hu0' : prefUsed L' 0 = 1 := by simp [prefUsed, h0']
    have hchk' := kCheckAllM1Sym_sound_aux α g byRank2 fuel L' hL' h0lt' (α.sum + 1) 0 (Nat.zero_add _)
      (by simpa [h0', hu0'] using hall)
    have hnot' := refutation_of_kCheckFailsM1 α g byRank2 fuel hby L' hL' hchk'
    intro hgood
    have hgood' : SatisfiesGoal g (e.mapChainDecomp (lcd .mode1 (fencePoset α) L)) :=
      e.mapChainDecomp_satisfiesGoal hgood
    rw [← lcd_mapChainDecomp .mode1 e L] at hgood'
    exact hnot' hgood'

/-- **Universal Mode-2 Exhaustive Refutation Soundness** for any fence `α` and target `g`. -/
theorem refutation_mode2_of_kCheckAllM2 (α : List ℕ) (g : CDGoal) (byRank2 : List (List ℕ))
    (fuel : ℕ)
    (hby : ∀ k (hk : k < byRank2.length) (m : ℕ),
      m ∈ byRank2[k]'hk ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = 2 + k ∧ idealMask I = m)
    (hall : kCheckAllM2 (α.sum + 1) g (kFenceDescs α) byRank2 fuel (α.sum + 1) 0 [] = true)
    (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) (hL : IsLinearExtension (fencePoset α) L) :
    ¬ SatisfiesGoal g (lcd .mode2 (fencePoset α) L) := by
  have h0 : prefMask L 0 = 0 := by simp [prefMask, finsetMask]
  have hchk := kCheckAllM2_sound_aux α g byRank2 fuel L hL (α.sum + 1) 0 (Nat.zero_add _)
    (by simpa [h0] using hall)
  intro hgood
  rw [satisfiesGoal_iff_all_goalOk] at hgood
  have hne : (Finset.univ : Finset (OrderIdeal (fencePoset α))).Nonempty :=
    ⟨OrderIdeal.bot _, Finset.mem_univ _⟩
  have hcons0 := lcdAux_cons_of_nonempty .mode2 (fencePoset α) L hne
  have hmin0 : minRank (Finset.univ : Finset (OrderIdeal (fencePoset α))) hne = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa using minRank_le (P := fencePoset α) hne (Finset.mem_univ (OrderIdeal.bot _))
  set cands0 := (Finset.univ : Finset (OrderIdeal (fencePoset α))).filter (fun I =>
    I.rank = minRank Finset.univ hne)
  have hstart_bot : pickLexMin .mode2 L cands0 (exists_mem_minRank Finset.univ hne) = OrderIdeal.bot _ := by
    refine pickLexMin_eq_of_min .mode2 L _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hmin0]⟩) fun J hJ => ?_
    have hJr : J.rank = 0 := by rw [(Finset.mem_filter.mp hJ).2, hmin0]
    have hJbot : J = OrderIdeal.bot _ := by ext x; simp [Finset.card_eq_zero.mp hJr, OrderIdeal.bot]
    rw [hJbot]
  set res0 := extendChain .mode2 (fencePoset α) L (OrderIdeal.bot _) (Finset.univ.erase (OrderIdeal.bot _))
  have hspec0 := extendChain_spec .mode2 (fencePoset α) L (OrderIdeal.bot _)
    (Finset.univ.erase (OrderIdeal.bot _)) (Finset.notMem_erase _ _)
  let ch0 : SaturatedChain (fencePoset α) := ⟨res0.1, hspec0.1, hspec0.2.2.1⟩
  have hcons0' : lcdAux .mode2 (fencePoset α) L Finset.univ = ch0 :: lcdAux .mode2 (fencePoset α) L res0.2 := by
    simpa [cands0, hstart_bot, res0, ch0] using hcons0
  have hbot0 : ch0.botRank = 0 := by
    unfold SaturatedChain.botRank SaturatedChain.bot ch0
    have hhd : res0.1.head hspec0.1 = OrderIdeal.bot _ := by
      have := hspec0.2.1; rw [List.head?_eq_some_head hspec0.1] at this; exact Option.some.inj this
    rw [hhd, OrderIdeal.rank_bot]
  have hm0 : UsedMatches 1 (Finset.univ.erase (OrderIdeal.bot (fencePoset α))) := by
    have h1 : (0 : ℕ) + 2 ^ idealMask (OrderIdeal.bot (fencePoset α)) = 1 := by simp [idealMask_bot]
    have hraw := usedMatches_erase (usedMatches_univ (P := fencePoset α))
      (Finset.mem_univ (OrderIdeal.bot (fencePoset α)))
    rwa [h1] at hraw
  have hfilt0 : filterNotIn (idealMask (OrderIdeal.bot (fencePoset α)))
      (scanOrderOfLabel (fenceDescs_spec α) .mode2 L) = scanOrderOfLabel (fenceDescs_spec α) .mode2 L := by
    simp only [scanOrderOfLabel, orderOfLabel, ← List.map_reverse]
    rw [filterNotIn_map' (fenceDescs_spec α) L (OrderIdeal.bot _)]
    have hf : (List.finRange (α.sum + 1)).reverse.filter (fun i => decide (L.symm i ∉ OrderIdeal.bot (fencePoset α))) =
        (List.finRange (α.sum + 1)).reverse :=
      List.filter_eq_self.mpr fun _ _ => by
        simp only [← OrderIdeal.mem_carrier, OrderIdeal.bot, Finset.notMem_empty, not_false_eq_true, decide_true]
    rw [hf]
  have hext0 := extendRem_sound (fenceDescs_spec α) .mode2 L (α.sum + 1) (OrderIdeal.bot _) 1
    (Finset.univ.erase (OrderIdeal.bot _)) hm0 (Finset.notMem_erase _ _) (by simp)
  dsimp only at hext0
  rw [hfilt0, idealMask_bot, OrderIdeal.rank_bot] at hext0
  unfold kCheckFailsM2 at hchk
  dsimp only at hchk
  cases hok0 : goalOk (α.sum + 1) g 0 (extendRem (α.sum + 1) 0 0 1 (scanOrderOfLabel (fenceDescs_spec α) .mode2 L)).1
  · have hgood0 := hgood ch0 (by change ch0 ∈ lcdAux .mode2 (fencePoset α) L Finset.univ; rw [hcons0']; exact List.mem_cons_self ..)
    rw [Fintype.card_fin, hbot0, ← hext0.1] at hgood0
    rw [hgood0] at hok0; exact Bool.noConfusion hok0
  · rw [hok0] at hchk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hge1 : ∀ I ∈ res0.2, 1 ≤ I.rank := by
      intro I hI
      have hne0 : I ≠ OrderIdeal.bot _ := (Finset.mem_erase.mp (hspec0.2.2.2.1 hI)).1
      by_contra hlt
      have hr0 : I.rank = 0 := by omega
      exact hne0 (by ext x; simp [Finset.card_eq_zero.mp hr0, OrderIdeal.bot])
    have hall1 : ∀ I ∈ res0.2, I.rank = 1 → ∃ i ∈ (List.finRange (α.sum + 1)).reverse, I.carrier = {L.symm i} := by
      intro I _ hIr
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hIr
      exact ⟨L e, List.mem_reverse.mpr (List.mem_finRange _), by simpa using he⟩
    have hmap_rev : scanOrderOfLabel (fenceDescs_spec α) .mode2 L =
        (List.finRange (α.sum + 1)).reverse.map (fun i => descAt (fenceDescs_spec α) (L.symm i)) := by
      simp [scanOrderOfLabel, orderOfLabel, List.map_reverse]
    have hrev_rev : (scanOrderOfLabel (fenceDescs_spec α) .mode2 L).reverse = orderOfLabel (fenceDescs_spec α) L := by
      simp [scanOrderOfLabel]
    have hr1 := kCheckRank1_sound α g .mode2 L (List.finRange (α.sum + 1)).reverse
      (extendRem (α.sum + 1) 0 0 1 (scanOrderOfLabel (fenceDescs_spec α) .mode2 L)).2 res0.2
      hext0.2 hge1 hall1 (List.pairwise_reverse.mpr (List.pairwise_lt_finRange _))
    rw [← hmap_rev] at hr1
    cases hcr1 : kCheckRank1 (α.sum + 1) g (scanOrderOfLabel (fenceDescs_spec α) .mode2 L)
        (scanOrderOfLabel (fenceDescs_spec α) .mode2 L)
        (extendRem (α.sum + 1) 0 0 1 (scanOrderOfLabel (fenceDescs_spec α) .mode2 L)).2 with
    | none =>
      rw [hcr1] at hr1
      obtain ⟨c, hc, hbad⟩ := hr1
      have hok := hgood c (by change c ∈ lcdAux .mode2 (fencePoset α) L Finset.univ; rw [hcons0']; exact List.mem_cons_of_mem ch0 hc)
      rw [Fintype.card_fin] at hok; rw [hok] at hbad; exact Bool.noConfusion hbad
    | some used1 =>
      rw [hcr1] at hr1 hchk
      dsimp only at hchk
      rw [hrev_rev] at hchk
      obtain ⟨left1, hm1, hge2, hsub1⟩ := hr1
      cases hbr : byRank2 with
      | nil => rw [hbr] at hchk; exact Bool.noConfusion hchk
      | cons b2 tail =>
        rw [hbr] at hchk
        have hraw2 : ∀ m : ℕ, m ∈ b2 ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = 2 ∧ idealMask I = m := by
          intro m; simpa [hbr] using hby 0 (by simp [hbr]) m
        have htail : ∀ k (hk : k < tail.length) (m : ℕ),
            m ∈ tail[k]'hk ↔ ∃ I : OrderIdeal (fencePoset α), I.rank = 2 + 1 + k ∧ idealMask I = m := by
          intro k hk m
          have h := hby (k + 1) (by simp [hbr]; omega) m
          simp only [hbr, List.getElem_cons_succ] at h
          have heq : 2 + (k + 1) = 2 + 1 + k := by omega
          rwa [heq] at h
        have hk2 := keyBucket_matches (fenceDescs_spec α) L hm1 2 b2 hraw2
        obtain ⟨c, hc, hbad⟩ := kCheckFailsAux_sound α g .mode2 L fuel 2
          (keyBucket (orderOfLabel (fenceDescs_spec α) L) used1 b2) tail used1 left1 hm1 hge2 hk2 htail hchk
        have hok := hgood c (by
          change c ∈ lcdAux .mode2 (fencePoset α) L Finset.univ
          rw [hcons0']; exact List.mem_cons_of_mem ch0 (hsub1 c hc))
        rw [Fintype.card_fin] at hok; rw [hok] at hbad; exact Bool.noConfusion hbad

/-- Helper: `((kByRank α).drop 2)` satisfies the exact rank-bucket specification from rank `2`. -/
theorem kByRank_drop2_exact (α : List ℕ) :
    ∀ k (hk : k < ((kByRank α).drop 2).length) (m : ℕ),
      m ∈ ((kByRank α).drop 2)[k]'hk ↔
        ∃ I : OrderIdeal (fencePoset α), I.rank = 2 + k ∧ idealMask I = m := by
  intro k hk m
  rw [List.getElem_drop]
  exact kByRank_exact α (2 + k) (by simp [List.length_drop] at hk; omega) m

/-- Helper: any prefix `((kByRank α).drop 2).take t` also satisfies the rank-bucket specification. -/
theorem kByRank_drop2_take_exact (α : List ℕ) (t : ℕ) :
    ∀ k (hk : k < (((kByRank α).drop 2).take t).length) (m : ℕ),
      m ∈ (((kByRank α).drop 2).take t)[k]'hk ↔
        ∃ I : OrderIdeal (fencePoset α), I.rank = 2 + k ∧ idealMask I = m := by
  intro k hk m
  rw [List.getElem_take]
  have hk' : k < ((kByRank α).drop 2).length := by
    rw [List.length_take] at hk; exact lt_of_lt_of_le hk (Nat.min_le_right _ _)
  exact kByRank_drop2_exact α k hk' m

/-! ## Section 7: Exact DFS Counting & `headFence` Diagnostics Soundness -/

/-- Exact DFS enumeration of all linear extensions of `fencePoset α` extending a prefix,
matching `kCountGoodAux` and `kDiagHeadM1Aux`. -/
private def PrefixMatches {α : List ℕ} (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)) (k : ℕ)
    (revPref : List ElemDesc) : Prop :=
  revPref = ((List.finRange (α.sum + 1)).take k).reverse.map fun i => descAt (fenceDescs_spec α) (L.symm i)

private theorem descAt_injective (α : List ℕ) :
    Function.Injective (descAt (fenceDescs_spec α)) := by
  intro x y hxy
  have h1 := congrArg Prod.fst hxy
  dsimp only [descAt] at h1
  rw [(fenceDescs_spec α).pow_eq x, (fenceDescs_spec α).pow_eq y] at h1
  exact Fin.ext ((Nat.pow_right_injective (by omega : 2 ≤ 2)) h1)

private theorem prefixMatches_cons_iff {α : List ℕ} (L : Fin (α.sum + 1) ≃ Fin (α.sum + 1))
    {k : ℕ} (hk : k < α.sum + 1) (revPref : List ElemDesc) (e : Fin (α.sum + 1)) :
    PrefixMatches L (k + 1) (descAt (fenceDescs_spec α) e :: revPref) ↔
      PrefixMatches L k revPref ∧ L.symm ⟨k, hk⟩ = e := by
  unfold PrefixMatches
  have htake : (List.finRange (α.sum + 1)).take (k + 1) = (List.finRange (α.sum + 1)).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
  rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
    List.cons.injEq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, (descAt_injective α h1).symm⟩
  · rintro ⟨h2, h1⟩; exact ⟨by rw [h1], h2⟩

private theorem foldl_add_eq_sum {β : Type*} (f : β → ℕ) :
    ∀ (l : List β) (init : ℕ), l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum
  | [], init => by simp
  | x :: rest, init => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_eq_sum f rest]
    omega

private theorem list_sum_map_eq_finset_sum_fin {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ e : Fin n, f e := by
  rw [← List.sum_toFinset f (List.nodup_finRange n)]
  congr 1; ext e; simp

private theorem kFenceDescs_eq_map_finRange (α : List ℕ) :
    kFenceDescs α = (List.finRange (α.sum + 1)).map (descAt (fenceDescs_spec α)) := by
  refine List.ext_getElem (by simp [(fenceDescs_spec α).len_eq]) fun i hi1 hi2 => ?_
  simp [descAt]

/-- Valid prefix invariant for DFS linear-extension enumeration on `fencePoset α`. -/
private def ValidPrefix (α : List ℕ) (symHalf : Bool) (k : ℕ) (I : OrderIdeal (fencePoset α))
    (revPref : List ElemDesc) : Prop :=
  ∃ eList : List (Fin (α.sum + 1)),
    eList.length = k ∧
    eList.Nodup ∧
    eList.toFinset = I.carrier ∧
    revPref = eList.reverse.map (descAt (fenceDescs_spec α)) ∧
    (∀ i j (hi : i < eList.length) (hj : j < eList.length),
      (fencePoset α).le (eList[i]'hi) (eList[j]'hj) → i ≤ j) ∧
    (symHalf = true → (⟨α.sum, Nat.lt_succ_self _⟩ : Fin (α.sum + 1)) ∈ I →
      (⟨0, Nat.zero_lt_succ _⟩ : Fin (α.sum + 1)) ∈ I) ∧
    (symHalf = true → ∀ i j (hi : i < eList.length) (hj : j < eList.length),
      (eList[i]'hi).val = 0 → (eList[j]'hj).val = α.sum → i < j)

private theorem validPrefix_nil (α : List ℕ) (symHalf : Bool) :
    ValidPrefix α symHalf 0 (OrderIdeal.bot (fencePoset α)) [] :=
  ⟨[], rfl, List.nodup_nil, by simp [OrderIdeal.bot], rfl,
    fun _ _ hi => by simp at hi,
    fun _ h => absurd h (Finset.notMem_empty _),
    fun _ _ _ hi => by simp at hi⟩

private theorem validPrefix_step {α : List ℕ} {symHalf : Bool} {k : ℕ}
    {I J : OrderIdeal (fencePoset α)} {revPref : List ElemDesc} {e : Fin (α.sum + 1)}
    (hvp : ValidPrefix α symHalf k I revPref)
    (he : e ∉ I) (hJ : J.carrier = insert e I.carrier)
    (hsym : symHalf = true → e.val = α.sum → (⟨0, Nat.zero_lt_succ _⟩ : Fin (α.sum + 1)) ∈ I) :
    ValidPrefix α symHalf (k + 1) J (descAt (fenceDescs_spec α) e :: revPref) := by
  rcases hvp with ⟨eList, hlen, hnd, hfin, hrev, hord, hsym_mem, hsym_ord⟩
  have he_not_list : e ∉ eList := fun hm => he (by change e ∈ I.carrier; rw [← hfin]; exact List.mem_toFinset.mpr hm)
  refine ⟨eList ++ [e], by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton e, fun x hx y hy hxy => by
      simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact he_not_list hx⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, hJ, Finset.mem_insert, ← hfin]
    tauto
  · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, ← hrev]
  · intro i j hi hj hle
    simp only [List.length_append, List.length_singleton] at hi hj
    by_cases hi_lt : i < eList.length <;> by_cases hj_lt : j < eList.length
    · rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt] at hle
      exact hord i j hi_lt hj_lt hle
    · omega
    · exfalso
      have hi_eq : i = eList.length := by omega
      subst hi_eq
      rw [List.getElem_append_right le_rfl, List.getElem_append_left hj_lt] at hle
      simp only [Nat.sub_self, List.getElem_singleton] at hle
      have hj_in_I : eList[j]'hj_lt ∈ I := by
        change eList[j]'hj_lt ∈ I.carrier; rw [← hfin]; exact List.mem_toFinset.mpr (List.getElem_mem hj_lt)
      exact he (I.isLower hj_in_I hle)
    · omega
  · intro hs hlast
    change (⟨α.sum, Nat.lt_succ_self _⟩ : Fin (α.sum + 1)) ∈ J.carrier at hlast
    rw [hJ, Finset.mem_insert] at hlast
    change (⟨0, Nat.zero_lt_succ _⟩ : Fin (α.sum + 1)) ∈ J.carrier
    rw [hJ]
    rcases hlast with hlast_eq | hlast_I
    · exact Finset.mem_insert_of_mem (hsym hs (congrArg Fin.val hlast_eq).symm)
    · exact Finset.mem_insert_of_mem (hsym_mem hs hlast_I)
  · intro hs i j hi hj h0 hlast
    simp only [List.length_append, List.length_singleton] at hi hj
    by_cases hi_lt : i < eList.length <;> by_cases hj_lt : j < eList.length
    · rw [List.getElem_append_left hi_lt] at h0
      rw [List.getElem_append_left hj_lt] at hlast
      exact hsym_ord hs i j hi_lt hj_lt h0 hlast
    · omega
    · exfalso
      have hi_eq : i = eList.length := by omega
      subst hi_eq
      rw [List.getElem_append_right le_rfl] at h0
      simp only [Nat.sub_self, List.getElem_singleton] at h0
      rw [List.getElem_append_left hj_lt] at hlast
      have hlast_in : (⟨α.sum, Nat.lt_succ_self _⟩ : Fin (α.sum + 1)) ∈ I := by
        have hfin_eq : (⟨α.sum, Nat.lt_succ_self _⟩ : Fin (α.sum + 1)) = eList[j]'hj_lt := Fin.ext hlast.symm
        rw [hfin_eq]; change _ ∈ I.carrier; rw [← hfin]; exact List.mem_toFinset.mpr (List.getElem_mem hj_lt)
      have h0_in : (⟨0, Nat.zero_lt_succ _⟩ : Fin (α.sum + 1)) ∈ I := hsym_mem hs hlast_in
      have he0 : e = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
      exact he (he0 ▸ h0_in)
    · exfalso
      have hi_eq : i = eList.length := by omega
      have hj_eq : j = eList.length := by omega
      subst hi_eq; subst hj_eq
      rw [List.getElem_append_right le_rfl] at h0 hlast
      simp only [Nat.sub_self, List.getElem_singleton] at h0 hlast
      -- e.val = 0 and e.val = α.sum -> only possible if α.sum = 0, handled by hpos or symHalf = false
      -- Wait: if α.sum = 0, then L 0 < L 0 is impossible! So we require 0 < α.sum when symHalf = true!
      have h0_in : (⟨0, Nat.zero_lt_succ _⟩ : Fin (α.sum + 1)) ∈ I := hsym hs hlast
      have he0 : e = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
      exact he (he0 ▸ h0_in)

private theorem validPrefix_full_exists {α : List ℕ} {symHalf : Bool}
    {I : OrderIdeal (fencePoset α)} {revPref : List ElemDesc}
    (hvp : ValidPrefix α symHalf (α.sum + 1) I revPref) :
    ∃ L : { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) // IsLinearExtension (fencePoset α) L },
      PrefixMatches L.1 (α.sum + 1) revPref ∧
      (symHalf = true → L.1 ⟨0, Nat.zero_lt_succ _⟩ < L.1 ⟨α.sum, Nat.lt_succ_self _⟩) := by
  rcases hvp with ⟨eList, hlen, hnd, hfin, hrev, hord, _, hsym_ord⟩
  have hmem_all : ∀ x : Fin (α.sum + 1), x ∈ eList := by
    have hcard : eList.toFinset.card = Fintype.card (Fin (α.sum + 1)) := by
      rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
    have huniv : eList.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    intro x; exact List.mem_toFinset.mp (by rw [huniv]; exact Finset.mem_univ x)
  let L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) :=
    { toFun := fun x => ⟨eList.idxOf x, by have h := List.idxOf_lt_length_iff.mpr (hmem_all x); omega⟩
      invFun := fun i => eList[i.val]'(by omega)
      left_inv := fun x => by dsimp only; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_all x))
      right_inv := fun i => Fin.ext (by dsimp only; exact List.Nodup.idxOf_getElem hnd i.val (by omega)) }
  have hL : IsLinearExtension (fencePoset α) L := by
    intro x y hxy
    have hx : eList.idxOf x < eList.length := List.idxOf_lt_length_iff.mpr (hmem_all x)
    have hy : eList.idxOf y < eList.length := List.idxOf_lt_length_iff.mpr (hmem_all y)
    have hle' : (fencePoset α).le (eList[eList.idxOf x]'hx) (eList[eList.idxOf y]'hy) := by
      rwa [List.getElem_idxOf hx, List.getElem_idxOf hy]
    exact Fin.le_def.mpr (hord _ _ hx hy hle')
  have hpm : PrefixMatches L (α.sum + 1) revPref := by
    unfold PrefixMatches
    rw [hrev, List.take_of_length_le (by simp)]
    have hlist_eq : eList.reverse = (List.finRange (α.sum + 1)).reverse.map L.symm := by
      rw [List.map_reverse]
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp [L]
    rw [hlist_eq, List.map_map]; rfl
  refine ⟨⟨L, hL⟩, hpm, fun hs => ?_⟩
  have h0 : eList.idxOf ⟨0, Nat.zero_lt_succ _⟩ < eList.length := List.idxOf_lt_length_iff.mpr (hmem_all _)
  have hlast : eList.idxOf ⟨α.sum, Nat.lt_succ_self _⟩ < eList.length := List.idxOf_lt_length_iff.mpr (hmem_all _)
  exact Fin.lt_def.mpr (hsym_ord hs _ _ h0 hlast
    (congrArg Fin.val (List.getElem_idxOf h0)) (congrArg Fin.val (List.getElem_idxOf hlast)))

private theorem validPrefix_prefMask {α : List ℕ} {symHalf : Bool} {k : ℕ}
    {I : OrderIdeal (fencePoset α)} {revPref : List ElemDesc}
    (hvp : ValidPrefix α symHalf k I revPref)
    {L : Fin (α.sum + 1) ≃ Fin (α.sum + 1)} (hpm : PrefixMatches L k revPref) :
    prefMask L k = idealMask I ∧ I.rank = k := by
  rcases hvp with ⟨eList, hlen, hnd, hfin, hrev, _, _, _⟩
  unfold PrefixMatches at hpm
  rw [hrev] at hpm
  have hmap_eq : eList.reverse.map (descAt (fenceDescs_spec α)) =
      (((List.finRange (α.sum + 1)).take k).reverse.map L.symm).map (descAt (fenceDescs_spec α)) := by
    simpa [List.map_map, Function.comp_def] using hpm
  have hrev_eq : eList.reverse = ((List.finRange (α.sum + 1)).take k).reverse.map L.symm :=
    List.map_injective_iff.mpr (descAt_injective α) hmap_eq
  have heList_eq : eList = ((List.finRange (α.sum + 1)).take k).map L.symm := by
    have := congrArg List.reverse hrev_eq
    simpa [List.map_reverse] using this
  have hcar : Finset.univ.filter (fun x : Fin (α.sum + 1) => (L x).val < k) = I.carrier := by
    rw [← hfin, heList_eq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
    constructor
    · intro hlt
      refine ⟨L x, ?_, L.symm_apply_apply x⟩
      have hlt_take : (L x).val < ((List.finRange (α.sum + 1)).take k).length := by
        rw [List.length_take, List.length_finRange]; exact lt_min hlt (L x).isLt
      have hget : ((List.finRange (α.sum + 1)).take k)[(L x).val]'hlt_take = L x := by
        rw [List.getElem_take]; simp
      rw [← hget]; exact List.getElem_mem hlt_take
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi
      simp only [List.length_take, List.length_finRange, lt_min_iff] at hidx
      have hi_eq : i = ⟨idx, hidx.2⟩ := by
        rw [← hget, List.getElem_take]; simp
      rw [Equiv.apply_symm_apply, hi_eq]; exact hidx.1
  refine ⟨by unfold prefMask idealMask; rw [hcar], ?_⟩
  unfold OrderIdeal.rank; rw [← hfin, List.toFinset_card_of_nodup hnd, hlen]

/-- Exact soundness of `kCountGoodAux`: counts the exact `Finset.card` of linear extensions
satisfying `SatisfiesGoal g (lcd mode (fencePoset α) L)` (and `L 0 < L (last)` when `symHalf = true`). -/
private theorem kCountGoodAux_eq_card (α : List ℕ) (mode : LexMode) (symHalf : Bool) (g : CDGoal) :
    ∀ (rem k : ℕ), k + rem = α.sum + 1 → ∀ (I : OrderIdeal (fencePoset α))
      (revPref : List ElemDesc),
      ValidPrefix α symHalf k I revPref →
      kCountGoodAux (mode == .mode1) symHalf (α.sum + 1) g (kFenceDescs α) (kByRank α)
          (kGenIdeals α).length (2 ^ α.sum) rem (idealMask I) revPref =
        (by
          classical
          exact (Finset.univ.filter fun L : { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) //
              IsLinearExtension (fencePoset α) L } =>
            PrefixMatches L.1 k revPref ∧
            (symHalf = true → L.1 ⟨0, Nat.zero_lt_succ _⟩ < L.1 ⟨α.sum, Nat.lt_succ_self _⟩) ∧
            SatisfiesGoal g (lcd mode (fencePoset α) L.1)).card)
  | 0, k, hkr, I, revPref, hvp => by
    classical
    have hk : k = α.sum + 1 := by omega
    subst hk
    unfold kCountGoodAux
    obtain ⟨L₀, hpm₀, hsym₀⟩ := validPrefix_full_exists hvp
    set S := Finset.univ.filter fun L : { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) //
        IsLinearExtension (fencePoset α) L } =>
      PrefixMatches L.1 (α.sum + 1) revPref ∧
      (symHalf = true → L.1 ⟨0, Nat.zero_lt_succ _⟩ < L.1 ⟨α.sum, Nat.lt_succ_self _⟩) ∧
      SatisfiesGoal g (lcd mode (fencePoset α) L.1)
    have hord₀ : revPref.reverse = orderOfLabel (fenceDescs_spec α) L₀.1 := by
      unfold PrefixMatches at hpm₀
      rw [hpm₀, List.take_of_length_le (by simp), ← List.map_reverse, List.reverse_reverse]; rfl
    have huniq : ∀ L : { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) // IsLinearExtension (fencePoset α) L },
        PrefixMatches L.1 (α.sum + 1) revPref → L = L₀ := by
      intro L hpm
      apply Subtype.ext
      have hord : orderOfLabel (fenceDescs_spec α) L.1 = orderOfLabel (fenceDescs_spec α) L₀.1 := by
        rw [← hord₀]; unfold PrefixMatches at hpm
        rw [hpm, List.take_of_length_le (by simp), ← List.map_reverse, List.reverse_reverse]; rfl
      have hsymm : ∀ i : Fin (α.sum + 1), L.1.symm i = L₀.1.symm i := fun i => by
        have hlen1 : i.val < (orderOfLabel (fenceDescs_spec α) L.1).length := by
          rw [orderOfLabel, List.length_map, List.length_finRange]; exact i.isLt
        have hlen2 : i.val < (orderOfLabel (fenceDescs_spec α) L₀.1).length := by
          rw [orderOfLabel, List.length_map, List.length_finRange]; exact i.isLt
        have hget : (orderOfLabel (fenceDescs_spec α) L.1)[i.val]'hlen1 =
            (orderOfLabel (fenceDescs_spec α) L₀.1)[i.val]'hlen2 := by
          congr 1
        simp only [orderOfLabel, List.getElem_map, List.getElem_finRange] at hget
        exact descAt_injective α hget
      exact Equiv.symm_bijective.injective (Equiv.ext hsymm)
    have hrun := runFullLCD_sound (fenceDescs_spec α) mode L₀.1 (kByRank α) (kGenIdeals α).length
      (by simp [kByRank]) (by rw [card_orderIdeal_eq_kGenIdeals α]) (kByRank_exact α)
    rw [← kFullLCD_eq_runFullLCD, ← hord₀] at hrun
    have hiff : (kFullLCD (mode == .mode1) (α.sum + 1) (kByRank α) revPref.reverse (kGenIdeals α).length).all
        (fun p => goalOk (α.sum + 1) g p.1 p.2) = true ↔ SatisfiesGoal g (lcd mode (fencePoset α) L₀.1) := by
      rw [hrun, satisfiesGoal_iff_all_goalOk, List.all_eq_true]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Fintype.card_fin]
    by_cases hg₀ : SatisfiesGoal g (lcd mode (fencePoset α) L₀.1)
    · simp only [hiff.mpr hg₀, ↓reduceIte]
      have hS : S = {L₀} := by
        ext L; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => huniq L h.1, fun h => h ▸ ⟨hpm₀, hsym₀, hg₀⟩⟩
      change 1 = S.card
      rw [hS, Finset.card_singleton]
    · have hall_f : (kFullLCD (mode == .mode1) (α.sum + 1) (kByRank α) revPref.reverse (kGenIdeals α).length).all
          (fun p => goalOk (α.sum + 1) g p.1 p.2) = false := by
        cases hb : (kFullLCD (mode == .mode1) (α.sum + 1) (kByRank α) revPref.reverse (kGenIdeals α).length).all
            (fun p => goalOk (α.sum + 1) g p.1 p.2)
        · rfl
        · exact absurd (hiff.mp hb) hg₀
      simp only [hall_f, Bool.false_eq_true, ↓reduceIte]
      have hS : S = ∅ := by
        ext L; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; have := huniq L h.1; subst this; exact hg₀ h.2.2
      change 0 = S.card
      rw [hS, Finset.card_empty]
  | rem + 1, k, hkr, I, revPref, hvp => by
    classical
    have hk : k < α.sum + 1 := by omega
    unfold kCountGoodAux
    let stepFn : Fin (α.sum + 1) → ℕ := fun e =>
      let d := descAt (fenceDescs_spec α) e
      if canAddDesc (idealMask I) d then
        if symHalf && Nat.beq d.1 (2 ^ α.sum) && Nat.beq (idealMask I % 2) 0 then 0
        else kCountGoodAux (mode == .mode1) symHalf (α.sum + 1) g (kFenceDescs α) (kByRank α)
          (kGenIdeals α).length (2 ^ α.sum) rem (idealMask I + d.1) (d :: revPref)
      else 0
    have hfold0 : (kFenceDescs α).foldl (fun acc d =>
        if canAddDesc (idealMask I) d then
          if symHalf && Nat.beq d.1 (2 ^ α.sum) && Nat.beq (idealMask I % 2) 0 then acc
          else acc + kCountGoodAux (mode == .mode1) symHalf (α.sum + 1) g (kFenceDescs α) (kByRank α)
            (kGenIdeals α).length (2 ^ α.sum) rem (idealMask I + d.1) (d :: revPref)
        else acc) 0 =
        (List.finRange (α.sum + 1)).foldl (fun acc e => acc + stepFn e) 0 := by
      have hmap := congrArg (fun l : List ElemDesc => l.foldl (fun acc d =>
          if canAddDesc (idealMask I) d then
            if symHalf && Nat.beq d.1 (2 ^ α.sum) && Nat.beq (idealMask I % 2) 0 then acc
            else acc + kCountGoodAux (mode == .mode1) symHalf (α.sum + 1) g (kFenceDescs α) (kByRank α)
              (kGenIdeals α).length (2 ^ α.sum) rem (idealMask I + d.1) (d :: revPref)
          else acc) 0) (kFenceDescs_eq_map_finRange α)
      rw [hmap, List.foldl_map]
      congr 1; funext acc e; dsimp only [stepFn]
      split_ifs <;> omega
    rw [hfold0, foldl_add_eq_sum stepFn, zero_add, list_sum_map_eq_finset_sum_fin]
    set S := Finset.univ.filter fun L : { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) //
        IsLinearExtension (fencePoset α) L } =>
      PrefixMatches L.1 k revPref ∧
      (symHalf = true → L.1 ⟨0, Nat.zero_lt_succ _⟩ < L.1 ⟨α.sum, Nat.lt_succ_self _⟩) ∧
      SatisfiesGoal g (lcd mode (fencePoset α) L.1)
    have hpart : S.card = ∑ e : Fin (α.sum + 1),
        (Finset.univ.filter fun L : { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) //
            IsLinearExtension (fencePoset α) L } =>
          PrefixMatches L.1 (k + 1) (descAt (fenceDescs_spec α) e :: revPref) ∧
          (symHalf = true → L.1 ⟨0, Nat.zero_lt_succ _⟩ < L.1 ⟨α.sum, Nat.lt_succ_self _⟩) ∧
          SatisfiesGoal g (lcd mode (fencePoset α) L.1)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (Fin (α.sum + 1))))
        (f := fun L => L.1.symm ⟨k, hk⟩) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1; ext L
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, prefixMatches_cons_iff L.1 hk revPref e]
      tauto
    rw [hpart]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [stepFn]
    set d := descAt (fenceDescs_spec α) e
    have hd1 : d.1 = 2 ^ e.val := (fenceDescs_spec α).pow_eq e
    cases hcan : canAddDesc (idealMask I) d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro L _ hmem
      rcases (prefixMatches_cons_iff L.1 hk revPref e).mp hmem.1 with ⟨hpm, hsymm_eq⟩
      obtain ⟨hpm_mask, _⟩ := validPrefix_prefMask hvp hpm
      obtain ⟨Ik, hIk_car, hIk_mask, hIk_rank⟩ := prefIdeal L.1 L.2 k
      obtain ⟨Ik1, hIk1_car, _, hIk1_rank⟩ := prefIdeal L.1 L.2 (k + 1)
      have hI_eq : I = Ik := idealMask_injective (hpm_mask.symm.trans hIk_mask.symm)
      rw [hI_eq] at hcan
      have he_not : e ∉ Ik := by change e ∉ Ik.carrier; rw [hIk_car, ← hsymm_eq]; simp
      have hIk1_ins : Ik1.carrier = insert e Ik.carrier := by
        rw [hIk1_car, hIk_car, ← hsymm_eq]; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt; by_cases heq : (L.1 x).val = k
          · left; exact L.1.eq_symm_apply.mpr (Fin.ext heq)
          · right; omega
        · rintro (rfl | hlt)
          · simp
          · omega
      have hcov : Covers (fencePoset α) Ik Ik1 :=
        ⟨by rw [hIk1_ins]; exact Finset.subset_insert _ _, by rw [hIk_rank, hIk1_rank]; omega⟩
      have htrue := ((fenceDescs_spec α).canAdd_iff Ik e).mpr ⟨he_not, Ik1, hcov, hIk1_ins⟩
      exact Bool.noConfusion (htrue.symm.trans hcan)
    · simp only [↓reduceIte]
      obtain ⟨he_not, J, _, hJcar⟩ := ((fenceDescs_spec α).canAdd_iff I e).mp hcan
      have hmaskJ : idealMask I + d.1 = idealMask J := by
        rw [idealMask_insert he_not hJcar, hd1]
      cases hskip : (symHalf && Nat.beq d.1 (2 ^ α.sum) && Nat.beq (idealMask I % 2) 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, hmaskJ]
        have hsym_step : symHalf = true → e.val = α.sum → (⟨0, Nat.zero_lt_succ _⟩ : Fin (α.sum + 1)) ∈ I := by
          intro hs he_last
          rw [hs, Bool.true_and, hd1, he_last, nat_beq_eq_decide', decide_eq_true rfl, Bool.true_and,
            nat_beq_eq_decide'] at hskip
          have hmod_ne : idealMask I % 2 ≠ 0 := decide_eq_false_iff_not.mp hskip
          have hb := bit_idealMask I ⟨0, Nat.zero_lt_succ _⟩
          rw [pow_zero, Nat.div_one] at hb
          by_contra hnot; simp only [hnot, ↓reduceIte] at hb; omega
        exact kCountGoodAux_eq_card α mode symHalf g rem (k + 1) (by omega) J (d :: revPref)
          (validPrefix_step hvp he_not hJcar hsym_step)
      · simp only [↓reduceIte]
        simp only [Bool.and_eq_true, nat_beq_eq_decide', decide_eq_true_eq] at hskip
        rcases hskip with ⟨⟨hs, hpow_eq⟩, hmod0⟩
        have he_last : e.val = α.sum := Nat.pow_right_injective (by omega : 2 ≤ 2) (hd1.symm.trans hpow_eq)
        have h0_not : (⟨0, Nat.zero_lt_succ _⟩ : Fin (α.sum + 1)) ∉ I := by
          have hb := bit_idealMask I ⟨0, Nat.zero_lt_succ _⟩
          rw [pow_zero, Nat.div_one, hmod0] at hb
          intro hmem; simp only [hmem, ↓reduceIte] at hb; omega
        symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro L _ hmem
        rcases (prefixMatches_cons_iff L.1 hk revPref e).mp hmem.1 with ⟨hpm, hsymm_eq⟩
        obtain ⟨hpm_mask, _⟩ := validPrefix_prefMask hvp hpm
        obtain ⟨Ik, hIk_car, hIk_mask, _⟩ := prefIdeal L.1 L.2 k
        have hI_eq : I = Ik := idealMask_injective (hpm_mask.symm.trans hIk_mask.symm)
        have h0_ge : k ≤ (L.1 ⟨0, Nat.zero_lt_succ _⟩).val := by
          by_contra hlt
          exact h0_not (by rw [hI_eq]; change _ ∈ Ik.carrier; rw [hIk_car]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        have hlast_eq : (L.1 ⟨α.sum, Nat.lt_succ_self _⟩).val = k := by
          have heq : (⟨α.sum, Nat.lt_succ_self _⟩ : Fin (α.sum + 1)) = L.1.symm ⟨k, hk⟩ :=
            (Fin.ext he_last.symm).trans hsymm_eq.symm
          rw [heq]; simp
        have hlt := Fin.lt_def.mp (hmem.2.1 hs)
        omega

/-- Full-fence exact count theorem for `kCountGoodAux` (without symmetry halving). -/
theorem card_goodLinExt_eq_kCountGood (α : List ℕ) (mode : LexMode) (g : CDGoal) :
    (by
      classical
      exact Fintype.card { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) //
        IsLinearExtension (fencePoset α) L ∧ SatisfiesGoal g (lcd mode (fencePoset α) L) }) =
    kCountGoodAux (mode == .mode1) false (α.sum + 1) g (kFenceDescs α) (kByRank α)
      (kGenIdeals α).length (2 ^ α.sum) (α.sum + 1) 0 [] := by
  classical
  have h := kCountGoodAux_eq_card α mode false g (α.sum + 1) 0 (Nat.zero_add _)
    (OrderIdeal.bot (fencePoset α)) [] (validPrefix_nil α false)
  rw [idealMask_bot] at h
  rw [h]
  have hpm0 : ∀ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1), PrefixMatches L 0 [] := fun _ => rfl
  simp only [hpm0, true_and, Bool.false_eq_true, false_implies]
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun L hL => ⟨L, (Finset.mem_filter.mp hL).2.1⟩) ?_ ?_ ?_
  · intro L hL; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2.2⟩
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro ⟨L, hL⟩ hmem
    exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, (Finset.mem_filter.mp hmem).2⟩, rfl⟩

/-- Palindromic half-symmetry exact count theorem: for any even-length palindromic fence `α`
(`α.sum > 0`), the total number of good linear extensions equals `2 * halfCount`. -/
theorem card_goodLinExt_eq_two_mul_sym (α : List ℕ) (heven : α.length % 2 = 0)
    (hpal : α.reverse = α) (hpos : 0 < α.sum) (mode : LexMode) (g : CDGoal) :
    (by
      classical
      exact Fintype.card { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) //
        IsLinearExtension (fencePoset α) L ∧ SatisfiesGoal g (lcd mode (fencePoset α) L) }) =
    2 * kCountGoodAux (mode == .mode1) true (α.sum + 1) g (kFenceDescs α) (kByRank α)
      (kGenIdeals α).length (2 ^ α.sum) (α.sum + 1) 0 [] := by
  classical
  have hhalf := kCountGoodAux_eq_card α mode true g (α.sum + 1) 0 (Nat.zero_add _)
    (OrderIdeal.bot (fencePoset α)) [] (validPrefix_nil α true)
  rw [idealMask_bot] at hhalf
  have hpm0 : ∀ L : Fin (α.sum + 1) ≃ Fin (α.sum + 1), PrefixMatches L 0 [] := fun _ => rfl
  simp only [hpm0, true_and, forall_const] at hhalf
  rw [hhalf]
  let e0 : PosetIso (fencePoset α) (fencePoset α.reverse) := fencePosetReverseIso α heven
  let e : PosetIso (fencePoset α) (fencePoset α) :=
    { toEquiv :=
        { toFun := fun i => ⟨α.sum - i.val, by omega⟩
          invFun := fun i => ⟨α.sum - i.val, by omega⟩
          left_inv := fun i => Fin.ext (by dsimp; omega)
          right_inv := fun i => Fin.ext (by dsimp; omega) }
      map_rel_iff' := fun u v => by
        have h := e0.map_rel_iff u v
        simp only [e0, fencePosetReverseIso] at h
        have hcast : ∀ (x y : Fin (α.sum + 1)),
            (fencePoset α.reverse).le ⟨x.val, by rw [List.sum_reverse]; exact x.isLt⟩
              ⟨y.val, by rw [List.sum_reverse]; exact y.isLt⟩ ↔ (fencePoset α).le x y := by
          intro x y; change fenceLe α.reverse _ _ ↔ fenceLe α x y
          unfold fenceLe; simp only [fenceEdgeUp, fenceEdgeDirs, hpal]
        exact (hcast ⟨α.sum - u.val, by omega⟩ ⟨α.sum - v.val, by omega⟩).symm.trans h }
  set S1 := Finset.univ.filter fun L : { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) //
      IsLinearExtension (fencePoset α) L } =>
    L.1 ⟨0, Nat.zero_lt_succ _⟩ < L.1 ⟨α.sum, Nat.lt_succ_self _⟩ ∧
    SatisfiesGoal g (lcd mode (fencePoset α) L.1)
  set S2 := Finset.univ.filter fun L : { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) //
      IsLinearExtension (fencePoset α) L } =>
    L.1 ⟨α.sum, Nat.lt_succ_self _⟩ < L.1 ⟨0, Nat.zero_lt_succ _⟩ ∧
    SatisfiesGoal g (lcd mode (fencePoset α) L.1)
  have hS2_eq : S2.card = S1.card := by
    refine Finset.card_bij (fun L _ => ⟨e.toEquiv.symm.trans L.1, fun x y hxy =>
        L.2 _ _ ((e.symm.map_rel_iff x y).mpr hxy)⟩) ?_ ?_ ?_
    · intro L hL
      rcases (Finset.mem_filter.mp hL).2 with ⟨hlt, hgood⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have h1 : e.toEquiv.symm ⟨0, Nat.zero_lt_succ _⟩ = ⟨α.sum, Nat.lt_succ_self _⟩ := Fin.ext (by simp [e])
        have h2 : e.toEquiv.symm ⟨α.sum, Nat.lt_succ_self _⟩ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [e])
        change L.1 (e.toEquiv.symm ⟨0, Nat.zero_lt_succ _⟩) < L.1 (e.toEquiv.symm ⟨α.sum, Nat.lt_succ_self _⟩)
        rw [h1, h2]; exact hlt
      · have hmap := e.mapChainDecomp_satisfiesGoal hgood
        rwa [← lcd_mapChainDecomp mode e L.1] at hmap
    · intro L₁ _ L₂ _ h
      have h1 : e.toEquiv.symm.trans L₁.1 = e.toEquiv.symm.trans L₂.1 := congrArg Subtype.val h
      apply Subtype.ext; apply Equiv.ext; intro x
      have h2 := congrArg (fun f => f (e.toEquiv x)) h1
      simpa using h2
    · intro L' hL'
      rcases (Finset.mem_filter.mp hL').2 with ⟨hlt, hgood⟩
      let L : { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) // IsLinearExtension (fencePoset α) L } :=
        ⟨e.toEquiv.trans L'.1, fun x y hxy => L'.2 _ _ ((e.map_rel_iff x y).mpr hxy)⟩
      refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · have h1 : e.toEquiv ⟨0, Nat.zero_lt_succ _⟩ = ⟨α.sum, Nat.lt_succ_self _⟩ := Fin.ext (by simp [e])
        have h2 : e.toEquiv ⟨α.sum, Nat.lt_succ_self _⟩ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [e])
        change L'.1 (e.toEquiv ⟨α.sum, Nat.lt_succ_self _⟩) < L'.1 (e.toEquiv ⟨0, Nat.zero_lt_succ _⟩)
        rw [h1, h2]; exact hlt
      · have hmap := e.symm.mapChainDecomp_satisfiesGoal hgood
        rwa [← lcd_mapChainDecomp mode e.symm L'.1] at hmap
      · apply Subtype.ext; ext x; simp [L]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hunion : (S1 ∪ S2).card = Fintype.card { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) //
      IsLinearExtension (fencePoset α) L ∧ SatisfiesGoal g (lcd mode (fencePoset α) L) } := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun L _ => L.1) ?_ ?_ ?_
    · intro L hL
      rw [Finset.mem_union] at hL
      rcases hL with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.2, (Finset.mem_filter.mp h1).2.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.2, (Finset.mem_filter.mp h2).2.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro L hL
      rcases (Finset.mem_filter.mp hL).2 with ⟨hlin, hgood⟩
      have hne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (α.sum + 1)) ≠ ⟨α.sum, Nat.lt_succ_self _⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hLne : L ⟨0, Nat.zero_lt_succ _⟩ ≠ L ⟨α.sum, Nat.lt_succ_self _⟩ := fun h => hne (L.injective h)
      refine ⟨⟨L, hlin⟩, ?_, rfl⟩
      rw [Finset.mem_union]
      rcases lt_or_gt_of_ne hLne with hlt | hgt
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hgood⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hgood⟩)
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hS2_eq]
  omega

/-! ## Section 8: General DP Linear-Extension Counter (`card_linearExtension_of_dp`) -/

private def SubLinExtGen (α : List ℕ) (I : OrderIdeal (fencePoset α)) : Type :=
  { f : { x : Fin (α.sum + 1) // x ∈ I } ≃ Fin I.rank //
    ∀ x y : { x : Fin (α.sum + 1) // x ∈ I }, (fencePoset α).le x.1 y.1 → (f x).val ≤ (f y).val }

private noncomputable instance (α : List ℕ) (I : OrderIdeal (fencePoset α)) :
    Fintype (SubLinExtGen α I) := Subtype.fintype _

def dpLookup (tbl : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  match tbl.find? (fun p => Nat.beq p.1 m) with
  | some p => p.2
  | none => 0

/-- Pure-kernel DP recurrence verifier for counting linear extensions of `fencePoset α`. -/
def kCheckDP (α : List ℕ) (tbl : List (ℕ × ℕ)) (expectedTop : ℕ) : Bool :=
  let n := α.sum + 1
  let ideals := (kGenIdeals α).map Prod.fst
  Nat.beq (dpLookup tbl 0) 1 &&
  Nat.beq (dpLookup tbl (Nat.pow 2 n - 1)) expectedTop &&
  ideals.all fun m =>
    if Nat.beq m 0 then true
    else
      let s := ((List.range n).map fun e =>
        if Nat.beq ((m / Nat.pow 2 e) % 2) 1 && ideals.contains (m - Nat.pow 2 e)
        then dpLookup tbl (m - Nat.pow 2 e) else 0).sum
      Nat.beq (dpLookup tbl m) s

private theorem subLinExtGen_heq {α : List ℕ} {J₁ J₂ : OrderIdeal (fencePoset α)}
    (hJ : J₁ = J₂) (g₁ : SubLinExtGen α J₁) (g₂ : SubLinExtGen α J₂)
    (hval : ∀ (x : Fin (α.sum + 1)) (h₁ : x ∈ J₁) (h₂ : x ∈ J₂), (g₁.1 ⟨x, h₁⟩).val = (g₂.1 ⟨x, h₂⟩).val) :
    HEq g₁ g₂ := by
  subst hJ
  exact heq_of_eq (Subtype.ext (Equiv.ext fun x => Fin.ext (hval x.1 x.2 x.2)))

private theorem card_subLinExtGen_eq_dp (α : List ℕ) (tbl : List (ℕ × ℕ)) (expectedTop : ℕ)
    (hdp : kCheckDP α tbl expectedTop = true) :
    ∀ (k : ℕ) (I : OrderIdeal (fencePoset α)), I.rank = k →
      Fintype.card (SubLinExtGen α I) = dpLookup tbl (idealMask I)
  | 0, I, hrank => by
    have hI : I = OrderIdeal.bot (fencePoset α) := by
      ext x; simp [Finset.card_eq_zero.mp hrank, OrderIdeal.bot]
    subst hI
    unfold kCheckDP at hdp
    simp only [Bool.and_eq_true, nat_beq_eq_decide', decide_eq_true_eq] at hdp
    rw [idealMask_bot, hdp.1.1]
    have huniq : Unique (SubLinExtGen α (OrderIdeal.bot (fencePoset α))) :=
      { default := ⟨{ toFun := fun x => absurd x.2 (Finset.notMem_empty _)
                      invFun := fun i => absurd i.isLt (by simp)
                      left_inv := fun x => absurd x.2 (Finset.notMem_empty _)
                      right_inv := fun i => absurd i.isLt (by simp) },
                    fun x => absurd x.2 (Finset.notMem_empty _)⟩
        uniq := fun f => by apply Subtype.ext; ext x; exact absurd x.2 (Finset.notMem_empty _) }
    exact Fintype.card_unique
  | k + 1, I, hrank => by
    set n := α.sum + 1
    set ideals := (kGenIdeals α).map Prod.fst
    have hmem_ideals : ∀ m : ℕ, m ∈ ideals ↔ ∃ J : OrderIdeal (fencePoset α), idealMask J = m := by
      intro m
      simp only [ideals, List.mem_map]
      constructor
      · rintro ⟨⟨m', r⟩, hm, rfl⟩
        obtain ⟨J, hJm, _⟩ := ((kGenIdeals_exact α).2 m' r).mp hm
        exact ⟨J, hJm⟩
      · rintro ⟨J, rfl⟩
        exact ⟨(idealMask J, J.rank), ((kGenIdeals_exact α).2 _ _).mpr ⟨J, rfl, rfl⟩, rfl⟩
    let lowCovers := Finset.univ.filter fun e : Fin n =>
      e ∈ I ∧ (idealMask I - 2 ^ e.val) ∈ ideals
    have hsub_ideal : ∀ e ∈ lowCovers, ∃ J : OrderIdeal (fencePoset α),
        J.carrier = I.carrier.erase e ∧ J.rank = k ∧ idealMask J = idealMask I - 2 ^ e.val := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, heI, hmask_in⟩
      obtain ⟨J, hJm⟩ := (hmem_ideals _).mp hmask_in
      have hmask_erase : finsetMask (I.carrier.erase e) = idealMask I - 2 ^ e.val := by
        have hadd := Finset.add_sum_erase I.carrier (fun x : Fin n => 2 ^ x.val) heI
        unfold idealMask finsetMask; omega
      have hJcar : J.carrier = I.carrier.erase e := finsetMask_injective (hJm.trans hmask_erase.symm)
      refine ⟨J, hJcar, ?_, hJm⟩
      unfold OrderIdeal.rank; rw [hJcar, Finset.card_erase_of_mem heI]
      change I.rank - 1 = k; omega
    have hlast_max : ∀ (f : SubLinExtGen α I), (f.1.symm ⟨k, by omega⟩).1 ∈ lowCovers := by
      intro f
      set xlast := f.1.symm ⟨k, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, xlast.2, ?_⟩
      have hmask_erase : finsetMask (I.carrier.erase xlast.1) = idealMask I - 2 ^ xlast.1.val := by
        have hadd := Finset.add_sum_erase I.carrier (fun x : Fin n => 2 ^ x.val) xlast.2
        unfold idealMask finsetMask; omega
      have hlow : ∀ ⦃u v : Fin n⦄, v ∈ I.carrier.erase xlast.1 → (fencePoset α).le u v → u ∈ I.carrier.erase xlast.1 := by
        intro u v hv huv
        rcases Finset.mem_erase.mp hv with ⟨hvne, hvI⟩
        refine Finset.mem_erase.mpr ⟨?_, I.isLower hvI huv⟩
        intro hueq; subst hueq
        have hle := f.2 xlast ⟨v, hvI⟩ huv
        have hxl : (f.1 xlast).val = k := by simp [xlast]
        have hvl : (f.1 ⟨v, hvI⟩).val < k + 1 := by have := (f.1 ⟨v, hvI⟩).isLt; omega
        have : f.1 ⟨v, hvI⟩ = f.1 xlast := Fin.ext (by omega)
        exact hvne (congrArg Subtype.val (f.1.injective this))
      exact (hmem_ideals _).mpr ⟨⟨I.carrier.erase xlast.1, hlow⟩, hmask_erase⟩
    let Jof (e : { e : Fin n // e ∈ lowCovers }) : OrderIdeal (fencePoset α) :=
      Classical.choose (hsub_ideal e.1 e.2)
    have hJof (e : { e : Fin n // e ∈ lowCovers }) :
        (Jof e).carrier = I.carrier.erase e.1 ∧ (Jof e).rank = k ∧
        idealMask (Jof e) = idealMask I - 2 ^ e.1.val :=
      Classical.choose_spec (hsub_ideal e.1 e.2)
    have hcard_eq : Fintype.card (SubLinExtGen α I) =
        ∑ e : { e : Fin n // e ∈ lowCovers }, Fintype.card (SubLinExtGen α (Jof e)) := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun f =>
            let e : { e : Fin n // e ∈ lowCovers } := ⟨(f.1.symm ⟨k, by omega⟩).1, hlast_max f⟩
            have hJ := hJof e
            have hmem_iff : ∀ x : Fin n, x ∈ Jof e ↔ x ≠ e.1 ∧ x ∈ I := fun x => by
              change x ∈ (Jof e).carrier ↔ _; rw [hJ.1, Finset.mem_erase]; rfl
            let g : { x : Fin n // x ∈ Jof e } ≃ Fin (Jof e).rank :=
              { toFun := fun x =>
                  have hxI : x.1 ∈ I := ((hmem_iff x.1).mp x.2).2
                  have hxne : x.1 ≠ e.1 := ((hmem_iff x.1).mp x.2).1
                  have hlt : (f.1 ⟨x.1, hxI⟩).val < (Jof e).rank := by
                    have hlt1 : (f.1 ⟨x.1, hxI⟩).val < k + 1 := by have := (f.1 ⟨x.1, hxI⟩).isLt; omega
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
                    have hveq : i.val = k := congrArg Fin.val (f.1.symm.injective hyeq)
                    have := i.isLt; omega
                  ⟨y.1, (hmem_iff y.1).mpr ⟨hyne, y.2⟩⟩
                left_inv := fun x => by
                  apply Subtype.ext
                  change (f.1.symm (f.1 ⟨x.1, _⟩)).1 = x.1
                  simp
                right_inv := fun i => by
                  apply Fin.ext; dsimp only
                  exact congrArg Fin.val (f.1.apply_symm_apply ⟨i.val, by have := i.isLt; omega⟩) }
            ⟨e, ⟨g, fun x y hxy => f.2 ⟨x.1, ((hmem_iff x.1).mp x.2).2⟩ ⟨y.1, ((hmem_iff y.1).mp y.2).2⟩ hxy⟩⟩
          invFun := fun ⟨e, g⟩ =>
            have hJ := hJof e
            have hmem_iff : ∀ x : Fin n, x ∈ Jof e ↔ x ≠ e.1 ∧ x ∈ I := fun x => by
              change x ∈ (Jof e).carrier ↔ _; rw [hJ.1, Finset.mem_erase]; rfl
            have heI : e.1 ∈ I := (Finset.mem_filter.mp e.2).2.1
            let f : { x : Fin n // x ∈ I } ≃ Fin I.rank :=
              { toFun := fun x =>
                  if hxe : x.1 = e.1 then ⟨k, by omega⟩
                  else ⟨(g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩).val, by
                    have := (g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩).isLt; omega⟩
                invFun := fun i =>
                  if hik : i.val = k then ⟨e.1, heI⟩
                  else
                    let y := g.1.symm ⟨i.val, by have := i.isLt; omega⟩
                    ⟨y.1, ((hmem_iff y.1).mp y.2).2⟩
                left_inv := fun x => by
                  apply Subtype.ext; dsimp only
                  by_cases hxe : x.1 = e.1
                  · simp [hxe]
                  · have hne : (g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩).val ≠ k := by
                      have := (g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩).isLt; omega
                    simp only [hxe, ↓reduceDIte, hne]
                    exact congrArg Subtype.val (g.1.symm_apply_apply ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩)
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
                  exact ((hmem_iff e.1).mp ((Jof e).isLower hyJ (hxe ▸ hxy))).1 rfl
              · by_cases hye : y.1 = e.1
                · simp only [Equiv.coe_fn_mk, hxe, hye, ↓reduceDIte]
                  have := (g.1 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩).isLt; omega
                · simp only [Equiv.coe_fn_mk, hxe, hye, ↓reduceDIte]
                  exact g.2 ⟨x.1, (hmem_iff x.1).mpr ⟨hxe, x.2⟩⟩
                    ⟨y.1, (hmem_iff y.1).mpr ⟨hye, y.2⟩⟩ hxy⟩
          left_inv := fun f => by
            apply Subtype.ext; ext x; simp only [Equiv.coe_fn_mk]
            split_ifs with hxe
            · have hxeq : x = f.1.symm ⟨k, by omega⟩ := Subtype.ext hxe; rw [hxeq]; simp
            · rfl
          right_inv := fun ⟨e, g⟩ => by
            apply Sigma.ext
            · apply Subtype.ext; dsimp only; simp
            · refine subLinExtGen_heq (congrArg Jof (by apply Subtype.ext; dsimp only; simp)) _ _ fun x h₁ h₂ => ?_
              have hxe : x ≠ e.1 := by
                change x ∈ (Jof e).carrier at h₂; rw [(hJof e).1] at h₂; exact (Finset.mem_erase.mp h₂).1
              simp [hxe] }
    rw [hcard_eq]
    have hsum_ih : ∑ e : { e : Fin n // e ∈ lowCovers }, Fintype.card (SubLinExtGen α (Jof e)) =
        ∑ e ∈ lowCovers, dpLookup tbl (idealMask I - 2 ^ e.val) := by
      rw [← Finset.sum_attach lowCovers (fun e => dpLookup tbl (idealMask I - 2 ^ e.val))]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [card_subLinExtGen_eq_dp α tbl expectedTop hdp k (Jof e) (hJof e).2.1, (hJof e).2.2]
    rw [hsum_ih]
    unfold kCheckDP at hdp
    simp only [Bool.and_eq_true, List.all_eq_true] at hdp
    have hrec := hdp.2 (idealMask I) ((hmem_ideals _).mpr ⟨I, rfl⟩)
    have hne0 : idealMask I ≠ 0 := by
      intro h0
      have : I.carrier = ∅ := finsetMask_injective (by simpa [idealMask, finsetMask] using h0)
      have : I.rank = 0 := by unfold OrderIdeal.rank; rw [this]; simp
      omega
    have hbeq0 : Nat.beq (idealMask I) 0 = false := by rw [nat_beq_eq_decide']; simp [hne0]
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, nat_beq_eq_decide', decide_eq_true_eq] at hrec
    rw [hrec]
    have hrange : ∀ (m : ℕ) (f : ℕ → ℕ), ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
      intro m f; induction m with
      | zero => simp
      | succ j ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [hrange, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [lowCovers, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      List.contains_eq_mem]
    change e ∈ I ∧ idealMask I - 2 ^ e.val ∈ ideals ↔
      (idealMask I / 2 ^ e.val) % 2 = 1 ∧ (idealMask I - 2 ^ e.val) ∈ ideals
    rw [bit_idealMask I e]
    by_cases he : e ∈ I <;> simp [he]

/-- **Universal DP Linear-Extension Count Theorem:** if `kCheckDP α tbl expectedTop = true`,
then `fencePoset α` has exactly `expectedTop` linear extensions. -/
theorem card_linearExtension_of_dp (α : List ℕ) (tbl : List (ℕ × ℕ)) (expectedTop : ℕ)
    (hdp : kCheckDP α tbl expectedTop = true) :
    Fintype.card { L : Fin (α.sum + 1) ≃ Fin (α.sum + 1) // IsLinearExtension (fencePoset α) L } =
      expectedTop := by
  have htop_rank : (OrderIdeal.top (fencePoset α)).rank = α.sum + 1 := Fintype.card_fin _
  have htop_mask : idealMask (OrderIdeal.top (fencePoset α)) = 2 ^ (α.sum + 1) - 1 := by
    have huniv : ∀ m : ℕ, (∑ x : Fin m, 2 ^ x.val) + 1 = 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ k ih => rw [Fin.sum_univ_castSucc, Nat.pow_succ]; simp only [Fin.val_castSucc, Fin.val_last]; omega
    have h := huniv (α.sum + 1)
    unfold idealMask finsetMask OrderIdeal.top
    dsimp only
    omega
  have hcard := card_subLinExtGen_eq_dp α tbl expectedTop hdp (α.sum + 1) (OrderIdeal.top (fencePoset α)) htop_rank
  have htop_val : dpLookup tbl (2 ^ (α.sum + 1) - 1) = expectedTop := by
    unfold kCheckDP at hdp
    simp only [Bool.and_eq_true, nat_beq_eq_decide', decide_eq_true_eq] at hdp
    exact hdp.1.2
  rw [htop_mask, htop_val] at hcard
  rw [← hcard]
  refine Fintype.card_congr
    { toFun := fun ⟨L, hL⟩ =>
        ⟨{ toFun := fun x => (L x.1).cast htop_rank.symm
           invFun := fun i => ⟨L.symm (i.cast htop_rank), Finset.mem_univ _⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun i => by simp },
         fun x y hxy => by simpa using Fin.le_def.mp (hL x.1 y.1 hxy)⟩
      invFun := fun ⟨f, hf⟩ =>
        ⟨{ toFun := fun x => (f ⟨x, Finset.mem_univ _⟩).cast htop_rank
           invFun := fun i => (f.symm (i.cast htop_rank.symm)).1
           left_inv := fun x => by simp
           right_inv := fun i => by
             dsimp only
             calc Fin.cast htop_rank (f ⟨(f.symm (i.cast htop_rank.symm)).1, Finset.mem_univ _⟩)
                 = Fin.cast htop_rank (f (f.symm (i.cast htop_rank.symm))) :=
                   congrArg (fun x => Fin.cast htop_rank (f x)) (Subtype.ext rfl)
               _ = i := by simp },
         fun x y hxy => Fin.le_def.mpr (by simpa using hf ⟨x, Finset.mem_univ _⟩ ⟨y, Finset.mem_univ _⟩ hxy)⟩
      left_inv := fun ⟨_, _⟩ => by apply Subtype.ext; ext x; simp
      right_inv := fun ⟨_, _⟩ => by apply Subtype.ext; ext x; simp }

end FenceLexCounterexample
