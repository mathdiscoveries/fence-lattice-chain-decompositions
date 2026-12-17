/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanBridge
public import FenceLexCounterexample.MaxLeanHandExamples
public import FenceLexCounterexample.MaxLeanChunks.HeadDiag_Agg

/-!
# Complete Pure-Kernel Mode-1 Diagnostics for `headFence = F(2, 1, 1, 1, 1, 1, 2)` (Proposition 8(3))

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Formally proves EVERY diagnostic statistic in Proposition 8(3) across all `16,451` linear extensions
of `headFence = F(2, 1, 1, 1, 1, 1, 2)` under Mode 1 in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`,
standard 3 axioms only):
- Exact off-center chain count histogram `headOffHistExpected`:
  `0:0, 1:0, 2:22, 3:20, 4:102, 5:133, 6:349, 7:446, 8:767, 9:1027, 10:1428, 11:1702, 12:1925,
   13:2049, 14:2004, 15:1714, 16:1247, 17:824, 18:436, 19:193, 20:55, 21:7, 22:1`
  (so min = `2` attained by `22` extensions, peak/mode = `13` attained by `2,049` extensions,
   max = `22` attained by `1` extension, and EVERY linear extension leaves at least `2` chains off center!).
- Exact chain-count distribution `headChainHistExpected`:
  `19:1098, 20:3472, 21:5160, 22:3961, 23:1957, 24:687, 25:110, 26:6`.
- Exact count of extensions whose first off-center chain has rank span `(1, 8)`: **`7,484`**.
-/

@[expose] public section

namespace FenceLexCounterexample

open HeadKernel MaxLeanKernel

/-! ## Section 1: Mathematical Diagnostic Predicates on `ChainDecomp headFence` -/

/-- Number of off-center chains (`u + v ≠ 10`) in a chain decomposition of `headFence`. -/
def headOffCenterCount (cd : ChainDecomp headFence) : ℕ :=
  (cd.chains.filter fun c => decide (c.botRank + c.topRank ≠ 10)).length

/-- Whether the first off-center chain (`u + v ≠ 10`) in `cd.chains` has rank span `(1, 8)`. -/
def headFirstOffIs18 (cd : ChainDecomp headFence) : Bool :=
  match cd.chains.find? (fun c => decide (c.botRank + c.topRank ≠ 10)) with
  | some c => decide (c.botRank = 1 ∧ c.topRank = 8)
  | none => false

/-- Expected exact Mode-1 off-center chain count histogram (`k = 0..22`) on `headFence`. -/
def headOffHistExpected : List ℕ :=
  [0, 0, 22, 20, 102, 133, 349, 446, 767, 1027, 1428, 1702, 1925, 2049, 2004, 1714, 1247, 824, 436, 193, 55, 7, 1]

/-- Expected exact Mode-1 chain-count histogram (`k = 0..26`) on `headFence`. -/
def headChainHistExpected : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1098, 3472, 5160, 3961, 1957, 687, 110, 6]

/-! ## Section 2: Linking `kHeadFullLCDM1` and `kAnalyzeHeadIvs` to `lcd .mode1 headFence L` -/

private theorem nat_beq_eq_decide'' (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · symm; exact decide_eq_false (by intro heq; subst heq; simp at h)
  · symm; exact decide_eq_true (Nat.eq_of_beq_eq_true h)

private theorem kAnalyzeHeadIvs_spec (ivs : List (ℕ × ℕ)) (off len : ℕ) (seenOff is18 : Bool) :
    let res := kAnalyzeHeadIvs ivs off len seenOff is18
    res.1 = off + (ivs.filter fun p => decide (p.1 + p.2 ≠ 10)).length ∧
    res.2.1 = len + ivs.length ∧
    res.2.2 = (if seenOff then is18 else
      match ivs.find? (fun p => decide (p.1 + p.2 ≠ 10)) with
      | some p => decide (p.1 = 1 ∧ p.2 = 8)
      | none => is18) := by
  induction ivs generalizing off len seenOff is18 with
  | nil =>
    cases seenOff <;> simp [kAnalyzeHeadIvs]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    unfold kAnalyzeHeadIvs
    rw [nat_beq_eq_decide'']
    by_cases huv : u + v = 10
    · simp only [huv, decide_true, ↓reduceIte, List.filter_cons, List.length_cons, List.find?_cons]
      have h := ih off (len + 1) seenOff is18
      refine ⟨h.1, by omega, h.2.2⟩
    · have hne : decide (u + v ≠ 10) = true := decide_eq_true huv
      simp only [huv, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hne,
        List.length_cons, List.find?_cons, nat_beq_eq_decide'']
      have h := ih (off + 1) (len + 1) true (if seenOff then is18 else decide (u = 1) && decide (v = 8))
      refine ⟨by omega, by omega, ?_⟩
      rw [h.2.2]
      cases seenOff
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hu : u = 1 <;> by_cases hv : v = 8 <;> simp [hu, hv]
      · simp only [↓reduceIte]

private theorem kAnalyzeHeadIvs_cd (cd : ChainDecomp headFence) :
    kAnalyzeHeadIvs (cd.chains.map fun c => (c.botRank, c.topRank)) 0 0 false false =
      (headOffCenterCount cd, cd.chains.length, headFirstOffIs18 cd) := by
  have h := kAnalyzeHeadIvs_spec (cd.chains.map fun c => (c.botRank, c.topRank)) 0 0 false false
  dsimp only at h
  have hfind : (cd.chains.map fun c => (c.botRank, c.topRank)).find? (fun p => decide (p.1 + p.2 ≠ 10)) =
      (cd.chains.find? fun c => decide (c.botRank + c.topRank ≠ 10)).map (fun c => (c.botRank, c.topRank)) := by
    induction cd.chains with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.map_cons, List.find?_cons]
      cases decide (c.botRank + c.topRank ≠ 10)
      · exact ih
      · rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [h.1, Nat.zero_add, List.filter_map, List.length_map]; rfl
  · rw [h.2.1, Nat.zero_add, List.length_map]
  · rw [h.2.2]; simp only [Bool.false_eq_true, ↓reduceIte, hfind, headFirstOffIs18]
    cases cd.chains.find? fun c => decide (c.botRank + c.topRank ≠ 10) <;> rfl

private theorem popAddableCover_head_step (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L)
    (k : ℕ) (hk : k < 10) :
    popAddableCover (prefMask L k) (prefUsed L k)
      ((List.finRange 10).drop k |>.map fun i => descAt headDescSpec (L.symm i)) [] =
    some (prefMask L (k + 1),
      ((List.finRange 10).drop (k + 1)).map fun i => descAt headDescSpec (L.symm i)) := by
  have hdrop : (List.finRange 10).drop k = ⟨k, hk⟩ :: (List.finRange 10).drop (k + 1) := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ]
      exact Fin.ext (by dsimp; omega)
  rw [hdrop, List.map_cons]
  unfold popAddableCover
  have hlo : hasLo (prefMask L k) (descAt headDescSpec (L.symm ⟨k, hk⟩)) = true := by
    let Ik : OrderIdeal headFence :=
      { carrier := Finset.univ.filter fun e : Fin 10 => (L e).val < k
        isLower := fun x y hy hxy => by
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_univ _, lt_of_le_of_lt (Fin.le_def.mp (hL x y hxy)) hy.2⟩ }
    let Ik1 : OrderIdeal headFence :=
      { carrier := Finset.univ.filter fun e : Fin 10 => (L e).val < k + 1
        isLower := fun x y hy hxy => by
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_univ _, lt_of_le_of_lt (Fin.le_def.mp (hL x y hxy)) hy.2⟩ }
    have hcar : Ik1.carrier = insert (L.symm ⟨k, hk⟩) Ik.carrier := by
      ext e
      simp only [Ik, Ik1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr h
        · exact Or.inl (L.injective (by simp [Fin.ext_iff, h]))
      · rintro (rfl | h)
        · simp
        · omega
    have hnot : L.symm ⟨k, hk⟩ ∉ Ik := by simp [← OrderIdeal.mem_carrier, Ik]
    have hcov : Covers headFence Ik Ik1 := by
      refine ⟨?_, ?_⟩
      · intro x hx; rw [hcar]; exact Finset.mem_insert_of_mem hx
      · unfold OrderIdeal.rank; rw [hcar, Finset.card_insert_of_notMem hnot]
    have hcan : canAddDesc (idealMask Ik) (descAt headDescSpec (L.symm ⟨k, hk⟩)) = true :=
      (headDescSpec.canAdd_iff Ik (L.symm ⟨k, hk⟩)).mpr ⟨hnot, Ik1, hcov, hcar⟩
    exact (Bool.and_eq_true _ _ |>.mp hcan).2
  have hnext : prefMask L k + (descAt headDescSpec (L.symm ⟨k, hk⟩)).1 = prefMask L (k + 1) := by
    simp only [descAt, headDescSpec.pow_eq]
    unfold prefMask finsetMask
    have hsplit : (Finset.univ.filter fun e : Fin 10 => (L e).val < k + 1) =
        insert (L.symm ⟨k, hk⟩) (Finset.univ.filter fun e : Fin 10 => (L e).val < k) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr h
        · exact Or.inl (L.injective (by simp [Fin.ext_iff, h]))
      · rintro (rfl | h)
        · simp
        · omega
    have hnotmem : L.symm ⟨k, hk⟩ ∉ (Finset.univ.filter fun e : Fin 10 => (L e).val < k) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, Nat.add_comm]
  have hnotused : usedBit (prefUsed L k) (prefMask L (k + 1)) = false := by
    have hstep_lt : ∀ j < 10, prefMask L j < prefMask L (j + 1) := by
      intro j hj
      have hsp : (Finset.univ.filter fun e : Fin 10 => (L e).val < j + 1) =
          insert (L.symm ⟨j, hj⟩) (Finset.univ.filter fun e : Fin 10 => (L e).val < j) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr h
          · exact Or.inl (L.injective (by simp [Fin.ext_iff, h]))
        · rintro (rfl | h)
          · simp
          · omega
      have hnm : L.symm ⟨j, hj⟩ ∉ (Finset.univ.filter fun e : Fin 10 => (L e).val < j) := by simp
      have heq : prefMask L (j + 1) = prefMask L j + 2 ^ (L.symm ⟨j, hj⟩).val := by
        unfold prefMask finsetMask; rw [hsp, Finset.sum_insert hnm, Nat.add_comm]
      have hpos : 0 < 2 ^ (L.symm ⟨j, hj⟩).val := Nat.two_pow_pos _
      omega
    have hmono : ∀ a b, a < b → b ≤ 10 → prefMask L a < prefMask L b := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b' ih =>
        have hlt1 := hstep_lt b' (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | rfl
        · exact lt_trans (ih h (by omega)) hlt1
        · exact hlt1
    have hlt_pow : ∀ j ≤ k, prefMask L j < prefMask L (k + 1) :=
      fun j hj => hmono j (k + 1) (by omega) (by omega)
    have hbound : prefUsed L k < 2 ^ (prefMask L (k + 1)) := by
      unfold prefUsed
      have hsum_sub : ∀ {s t : Finset ℕ}, s ⊆ t → (∑ x ∈ s, 2 ^ x) ≤ ∑ x ∈ t, 2 ^ x := by
        intro s t hst
        rw [← Finset.sum_sdiff hst]
        exact Nat.le_add_left _ _
      have hsum_lt : ∀ m ≤ k, (∑ j ∈ Finset.range (m + 1), 2 ^ prefMask L j) < 2 ^ prefMask L (k + 1) := by
        intro m hm
        have hsub : (Finset.range (m + 1)).image (prefMask L) ⊆ Finset.range (prefMask L (k + 1)) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (hlt_pow j (by simp at hj; omega))
        have hinj : Set.InjOn (prefMask L) (Finset.range (m + 1)) := by
          intro a ha b hb hab
          by_contra hne
          have ha' : a ≤ 10 := by simp at ha; omega
          have hb' : b ≤ 10 := by simp at hb; omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd hab (ne_of_lt (hmono a b hlt hb'))
          · exact absurd hab.symm (ne_of_lt (hmono b a hgt ha'))
        calc ∑ j ∈ Finset.range (m + 1), 2 ^ prefMask L j
            = ∑ x ∈ (Finset.range (m + 1)).image (prefMask L), 2 ^ x := (Finset.sum_image (fun a ha b hb => hinj ha hb)).symm
          _ ≤ ∑ x ∈ Finset.range (prefMask L (k + 1)), 2 ^ x := hsum_sub hsub
          _ < 2 ^ prefMask L (k + 1) := by
              have hgeom : ∀ t : ℕ, (∑ x ∈ Finset.range t, 2 ^ x) + 1 = 2 ^ t := by
                intro t; induction t with
                | zero => simp
                | succ s ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega
              have := hgeom (prefMask L (k + 1)); omega
      exact hsum_lt k (le_refl k)
    unfold usedBit
    have hdiv : Nat.div (prefUsed L k) (Nat.pow 2 (prefMask L (k + 1))) = 0 := Nat.div_eq_of_lt hbound
    rw [hdiv]; rfl
  simp only [hlo, ↓reduceIte, hnext, hnotused, Bool.not_false, List.reverseAux]

private theorem extendRem_head_chain0 (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    ∀ rem k, k + rem = 10 →
      extendRem rem (prefMask L k) k (prefUsed L k)
        (((List.finRange 10).drop k).map fun i => descAt headDescSpec (L.symm i)) =
      (10, prefUsed L 10) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk
    have hk10 : k = 10 := by omega
    subst hk10; rfl
  | succ r ih =>
    intro k hk
    unfold extendRem
    rw [popAddableCover_head_step L hL k (by omega)]
    dsimp only
    have hpu : prefUsed L k + Nat.pow 2 (prefMask L (k + 1)) = prefUsed L (k + 1) :=
      (Finset.sum_range_succ (fun j => 2 ^ prefMask L j) (k + 1)).symm
    rw [hpu]
    exact ih (k + 1) (by omega)

private theorem kHeadByRankAll_exact :
    ∀ r (hr : r < kHeadByRankAll.length) (m : ℕ),
      m ∈ kHeadByRankAll[r]'hr ↔ ∃ I : OrderIdeal headFence, I.rank = r ∧ idealMask I = m := by
  have hsub1 : (List.range 11).all (fun r =>
      (kHeadByRankAll.getD r []).all fun x => ((kByRank headAlpha).getD r []).contains x) = true := by
    decide +kernel
  have hsub2 : (List.range 11).all (fun r =>
      ((kByRank headAlpha).getD r []).all fun x => (kHeadByRankAll.getD r []).contains x) = true := by
    decide +kernel
  have hlen2 : (kByRank headAlpha).length = 11 := by decide +kernel
  intro r hr m
  have hr11 : r < 11 := hr
  have hr2 : r < (kByRank headAlpha).length := by omega
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hsub1 r (List.mem_range.mpr hr11))
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hsub2 r (List.mem_range.mpr hr11))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr2,
    Option.getD_some, List.contains_eq_mem, decide_eq_true_eq] at h1 h2
  exact ⟨fun hm => (kByRank_exact headAlpha r hr2 m).mp (h1 m hm),
         fun hI => h2 m ((kByRank_exact headAlpha r hr2 m).mpr hI)⟩

private theorem kHeadFullLCDM1_eq_lcd (L : Fin 10 ≃ Fin 10) (hL : IsLinearExtension headFence L) :
    kHeadFullLCDM1 (orderOfLabel headDescSpec L) (prefUsed L 10) =
      (lcd .mode1 headFence L).chains.map fun c => (c.botRank, c.topRank) := by
  have hrun := runFullLCD_sound headDescSpec .mode1 L kHeadByRankAll 105
    rfl (by rw [card_orderIdeal_headFence]) kHeadByRankAll_exact
  rw [← kFullLCD_eq_runFullLCD] at hrun
  rw [← hrun]
  unfold kFullLCD kHeadFullLCDM1
  change (0, 10) :: kFullLCDAux true 10 (orderOfLabel headDescSpec L) (orderOfLabel headDescSpec L)
      104 1 (keyBucket (orderOfLabel headDescSpec L) (prefUsed L 10) [1, 8, 32, 128])
      kHeadByRankAll.tail.tail (prefUsed L 10) =
    kFullLCDAux true 10 (orderOfLabel headDescSpec L) (orderOfLabel headDescSpec L)
      105 0 (keyBucket (orderOfLabel headDescSpec L) 0 [0]) kHeadByRankAll.tail 0
  have hfind0 : findNextRank true (orderOfLabel headDescSpec L) 0 0
      (keyBucket (orderOfLabel headDescSpec L) 0 [0]) kHeadByRankAll.tail =
      some (0, 0, [], kHeadByRankAll.tail) := by
    conv_lhs => unfold findNextRank
    rfl
  conv_rhs => unfold kFullLCDAux
  rw [hfind0]
  dsimp only
  have hfilt0 : filterNotIn 0 (orderOfLabel headDescSpec L) = orderOfLabel headDescSpec L := by
    have hall : ∀ d ∈ orderOfLabel headDescSpec L, Nat.beq (Nat.mod (Nat.div 0 d.1) 2) 0 = true := by
      intro d _
      change Nat.beq (Nat.mod (0 / d.1) 2) 0 = true
      rw [Nat.zero_div]; rfl
    suffices ∀ l : List ElemDesc, (∀ d ∈ l, Nat.beq (Nat.mod (Nat.div 0 d.1) 2) 0 = true) →
        filterNotIn 0 l = l from this _ hall
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro h; unfold filterNotIn; rw [h d (List.mem_cons_self ..)]
      exact congrArg (d :: ·) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  rw [hfilt0]
  have h0 : prefMask L 0 = 0 := by simp [prefMask, finsetMask]
  have hu0 : prefUsed L 0 = 1 := by simp [prefUsed, h0]
  have hext := extendRem_head_chain0 L hL 10 0 (by omega)
  simp only [h0, hu0, List.drop_zero] at hext
  change (0, 10) :: _ = (0, (extendRem 10 0 0 1 (orderOfLabel headDescSpec L)).1) :: _
  rw [show orderOfLabel headDescSpec L = (List.finRange 10).map (fun i => descAt headDescSpec (L.symm i)) from rfl]
  rw [hext]
  dsimp only
  congr 1

/-! ## Section 3: Exact Finset-Card Bridge for `kDiagHeadM1Aux` -/

private noncomputable def headDiagOfExt (L : Fin 10 ≃ Fin 10) : HeadDiagAcc :=
  kRecordHeadIvs ((lcd .mode1 headFence L).chains.map fun c => (c.botRank, c.topRank)) HeadDiagAcc.zero

private theorem replicate_zero_getD : ∀ (m k : ℕ), (List.replicate m 0).getD k 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, k + 1 => replicate_zero_getD m k

private theorem headDiagOfExt_fields (L : Fin 10 ≃ Fin 10) :
    (headDiagOfExt L).totalExts = 1 ∧
    (∀ k < 23, (headDiagOfExt L).offHist.getD k 0 = if headOffCenterCount (lcd .mode1 headFence L) = k then 1 else 0) ∧
    (∀ k < 27, (headDiagOfExt L).chainHist.getD k 0 = if (lcd .mode1 headFence L).chains.length = k then 1 else 0) ∧
    (headDiagOfExt L).first18 = if headFirstOffIs18 (lcd .mode1 headFence L) then 1 else 0 := by
  unfold headDiagOfExt kRecordHeadIvs
  rw [kAnalyzeHeadIvs_cd]
  dsimp only [HeadDiagAcc.zero]
  have hbump : ∀ (m i k : ℕ), k < m →
      (kBumpAt i (List.replicate m 0)).getD k 0 = if i = k then 1 else 0 := by
    intro m; induction m with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro i k hk
      cases i with
      | zero =>
        cases k with
        | zero => rfl
        | succ k' =>
          change (List.replicate m 0).getD k' 0 = if 0 = k' + 1 then 1 else 0
          rw [replicate_zero_getD]; simp
      | succ i' =>
        cases k with
        | zero => rfl
        | succ k' =>
          change (kBumpAt i' (List.replicate m 0)).getD k' 0 = if i' + 1 = k' + 1 then 1 else 0
          rw [ih i' k' (by omega)]; simp
  refine ⟨rfl, fun k hk => hbump 23 _ k hk, fun k hk => hbump 27 _ k hk, ?_⟩
  cases headFirstOffIs18 (lcd .mode1 headFence L) <;> rfl

private theorem headDiagAcc_add_getD_off (a b : HeadDiagAcc)
    (ha : a.offHist.length = 23) (hb : b.offHist.length = 23) (k : ℕ) (hk : k < 23) :
    (HeadDiagAcc.add a b).offHist.getD k 0 = a.offHist.getD k 0 + b.offHist.getD k 0 := by
  have hgen : ∀ (xs ys : List ℕ) (j : ℕ), j < xs.length → j < ys.length →
      (kAddList xs ys).getD j 0 = xs.getD j 0 + ys.getD j 0 := by
    intro xs; induction xs with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
      intro ys j hx hy
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        cases j with
        | zero => rfl
        | succ j' => exact ih ys j' (by simpa using hx) (by simpa using hy)
  exact hgen a.offHist b.offHist k (by omega) (by omega)

private theorem headDiagAcc_add_getD_chain (a b : HeadDiagAcc)
    (ha : a.chainHist.length = 27) (hb : b.chainHist.length = 27) (k : ℕ) (hk : k < 27) :
    (HeadDiagAcc.add a b).chainHist.getD k 0 = a.chainHist.getD k 0 + b.chainHist.getD k 0 := by
  have hgen : ∀ (xs ys : List ℕ) (j : ℕ), j < xs.length → j < ys.length →
      (kAddList xs ys).getD j 0 = xs.getD j 0 + ys.getD j 0 := by
    intro xs; induction xs with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
      intro ys j hx hy
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        cases j with
        | zero => rfl
        | succ j' => exact ih ys j' (by simpa using hx) (by simpa using hy)
  exact hgen a.chainHist b.chainHist k (by omega) (by omega)

private def HeadPrefixMatches (L : Fin 10 ≃ Fin 10) (k : ℕ) (revPref : List ElemDesc) : Prop :=
  revPref.reverse = ((List.finRange 10).take k).map (fun i => descAt headDescSpec (L.symm i))

private instance (L : Fin 10 ≃ Fin 10) (k : ℕ) (revPref : List ElemDesc) :
    Decidable (HeadPrefixMatches L k revPref) :=
  inferInstanceAs (Decidable (_ = _))

private def HeadValidPrefix (k : ℕ) (I : OrderIdeal headFence) (prefUsedVal : ℕ)
    (revPref : List ElemDesc) : Prop :=
  I.rank = k ∧ revPref.length = k ∧
  (∃ L : Fin 10 ≃ Fin 10, IsLinearExtension headFence L ∧ HeadPrefixMatches L k revPref ∧
    prefMask L k = idealMask I ∧ prefUsed L k = prefUsedVal) ∧
  (∀ L : Fin 10 ≃ Fin 10, IsLinearExtension headFence L → HeadPrefixMatches L k revPref →
    prefMask L k = idealMask I ∧ prefUsed L k = prefUsedVal)

private theorem headDescAt_injective : Function.Injective (descAt headDescSpec) := by
  intro a b h
  have hpow : 2 ^ a.val = 2 ^ b.val := by
    have := congrArg Prod.fst h
    simpa [descAt, headDescSpec.pow_eq] using this
  exact Fin.ext (Nat.pow_right_injective (by omega : 1 < 2) hpow)

private theorem headPrefixMatches_cons_iff (L : Fin 10 ≃ Fin 10) (k : ℕ) (hk : k < 10)
    (e : Fin 10) (revPref : List ElemDesc) :
    HeadPrefixMatches L (k + 1) (descAt headDescSpec e :: revPref) ↔
      HeadPrefixMatches L k revPref ∧ L.symm ⟨k, hk⟩ = e := by
  unfold HeadPrefixMatches
  have htake : (List.finRange 10).take (k + 1) = (List.finRange 10).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    simp [List.getElem_finRange]
  rw [List.reverse_cons, htake, List.map_append, List.map_singleton]
  constructor
  · intro h
    have hrev := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq,
      List.reverse_inj] at hrev
    exact ⟨hrev.2, (headDescAt_injective hrev.1).symm⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

private theorem headFence_extend_step (L0 : Fin 10 ≃ Fin 10) (hL0 : IsLinearExtension headFence L0)
    (k : ℕ) (hk_lt : k < 10) (e : Fin 10) (revPref : List ElemDesc)
    (hpm0 : HeadPrefixMatches L0 k revPref)
    (hL0e_ge : k ≤ (L0 e).val)
    (hlo : ∀ u : Fin 10, headFence.lt u e → (L0 u).val < k) :
    ∃ L1 : Fin 10 ≃ Fin 10,
      IsLinearExtension headFence L1 ∧
      HeadPrefixMatches L1 (k + 1) (descAt headDescSpec e :: revPref) := by
  let p := (L0 e).val
  have hp_lt : p < 10 := (L0 e).isLt
  have hp_ge : k ≤ p := hL0e_ge
  let fwd : Fin 10 → Fin 10 := fun i =>
    if i.val < k then i
    else if i.val = p then ⟨k, hk_lt⟩
    else if h : i.val < p then ⟨i.val + 1, by omega⟩
    else i
  let bwd : Fin 10 → Fin 10 := fun j =>
    if j.val < k then j
    else if j.val = k then ⟨p, hp_lt⟩
    else if j.val ≤ p then ⟨j.val - 1, by omega⟩
    else j
  have hfwd_val : ∀ i : Fin 10, (fwd i).val =
      if i.val < k then i.val
      else if i.val = p then k
      else if i.val < p then i.val + 1
      else i.val := by
    intro i; dsimp only [fwd]
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val = p
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : i.val < p <;> simp only [h3, ↓reduceIte, ↓reduceDIte]
  have hbwd_val : ∀ j : Fin 10, (bwd j).val =
      if j.val < k then j.val
      else if j.val = k then p
      else if j.val ≤ p then j.val - 1
      else j.val := by
    intro j; dsimp only [bwd]
    by_cases h1 : j.val < k
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.val = k
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.val ≤ p <;> simp only [h3, ↓reduceIte]
  let σ : Fin 10 ≃ Fin 10 :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun i => Fin.ext (by rw [hbwd_val, hfwd_val]; split_ifs <;> omega)
      right_inv := fun j => Fin.ext (by rw [hfwd_val, hbwd_val]; split_ifs <;> omega) }
  let L1 : Fin 10 ≃ Fin 10 := L0.trans σ
  have hL1 : IsLinearExtension headFence L1 := by
    intro x y hxy
    have h0le : (L0 x).val ≤ (L0 y).val := Fin.le_def.mp (hL0 x y hxy)
    by_cases hye : y = e
    · subst hye
      by_cases hxe : x = y
      · subst hxe; exact le_refl _
      · have hxlt : (L0 x).val < k :=
          hlo x ⟨hxy, fun hyx => hxe (headFence.le_antisymm hxy hyx)⟩
        rw [Fin.le_def]
        change (fwd (L0 x)).val ≤ (fwd (L0 y)).val
        rw [hfwd_val, hfwd_val]
        have hp_eq : (L0 y).val = p := rfl
        split_ifs <;> omega
    · have hne : (L0 y).val ≠ p := fun h => hye (L0.injective (Fin.ext h))
      rw [Fin.le_def]
      change (fwd (L0 x)).val ≤ (fwd (L0 y)).val
      rw [hfwd_val, hfwd_val]
      split_ifs <;> omega
  have hL1_pm : HeadPrefixMatches L1 (k + 1) (descAt headDescSpec e :: revPref) := by
    rw [headPrefixMatches_cons_iff L1 k hk_lt e revPref]
    refine ⟨?_, ?_⟩
    · rw [HeadPrefixMatches, hpm0]
      apply List.map_congr_left
      intro i hi
      have hilt : i.val < k := by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hi
        have hidx' : idx < k := by
          rw [List.length_take] at hidx; simp at hidx; omega
        rw [List.getElem_take, List.getElem_finRange] at hget
        rw [← hget]; exact hidx'
      have hsym : L1.symm i = L0.symm i := by
        simp only [L1, Equiv.symm_trans_apply, σ, Equiv.coe_fn_symm_mk, bwd, hilt, ↓reduceIte]
      rw [hsym]
    · apply L1.injective
      simp only [Equiv.apply_symm_apply, L1, Equiv.trans_apply, σ, Equiv.coe_fn_mk]
      apply Fin.ext
      dsimp only
      rw [hfwd_val]
      have hp_eq : (L0 e).val = p := rfl
      split_ifs <;> omega
  exact ⟨L1, hL1, hL1_pm⟩

private theorem headDiagAux_eq_finset_sums :
    ∀ (rem k : ℕ), k + rem = 10 →
      ∀ (I : OrderIdeal headFence) (pu : ℕ) (revPref : List ElemDesc),
        HeadValidPrefix k I pu revPref →
        let acc := kDiagHeadM1Aux rem (idealMask I) pu revPref HeadDiagAcc.zero
        let S := Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
          HeadPrefixMatches L.1 k revPref
        acc.totalExts = S.card ∧
        (∀ j < 23, acc.offHist.getD j 0 =
          (S.filter fun L => headOffCenterCount (lcd .mode1 headFence L.1) = j).card) ∧
        (∀ j < 27, acc.chainHist.getD j 0 =
          (S.filter fun L => (lcd .mode1 headFence L.1).chains.length = j).card) ∧
        acc.first18 = (S.filter fun L => headFirstOffIs18 (lcd .mode1 headFence L.1) = true).card := by
  intro rem
  induction rem with
  | zero =>
    intro k hk I pu revPref hvp
    have hk10 : k = 10 := by omega
    subst hk10
    rcases hvp with ⟨_, _, ⟨L0, hL0, hpm0, _, hpu0⟩, hall⟩
    have huniq : ∀ L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L },
        HeadPrefixMatches L.1 10 revPref ↔ L = ⟨L0, hL0⟩ := by
      intro L
      constructor
      · intro hpm
        apply Subtype.ext
        have hmap : ((List.finRange 10).map fun i => descAt headDescSpec (L.1.symm i)) =
            ((List.finRange 10).map fun i => descAt headDescSpec (L0.symm i)) := by
          have h1 := hpm; have h2 := hpm0
          simp only [HeadPrefixMatches, List.take_of_length_le (by simp : (List.finRange 10).length ≤ 10)] at h1 h2
          exact h1.symm.trans h2
        apply Equiv.symm_bijective.injective
        ext i
        have hi : i.val < (List.finRange 10).length := by simp
        have hget := congrArg (fun l => l[i.val]?) hmap
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_finRange,
          Option.map_some, Option.some.injEq] at hget
        exact congrArg Fin.val (headDescAt_injective hget)
      · rintro rfl; exact hpm0
    have hS : (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
        HeadPrefixMatches L.1 10 revPref) = {⟨L0, hL0⟩} := by
      ext L; simp [huniq]
    have hrev_eq : revPref.reverse = orderOfLabel headDescSpec L0 := by
      simpa [HeadPrefixMatches, orderOfLabel, List.take_of_length_le (by simp : (List.finRange 10).length ≤ 10)] using hpm0
    have hacc_eq : kDiagHeadM1Aux 0 (idealMask I) pu revPref HeadDiagAcc.zero = headDiagOfExt L0 := by
      unfold kDiagHeadM1Aux headDiagOfExt
      rw [hrev_eq, ← hpu0, kHeadFullLCDM1_eq_lcd L0 hL0]
    dsimp only
    rw [hacc_eq, hS]
    have hf := headDiagOfExt_fields L0
    refine ⟨by simp [hf.1], ?_, ?_, ?_⟩
    · intro j hj
      rw [hf.2.1 j hj]
      by_cases h : headOffCenterCount (lcd .mode1 headFence L0) = j
      · have hfeq : ({⟨L0, hL0⟩} : Finset { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L }).filter
            (fun L => headOffCenterCount (lcd .mode1 headFence L.1) = j) = {⟨L0, hL0⟩} := by
          ext x; simp; rintro rfl; exact h
        rw [hfeq]; simp [h]
      · have hfeq : ({⟨L0, hL0⟩} : Finset { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L }).filter
            (fun L => headOffCenterCount (lcd .mode1 headFence L.1) = j) = ∅ := by
          ext x; simp; rintro rfl; exact h
        rw [hfeq]; simp [h]
    · intro j hj
      rw [hf.2.2.1 j hj]
      by_cases h : (lcd .mode1 headFence L0).chains.length = j
      · have hfeq : ({⟨L0, hL0⟩} : Finset { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L }).filter
            (fun L => (lcd .mode1 headFence L.1).chains.length = j) = {⟨L0, hL0⟩} := by
          ext x; simp; rintro rfl; exact h
        rw [hfeq]; simp [h]
      · have hfeq : ({⟨L0, hL0⟩} : Finset { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L }).filter
            (fun L => (lcd .mode1 headFence L.1).chains.length = j) = ∅ := by
          ext x; simp; rintro rfl; exact h
        rw [hfeq]; simp [h]
    · rw [hf.2.2.2]
      by_cases h : headFirstOffIs18 (lcd .mode1 headFence L0) = true
      · have hfeq : ({⟨L0, hL0⟩} : Finset { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L }).filter
            (fun L => headFirstOffIs18 (lcd .mode1 headFence L.1) = true) = {⟨L0, hL0⟩} := by
          ext x; simp; rintro rfl; exact h
        rw [hfeq]; simp [h]
      · have hfeq : ({⟨L0, hL0⟩} : Finset { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L }).filter
            (fun L => headFirstOffIs18 (lcd .mode1 headFence L.1) = true) = ∅ := by
          ext x; simp; rintro rfl; exact Bool.eq_false_iff.mpr h
        rw [hfeq]; simp [h]
  | succ r ih =>
    intro k hk I pu revPref hvp
    have hk_lt : k < 10 := by omega
    rw [kDiagHeadM1_unfold]
    have hdescs : headDescs = (List.finRange 10).map (descAt headDescSpec) := by
      refine List.ext_getElem (by simp [headDescSpec.len_eq]) fun i hi1 hi2 => ?_
      simp [descAt]
    -- Sum of HeadDiagAcc over a list of branches
    have hfold_fields : ∀ (l : List (Fin 10)) (init : HeadDiagAcc),
        init.offHist.length = 23 → init.chainHist.length = 27 →
        let res := l.foldl (fun a e => HeadDiagAcc.add a (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e))) init
        res.totalExts = init.totalExts + (l.map fun e => (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e)).totalExts).sum ∧
        (∀ j < 23, res.offHist.getD j 0 = init.offHist.getD j 0 + (l.map fun e => (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e)).offHist.getD j 0).sum) ∧
        (∀ j < 27, res.chainHist.getD j 0 = init.chainHist.getD j 0 + (l.map fun e => (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e)).chainHist.getD j 0).sum) ∧
        res.first18 = init.first18 + (l.map fun e => (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e)).first18).sum := by
      intro l
      induction l with
      | nil => intro init _ _; simp
      | cons e rest ihl =>
        intro init hio hic
        have hbr_lens : (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e)).offHist.length = 23 ∧
            (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e)).chainHist.length = 27 := by
          unfold kDiagBranch
          cases canAddDesc (idealMask I) (descAt headDescSpec e)
          · exact ⟨rfl, rfl⟩
          · exact kDiagHeadM1Aux_lens _ _ _ _ HeadDiagAcc.zero rfl rfl
        have hadd_lens : (HeadDiagAcc.add init (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e))).offHist.length = 23 ∧
            (HeadDiagAcc.add init (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e))).chainHist.length = 27 := by
          have hadd_len : ∀ a b : List ℕ, a.length = b.length → (kAddList a b).length = a.length := by
            intro a; induction a with
            | nil => intro b h; cases b <;> simp [kAddList] at h ⊢
            | cons x xs iha => intro b h; cases b with | nil => simp at h | cons y ys => simp [kAddList, iha ys (by simpa using h)]
          exact ⟨by simp only [HeadDiagAcc.add]; rw [hadd_len _ _ (hio.trans hbr_lens.1.symm)]; exact hio,
                 by simp only [HeadDiagAcc.add]; rw [hadd_len _ _ (hic.trans hbr_lens.2.symm)]; exact hic⟩
        have hrest := ihl _ hadd_lens.1 hadd_lens.2
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        refine ⟨by rw [hrest.1]; simp [HeadDiagAcc.add]; omega,
          fun j hj => by rw [hrest.2.1 j hj, headDiagAcc_add_getD_off _ _ hio hbr_lens.1 j hj]; omega,
          fun j hj => by rw [hrest.2.2.1 j hj, headDiagAcc_add_getD_chain _ _ hic hbr_lens.2 j hj]; omega,
          by rw [hrest.2.2.2]; simp [HeadDiagAcc.add]; omega⟩
    have hfold_map : headDescs.foldl (fun a d => HeadDiagAcc.add a (kDiagBranch r (idealMask I) pu revPref d)) HeadDiagAcc.zero =
        (List.finRange 10).foldl (fun a e => HeadDiagAcc.add a (kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e))) HeadDiagAcc.zero := by
      conv_lhs => rw [hdescs]
      rw [List.foldl_map]
    -- Per-branch correspondence with S_e
    set S := Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
      HeadPrefixMatches L.1 k revPref
    set Se : Fin 10 → Finset { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } :=
      fun e => Finset.univ.filter fun L => HeadPrefixMatches L.1 (k + 1) (descAt headDescSpec e :: revPref)
    have hbranch : ∀ e : Fin 10,
        let b := kDiagBranch r (idealMask I) pu revPref (descAt headDescSpec e)
        b.totalExts = (Se e).card ∧
        (∀ j < 23, b.offHist.getD j 0 = (Se e |>.filter fun L => headOffCenterCount (lcd .mode1 headFence L.1) = j).card) ∧
        (∀ j < 27, b.chainHist.getD j 0 = (Se e |>.filter fun L => (lcd .mode1 headFence L.1).chains.length = j).card) ∧
        b.first18 = (Se e |>.filter fun L => headFirstOffIs18 (lcd .mode1 headFence L.1) = true).card := by
      intro e
      have hcan_iff : canAddDesc (idealMask I) (descAt headDescSpec e) = true ↔
          (e ∉ I ∧ ∀ u : Fin 10, headFence.lt u e → u ∈ I) := by
        unfold descAt
        rw [headDescSpec.canAdd_iff I e]
        constructor
        · rintro ⟨hnot, J, _, hJcar⟩
          refine ⟨hnot, fun u hu => ?_⟩
          have huJ : u ∈ J.carrier := J.isLower (by rw [hJcar]; exact Finset.mem_insert_self e I.carrier) hu.1
          rw [hJcar, Finset.mem_insert] at huJ
          rcases huJ with rfl | huI
          · exact absurd (headFence.le_refl _) hu.2
          · exact huI
        · rintro ⟨hnot, hlo⟩
          let J : OrderIdeal headFence :=
            { carrier := insert e I.carrier
              isLower := fun x y hy hxy => by
                rw [Finset.mem_insert] at hy ⊢
                rcases hy with hye | hy
                · rw [hye] at hxy
                  by_cases hxe : x = e
                  · exact Or.inl hxe
                  · exact Or.inr (hlo x ⟨hxy, fun hyx => hxe (headFence.le_antisymm hxy hyx)⟩)
                · exact Or.inr (I.isLower hy hxy) }
          refine ⟨hnot, J, ⟨?_, ?_⟩, rfl⟩
          · intro x hx; exact Finset.mem_insert_of_mem hx
          · unfold OrderIdeal.rank; change (insert e I.carrier).card = I.carrier.card + 1
            rw [Finset.card_insert_of_notMem hnot]
      cases hcan : canAddDesc (idealMask I) (descAt headDescSpec e)
      · have hSe_empty : Se e = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ⟨L, hL⟩ hmem
          rw [Finset.mem_filter] at hmem
          have ⟨hpm, heq⟩ := (headPrefixMatches_cons_iff L k hk_lt e revPref).mp hmem.2
          have ⟨hpmask, _⟩ := hvp.2.2.2 L hL hpm
          have hI_eq : I.carrier = Finset.univ.filter (fun x : Fin 10 => (L x).val < k) :=
            finsetMask_injective hpmask.symm
          have hcan_true : canAddDesc (idealMask I) (descAt headDescSpec e) = true := by
            rw [hcan_iff]
            refine ⟨?_, ?_⟩
            · rw [← OrderIdeal.mem_carrier, hI_eq, Finset.mem_filter]
              rw [← heq]; simp
            · intro u hu
              rw [← OrderIdeal.mem_carrier, hI_eq, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have hle : L u ≤ L e := hL u e hu.1
              have hne : L u ≠ L e := fun h => hu.2 (by rw [L.injective h]; exact headFence.le_refl _)
              have hlt : L u < L e := lt_of_le_of_ne hle hne
              rw [← heq, Equiv.apply_symm_apply] at hlt
              exact hlt
          rw [hcan_true] at hcan; exact Bool.noConfusion hcan
        dsimp only
        simp only [kDiagBranch, hcan, Bool.false_eq_true, ↓reduceIte, hSe_empty, HeadDiagAcc.zero,
          Finset.filter_empty, Finset.card_empty]
        refine ⟨trivial, fun j _ => replicate_zero_getD 23 j, fun j _ => replicate_zero_getD 27 j, trivial⟩
      · have ⟨hnot, hlo⟩ := hcan_iff.mp hcan
        let J : OrderIdeal headFence :=
          { carrier := insert e I.carrier
            isLower := fun x y hy hxy => by
              rw [Finset.mem_insert] at hy ⊢
              rcases hy with hye | hy
              · rw [hye] at hxy
                by_cases hxe : x = e
                · exact Or.inl hxe
                · exact Or.inr (hlo x ⟨hxy, fun hyx => hxe (headFence.le_antisymm hxy hyx)⟩)
              · exact Or.inr (I.isLower hy hxy) }
        have hJmask : idealMask J = idealMask I + (descAt headDescSpec e).1 := by
          simp only [descAt, headDescSpec.pow_eq]
          exact idealMask_insert (P := headFence) (I := I) (J := J) (e := e) hnot rfl
        have hJrank : J.rank = k + 1 := by
          unfold OrderIdeal.rank
          change (insert e I.carrier).card = k + 1
          rw [Finset.card_insert_of_notMem hnot]
          change I.rank + 1 = k + 1
          rw [hvp.1]
        have hstep_all : ∀ L : Fin 10 ≃ Fin 10, IsLinearExtension headFence L →
            HeadPrefixMatches L (k + 1) (descAt headDescSpec e :: revPref) →
            prefMask L (k + 1) = idealMask J ∧ prefUsed L (k + 1) = pu + Nat.pow 2 (idealMask J) := by
          intro L hL hpm'
          have ⟨hpm, heq⟩ := (headPrefixMatches_cons_iff L k hk_lt e revPref).mp hpm'
          have ⟨hpmask, hpu⟩ := hvp.2.2.2 L hL hpm
          have hm' : prefMask L (k + 1) = idealMask J := by
            have h1 : prefMask L (k + 1) = prefMask L k + 2 ^ (L.symm ⟨k, hk_lt⟩).val := by
              unfold prefMask finsetMask
              have hsp : (Finset.univ.filter fun x : Fin 10 => (L x).val < k + 1) =
                  insert (L.symm ⟨k, hk_lt⟩) (Finset.univ.filter fun x : Fin 10 => (L x).val < k) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro hlt; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
                  · exact Or.inr h
                  · exact Or.inl (L.injective (by simp [Fin.ext_iff, h]))
                · rintro (rfl | h)
                  · simp
                  · omega
              rw [hsp, Finset.sum_insert (by simp), Nat.add_comm]
            rw [h1, hpmask, heq, hJmask]
            simp only [descAt, headDescSpec.pow_eq]
          have hu' : prefUsed L (k + 1) = pu + Nat.pow 2 (idealMask J) := by
            have hsum : prefUsed L (k + 1) = prefUsed L k + 2 ^ prefMask L (k + 1) :=
              Finset.sum_range_succ (fun j => 2 ^ prefMask L j) (k + 1)
            rw [hsum, hpu, hm']; rfl
          exact ⟨hm', hu'⟩
        have hne : (Se e).Nonempty := by
          rcases hvp.2.2.1 with ⟨L0, hL0, hpm0, hpmask0, _⟩
          have hI_eq : I.carrier = Finset.univ.filter (fun x : Fin 10 => (L0 x).val < k) :=
            finsetMask_injective hpmask0.symm
          have hL0e_ge : k ≤ (L0 e).val := by
            by_contra hlt
            have : e ∈ I.carrier := by rw [hI_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
            exact hnot this
          have hlo' : ∀ u : Fin 10, headFence.lt u e → (L0 u).val < k := by
            intro u hu
            have huI : u ∈ I.carrier := hlo u hu
            rw [hI_eq, Finset.mem_filter] at huI
            exact huI.2
          obtain ⟨L1, hL1, hL1_pm⟩ := headFence_extend_step L0 hL0 k hk_lt e revPref hpm0 hL0e_ge hlo'
          exact ⟨⟨L1, hL1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL1_pm⟩⟩
        obtain ⟨⟨L1, hL1⟩, hL1_mem⟩ := hne
        have hL1_pm := (Finset.mem_filter.mp hL1_mem).2
        have hL1_st := hstep_all L1 hL1 hL1_pm
        have hvpJ : HeadValidPrefix (k + 1) J (pu + Nat.pow 2 (idealMask J)) (descAt headDescSpec e :: revPref) :=
          ⟨hJrank, by simp [hvp.2.1], ⟨L1, hL1, hL1_pm, hL1_st.1, hL1_st.2⟩, hstep_all⟩
        have hrec := ih (k + 1) (by omega) J (pu + Nat.pow 2 (idealMask J)) (descAt headDescSpec e :: revPref) hvpJ
        dsimp only at hrec ⊢
        simp only [kDiagBranch, hcan, ↓reduceIte, ← hJmask]
        exact hrec
    -- Partition `S` into disjoint `Se e` across `e : Fin 10`
    have hS_part : S = Finset.univ.biUnion Se := by
      ext ⟨L, hL⟩
      simp only [S, Se, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hpm
        exact ⟨L.symm ⟨k, hk_lt⟩, (headPrefixMatches_cons_iff L k hk_lt _ revPref).mpr ⟨hpm, rfl⟩⟩
      · rintro ⟨e, hpm'⟩
        exact ((headPrefixMatches_cons_iff L k hk_lt e revPref).mp hpm').1
    have hSe_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 10))) Se := by
      intro e1 _ e2 _ hne
      show Disjoint (Se e1) (Se e2)
      rw [Finset.disjoint_left]
      intro ⟨L, hL⟩ h1 h2
      have he1 := ((headPrefixMatches_cons_iff L k hk_lt e1 revPref).mp (Finset.mem_filter.mp h1).2).2
      have he2 := ((headPrefixMatches_cons_iff L k hk_lt e2 revPref).mp (Finset.mem_filter.mp h2).2).2
      exact hne (he1.symm.trans he2)
    have hsum_fin : ∀ f : Fin 10 → ℕ, ((List.finRange 10).map f).sum = ∑ e : Fin 10, f e := by
      intro f
      rw [← List.sum_toFinset f (List.nodup_finRange 10)]
      congr 1
    have hf := hfold_fields (List.finRange 10) HeadDiagAcc.zero rfl rfl
    dsimp only at hf ⊢
    rw [hfold_map]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf.1, show HeadDiagAcc.zero.totalExts = 0 from rfl, Nat.zero_add, hsum_fin,
        hS_part, Finset.card_biUnion hSe_disj]
      exact Finset.sum_congr rfl fun e _ => (hbranch e).1
    · intro j hj
      rw [hf.2.1 j hj, show HeadDiagAcc.zero.offHist.getD j 0 = 0 from replicate_zero_getD 23 j,
        Nat.zero_add, hsum_fin, hS_part, Finset.filter_biUnion, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun e _ => (hbranch e).2.1 j hj
      · intro e1 h1 e2 h2 hne
        exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hSe_disj h1 h2 hne))
    · intro j hj
      rw [hf.2.2.1 j hj, show HeadDiagAcc.zero.chainHist.getD j 0 = 0 from replicate_zero_getD 27 j,
        Nat.zero_add, hsum_fin, hS_part, Finset.filter_biUnion, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun e _ => (hbranch e).2.2.1 j hj
      · intro e1 h1 e2 h2 hne
        exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hSe_disj h1 h2 hne))
    · rw [hf.2.2.2, show HeadDiagAcc.zero.first18 = 0 from rfl, Nat.zero_add, hsum_fin,
        hS_part, Finset.filter_biUnion, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun e _ => (hbranch e).2.2.2
      · intro e1 h1 e2 h2 hne
        exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hSe_disj h1 h2 hne))

/-! ## Section 4: Main Proposition 8(3) Diagnostic Theorems -/

private theorem headValidPrefix_nil : HeadValidPrefix 0 (OrderIdeal.bot headFence) 1 [] := by
  refine ⟨OrderIdeal.rank_bot headFence, rfl, ?_, ?_⟩
  · refine ⟨headFirstExt, headFirstExt_isLinearExtension, rfl, ?_, ?_⟩
    · simp [prefMask, finsetMask, idealMask_bot]
    · simp [prefUsed, prefMask, finsetMask]
  · intro L _ _
    exact ⟨by simp [prefMask, finsetMask, idealMask_bot], by simp [prefUsed, prefMask, finsetMask]⟩

/-- **Proposition 8(3) (Pure Kernel):** Complete exact Mode-1 diagnostic distributions across all
`16,451` linear extensions of `headFence = F(2, 1, 1, 1, 1, 1, 2)`:
- exact off-center chain count histogram (`2:22, ..., 13:2049, ..., 22:1`),
- exact chain-count histogram (`19:1098, ..., 26:6`), and
- exact `7,484` linear extensions whose first off-center chain has rank span `(1, 8)`. -/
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
      headFirstOffIs18 (lcd .mode1 headFence L.1) = true).card = 7484 := by
  have h := headDiagAux_eq_finset_sums 10 0 (by omega) (OrderIdeal.bot headFence) 1 [] headValidPrefix_nil
  dsimp only at h
  rw [idealMask_bot, headDiagAll] at h
  have hS : (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
      HeadPrefixMatches L.1 0 []) = Finset.univ := by
    ext L; simp [HeadPrefixMatches]
  rw [hS] at h
  exact ⟨fun j hj => (h.2.1 j hj).symm, fun j hj => (h.2.2.1 j hj).symm, h.2.2.2.symm⟩

/-- **Corollary of Proposition 8(3) (Open Question 3 Lower Bound, Pure Kernel):**
Every linear extension of `headFence = F(2, 1, 1, 1, 1, 1, 2)` leaves at least `2` chains off center
under Mode 1, and at least `22` linear extensions attain the minimum of `2` off-center chains. -/
theorem headFence_mode1_at_least_two_off_center :
    (∀ L : Fin 10 ≃ Fin 10, IsLinearExtension headFence L →
      2 ≤ headOffCenterCount (lcd .mode1 headFence L)) ∧
    (Finset.univ.filter fun L : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L } =>
      headOffCenterCount (lcd .mode1 headFence L.1) = 2).card = 22 := by
  have hd := headFence_mode1_diagnostics.1
  refine ⟨?_, ?_⟩
  · intro L hL
    by_contra hlt
    have hcases : headOffCenterCount (lcd .mode1 headFence L) = 0 ∨
        headOffCenterCount (lcd .mode1 headFence L) = 1 := by omega
    rcases hcases with h0 | h1
    · have hc0 := hd 0 (by omega)
      have hmem : (⟨L, hL⟩ : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L }) ∈
          Finset.univ.filter (fun L => headOffCenterCount (lcd .mode1 headFence L.1) = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      change _ = 0 at hc0; omega
    · have hc1 := hd 1 (by omega)
      have hmem : (⟨L, hL⟩ : { L : Fin 10 ≃ Fin 10 // IsLinearExtension headFence L }) ∈
          Finset.univ.filter (fun L => headOffCenterCount (lcd .mode1 headFence L.1) = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      change _ = 0 at hc1; omega
  · have h2 := hd 2 (by omega)
    change _ = 22 at h2
    exact h2

end FenceLexCounterexample
