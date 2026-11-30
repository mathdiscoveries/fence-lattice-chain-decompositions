module

public import FenceLexCounterexample.MaxLeanBridge
public import FenceLexCounterexample.MaxLeanChunks.Interlacing

/-!
# Worked Hand Examples and Theorem 1.2 Interlacing Through `n = 11`

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Pure-kernel Lean 4 formalization of:
1. Section 2 worked hand example `F(1, 1, 1)`: exact ideal count (`8`), symmetric rank sequence
   `[1, 2, 2, 2, 1]`, exact linear-extension count (`5`), exact Mode-1 SCD count (`2`), and exact
   Mode-2 SCD count (`4`).
2. Section 2 Elizalde–Sagan worked example `F(2, 4, 1)`: linear-extension validity of
   `x_7, x_8, x_6, x_5, x_4, x_1, x_2, x_3`, order-ideal validity of `{x_1, x_6, x_7, x_8}`,
   and exact increasing label sequence `incLabelSeq`.
3. Section 3.1 / `recompute.out` worked Mode-1 linear extensions `L_first` (`19` chains, `4`
   off-center) and `L_best` (`19` chains, `2` off-center: chains `1..16` centered, chain `17`
   span `(4, 5)`, chain `18` span `(5, 6)`) of `headFence = F(2, 1, 1, 1, 1, 1, 2)`.
4. Oğuz–Ravichandran Theorem 1.2 rank-interlacing verification across all `1,023` compositions
   with `2 ≤ n ≤ 11` (`1 ≤ α.sum ≤ 10`).
-/

@[expose] public section

namespace FenceLexCounterexample

open HeadKernel MaxLeanKernel

/-! ## Section 1: Worked Hand Example `F(1, 1, 1)` -/

/-- The 4-element fence composition `α = (1, 1, 1)` (`x_1 < x_2 > x_3 < x_4`). -/
def f111Alpha : List ℕ := [1, 1, 1]

/-- The 4-element fence poset `F(1, 1, 1)`. -/
abbrev f111Fence : FinPoset (Fin 4) := fencePoset f111Alpha

/-- `L(F(1, 1, 1))` has exactly `8` order ideals. -/
theorem card_orderIdeal_f111 : Fintype.card (OrderIdeal f111Fence) = 8 :=
  (card_orderIdeal_eq_kGenIdeals f111Alpha).trans (by decide +kernel)

/-- Exact rank sequence `[1, 2, 2, 2, 1]` of `L(F(1, 1, 1))`. -/
theorem rankCount_f111 (r : ℕ) (hr : r ≤ 4) :
    rankCount f111Fence r = ([1, 2, 2, 2, 1] : List ℕ).getD r 0 := by
  change rankCount (fencePoset f111Alpha) r = _
  rw [rankCount_eq_kRankSeq f111Alpha r hr]
  have hseq : kRankSeq f111Alpha = [1, 2, 2, 2, 1] := by decide +kernel
  have hlt : r < ([1, 2, 2, 2, 1] : List ℕ).length := by simp; omega
  simp only [hseq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

/-- `L(F(1, 1, 1))` has symmetric ranks. -/
theorem hasSymmetricRanks_f111 : HasSymmetricRanks f111Fence := by
  have h := kCheckInterlacing_sound f111Alpha (by decide +kernel)
  have hg : kTheorem12Goal f111Alpha = .scd := by decide
  rw [hg] at h
  exact h

private def f111DPTable : List (ℕ × ℕ) :=
  [(0, 1), (1, 1), (4, 1), (5, 2), (12, 1), (7, 2), (13, 3), (15, 5)]

/-- `F(1, 1, 1)` has exactly `5` linear extensions. -/
theorem card_linearExtension_f111 :
    Fintype.card { L : Fin 4 ≃ Fin 4 // IsLinearExtension f111Fence L } = 5 :=
  card_linearExtension_of_dp f111Alpha f111DPTable 5 (by decide +kernel)

/-- Exactly `2` of the `5` linear extensions of `F(1, 1, 1)` yield a Mode-1 SCD. -/
theorem card_mode1_scd_f111 :
    (by
      classical
      exact Fintype.card { L : Fin 4 ≃ Fin 4 //
        IsLinearExtension f111Fence L ∧ IsSCD (lcd .mode1 f111Fence L) }) = 2 := by
  have h := card_goodLinExt_eq_kCountGood f111Alpha .mode1 .scd
  have hval : kCountGoodAux true false 4 .scd (kFenceDescs f111Alpha) (kByRank f111Alpha)
      (kGenIdeals f111Alpha).length (2 ^ 3) 4 0 [] = 2 := by
    decide +kernel
  exact h.trans hval

/-- Exactly `4` of the `5` linear extensions of `F(1, 1, 1)` yield a Mode-2 SCD. -/
theorem card_mode2_scd_f111 :
    (by
      classical
      exact Fintype.card { L : Fin 4 ≃ Fin 4 //
        IsLinearExtension f111Fence L ∧ IsSCD (lcd .mode2 f111Fence L) }) = 4 := by
  have h := card_goodLinExt_eq_kCountGood f111Alpha .mode2 .scd
  have hval : kCountGoodAux false false 4 .scd (kFenceDescs f111Alpha) (kByRank f111Alpha)
      (kGenIdeals f111Alpha).length (2 ^ 3) 4 0 [] = 4 := by
    decide +kernel
  exact h.trans hval

/-! ## Section 2: Worked Hand Example `F(2, 4, 1)` (Elizalde–Sagan Section 4.3) -/

/-- The 8-element fence composition `α = (2, 4, 1)`. -/
def f241Alpha : List ℕ := [2, 4, 1]

/-- The 8-element fence poset `F(2, 4, 1)`. -/
abbrev f241Fence : FinPoset (Fin 8) := fencePoset f241Alpha

/-- Elizalde–Sagan Section 4.3 linear extension `(x_7, x_8, x_6, x_5, x_4, x_1, x_2, x_3)`
(0-based inverse list `[6, 7, 5, 4, 3, 0, 1, 2]`). -/
def esExt241 : Fin 8 ≃ Fin 8 :=
  mkEquivFromLists
    [(5 : Fin 8), 6, 7, 4, 3, 2, 0, 1]
    [(6 : Fin 8), 7, 5, 4, 3, 0, 1, 2]
    rfl rfl

/-- `esExt241` is a valid linear extension of `F(2, 4, 1)`. -/
theorem esExt241_isLinearExtension : IsLinearExtension f241Fence esExt241 := by
  intro x y hxy
  have hcheck : (List.finRange 8).all (fun a => (List.finRange 8).all fun b =>
      !fenceLeBool f241Alpha a b || decide (esExt241 a ≤ esExt241 b)) = true := by
    decide +kernel
  have hxy' : fenceLeBool f241Alpha x y = true := (fenceLe_iff_fenceLeBool f241Alpha x y).mp hxy
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcheck x (List.mem_finRange x)) y (List.mem_finRange y)
  simp only [hxy', Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

/-- The example subset `{x_1, x_6, x_7, x_8}` (`{0, 5, 6, 7}`) is a valid order ideal of `F(2, 4, 1)`. -/
def esIdeal241 : OrderIdeal f241Fence where
  carrier := {⟨0, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
  isLower := by
    intro x y hy hxy
    have hcheck : (List.finRange 8).all (fun a => (List.finRange 8).all fun b =>
        !fenceLeBool f241Alpha a b ||
        !decide (b ∈ ({⟨0, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩} : Finset (Fin 8))) ||
        decide (a ∈ ({⟨0, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩} : Finset (Fin 8)))) = true := by
      decide +kernel
    have hxy' : fenceLeBool f241Alpha x y = true := (fenceLe_iff_fenceLeBool f241Alpha x y).mp hxy
    have hy' : decide (y ∈ ({⟨0, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩} : Finset (Fin 8))) = true :=
      decide_eq_true hy
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcheck x (List.mem_finRange x)) y (List.mem_finRange y)
    simp only [hxy', hy', Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    exact h1

private theorem pairwise_lt_eq_of_mem_iff' {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).mp (List.mem_cons_self ..)) List.not_mem_nil
  | a :: as, b :: bs, h1, h2, hmem => by
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | heq | hgt
      · rcases List.mem_cons.mp ((hmem a).mp (List.mem_cons_self ..)) with rfl | ha
        · exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (not_lt.mpr (le_of_lt ((List.pairwise_cons.mp h2).1 a ha)))
      · exact heq
      · rcases List.mem_cons.mp ((hmem b).mpr (List.mem_cons_self ..)) with rfl | hb
        · exact absurd hgt (lt_irrefl _)
        · exact absurd hgt (not_lt.mpr (le_of_lt ((List.pairwise_cons.mp h1).1 b hb)))
    subst hab
    congr 1
    refine pairwise_lt_eq_of_mem_iff' (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 fun x => ?_
    have hxa : x ∈ as → x ≠ a := fun hx h => lt_irrefl a (h ▸ (List.pairwise_cons.mp h1).1 x hx)
    have hxb : x ∈ bs → x ≠ a := fun hx h => lt_irrefl a (h ▸ (List.pairwise_cons.mp h2).1 x hx)
    constructor
    · intro hx
      rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | h'
      · exact absurd rfl (hxa hx)
      · exact h'
    · intro hx
      rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | h'
      · exact absurd rfl (hxb hx)
      · exact h'

/-- Increasing label sequence of `{x_1, x_6, x_7, x_8}` under `esExt241`: 0-based `[0, 1, 2, 5]`
(1-based labels `1, 2, 3, 6`, corresponding to `x_7, x_8, x_6, x_1`). -/
theorem esIdeal241_incLabelSeq :
    incLabelSeq esExt241 esIdeal241.carrier =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩] := by
  unfold incLabelSeq
  have h1 : ((esIdeal241.carrier.image esExt241).sort (· ≤ ·)).Pairwise (· < ·) := by
    have hle := (esIdeal241.carrier.image esExt241).pairwise_sort (· ≤ ·)
    have hne : ((esIdeal241.carrier.image esExt241).sort (· ≤ ·)).Pairwise (· ≠ ·) :=
      (esIdeal241.carrier.image esExt241).sort_nodup (· ≤ ·)
    exact (hle.and hne).imp fun h => lt_of_le_of_ne h.1 h.2
  have h2 : ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩] : List (Fin 8)).Pairwise (· < ·) := by
    decide
  refine pairwise_lt_eq_of_mem_iff' h1 h2 fun x => ?_
  rw [Finset.mem_sort, Finset.mem_image]
  simp only [esIdeal241, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, rfl | rfl | rfl | rfl, rfl⟩ <;> decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨6, by decide⟩, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨⟨7, by decide⟩, Or.inr (Or.inr (Or.inr rfl)), by decide⟩
    · exact ⟨⟨5, by decide⟩, Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨⟨0, by decide⟩, Or.inl rfl, by decide⟩

/-! ## Section 3: Worked Mode-1 Linear Extensions `L_first` and `L_best` of `headFence` -/

/-- `headFirstExt` is a linear extension of `headFence`. -/
theorem headFirstExt_isLinearExtension : IsLinearExtension headFence headFirstExt := by
  intro x y hxy
  have hcheck : (List.finRange 10).all (fun a => (List.finRange 10).all fun b =>
      !fenceLeBool headAlpha a b || decide (headFirstExt a ≤ headFirstExt b)) = true := by
    decide +kernel
  have hxy' : fenceLeBool headAlpha x y = true := (fenceLe_iff_fenceLeBool headAlpha x y).mp hxy
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcheck x (List.mem_finRange x)) y (List.mem_finRange y)
  simp only [hxy', Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

/-- `headBestExt` is a linear extension of `headFence`. -/
theorem headBestExt_isLinearExtension : IsLinearExtension headFence headBestExt := by
  intro x y hxy
  have hcheck : (List.finRange 10).all (fun a => (List.finRange 10).all fun b =>
      !fenceLeBool headAlpha a b || decide (headBestExt a ≤ headBestExt b)) = true := by
    decide +kernel
  have hxy' : fenceLeBool headAlpha x y = true := (fenceLe_iff_fenceLeBool headAlpha x y).mp hxy
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcheck x (List.mem_finRange x)) y (List.mem_finRange y)
  simp only [hxy', Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

private theorem headByRankAll_exact' :
    ∀ r (hr : r < headByRankAll.length) (m : ℕ),
      m ∈ headByRankAll[r]'hr ↔ ∃ I : OrderIdeal headFence, I.rank = r ∧ idealMask I = m := by
  have hsub1 : (List.range 11).all (fun r =>
      (headByRankAll.getD r []).all fun x => ((kByRank headAlpha).getD r []).contains x) = true := by
    decide +kernel
  have hsub2 : (List.range 11).all (fun r =>
      ((kByRank headAlpha).getD r []).all fun x => (headByRankAll.getD r []).contains x) = true := by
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

/-- `headFirstExt` produces `19` Mode-1 chains with `4` off-center chains (`u + v ≠ 10`). -/
theorem headFirstExt_mode1_summary :
    (lcd .mode1 headFence headFirstExt).chains.length = 19 ∧
    ((lcd .mode1 headFence headFirstExt).chains.filter fun c =>
      decide (c.botRank + c.topRank ≠ 10)).length = 4 := by
  have hrun := runFullLCD_sound headDescSpec .mode1 headFirstExt headByRankAll 105
    rfl (by rw [card_orderIdeal_headFence]) headByRankAll_exact'
  have hchk :
      let ivs := runFullLCD true 10 headByRankAll (orderOfLabel headDescSpec headFirstExt) 105
      ivs.length = 19 ∧ (ivs.filter fun p => decide (p.1 + p.2 ≠ 10)).length = 4 := by
    decide +kernel
  have hrun' : runFullLCD true 10 headByRankAll (orderOfLabel headDescSpec headFirstExt) 105 =
      (lcd .mode1 headFence headFirstExt).chains.map fun c => (c.botRank, c.topRank) := hrun
  dsimp only at hchk
  rw [hrun'] at hchk
  refine ⟨by simpa [List.length_map] using hchk.1, ?_⟩
  have h2 := hchk.2
  rw [List.filter_map, List.length_map] at h2
  exact h2

/-- `headBestExt` produces `19` Mode-1 chains with `2` off-center chains: chains `1..16` (indices `0..15`)
and chain `19` (index `18`) are centered (`u + v = 10`), while chain `17` (index `16`) has span `(4, 5)`
and chain `18` (index `17`) has span `(5, 6)`. -/
theorem headBestExt_mode1_summary :
    let ivs := (lcd .mode1 headFence headBestExt).chains.map fun c => (c.botRank, c.topRank)
    ivs.length = 19 ∧
    (ivs.filter fun p => decide (p.1 + p.2 ≠ 10)).length = 2 ∧
    ivs[16]? = some (4, 5) ∧
    ivs[17]? = some (5, 6) ∧
    (∀ i < 16, match ivs[i]? with | some p => p.1 + p.2 = 10 | none => False) := by
  have hrun := runFullLCD_sound headDescSpec .mode1 headBestExt headByRankAll 105
    rfl (by rw [card_orderIdeal_headFence]) headByRankAll_exact'
  have hrun' : runFullLCD true 10 headByRankAll (orderOfLabel headDescSpec headBestExt) 105 =
      (lcd .mode1 headFence headBestExt).chains.map fun c => (c.botRank, c.topRank) := hrun
  have hchk :
      let ivs := runFullLCD true 10 headByRankAll (orderOfLabel headDescSpec headBestExt) 105
      ivs.length = 19 ∧
      (ivs.filter fun p => decide (p.1 + p.2 ≠ 10)).length = 2 ∧
      ivs[16]? = some (4, 5) ∧
      ivs[17]? = some (5, 6) ∧
      ((List.range 16).all fun i => match ivs[i]? with | some p => decide (p.1 + p.2 = 10) | none => false) = true := by
    decide +kernel
  dsimp only at hchk
  rw [hrun'] at hchk
  refine ⟨hchk.1, hchk.2.1, hchk.2.2.1, hchk.2.2.2.1, ?_⟩
  intro i hi
  have hmem := List.all_eq_true.mp hchk.2.2.2.2 i (List.mem_range.mpr hi)
  cases hget : ((lcd .mode1 headFence headBestExt).chains.map fun c => (c.botRank, c.topRank))[i]? with
  | none => rw [hget] at hmem; exact Bool.noConfusion hmem
  | some p => rw [hget] at hmem; exact decide_eq_true_eq.mp hmem

/-! ## Section 4: Oğuz–Ravichandran Theorem 1.2 Interlacing for All `1,023` Compositions (`2 ≤ n ≤ 11`) -/

/-- Every rising-first fence poset `F(α)` on `2 ≤ n ≤ 11` elements (`1,023` compositions)
satisfies the exact rank-interlacing class prescribed by Oğuz–Ravichandran Theorem 1.2. -/
theorem theorem12_interlacing_n2_11 (α : List ℕ) (hpos : ∀ a ∈ α, 1 ≤ a)
    (hge : 1 ≤ α.sum) (hle : α.sum ≤ 10) :
    HasGoalInterlacing (fencePoset α) (kTheorem12Goal α) := by
  have hmem : α ∈ kComps α.sum := (mem_kComps_iff α.sum α).mpr ⟨hpos, rfl⟩
  by_cases h10 : α.sum = 10
  · rw [h10] at hmem
    exact kCheckInterlacing_sound α (List.all_eq_true.mp interlacing_m10 α hmem)
  · have hm_mem : α.sum ∈ (List.range 9).map (· + 1) := by
      rw [List.mem_map]
      exact ⟨α.sum - 1, List.mem_range.mpr (by omega), by omega⟩
    have hm_ok := List.all_eq_true.mp interlacing_m1_9 α.sum hm_mem
    exact kCheckInterlacing_sound α (List.all_eq_true.mp hm_ok α hmem)

end FenceLexCounterexample
