module

public import FenceLexCounterexample.MaxLeanKernel

/-!
# Literal Descriptors, Rank Tables, and Stitching Lemmas for MaxLeanChunks

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/

@[expose] public section

namespace FenceLexCounterexample.MaxLeanKernel

open HeadKernel

-- Stitching helpers (zero Mathlib)
theorem kCheckAllM1Sym_succ (n : Nat) (g : CDGoal) (descs : List ElemDesc) (byRank2 : List (List Nat))
    (fuel lastPow rem placed prefUsed : Nat) (revPref : List ElemDesc) :
    kCheckAllM1Sym n g descs byRank2 fuel lastPow (rem + 1) placed prefUsed revPref =
      descs.all fun d =>
        if canAddDesc placed d then
          if Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0 then true
          else kCheckAllM1Sym n g descs byRank2 fuel lastPow rem (placed + d.1)
            (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref)
        else true := rfl

theorem kCheckAllM2_succ (n : Nat) (g : CDGoal) (descs : List ElemDesc) (byRank2 : List (List Nat))
    (fuel rem placed : Nat) (revPref : List ElemDesc) :
    kCheckAllM2 n g descs byRank2 fuel (rem + 1) placed revPref =
      descs.all fun d =>
        if canAddDesc placed d then
          kCheckAllM2 n g descs byRank2 fuel rem (placed + d.1) (d :: revPref)
        else true := rfl

theorem all_step_descs (descs : List ElemDesc) (placed : Nat) (f : ElemDesc → Bool)
    (h : ∀ d ∈ descs, canAddDesc placed d = true → f d = true) :
    (descs.all fun d => if canAddDesc placed d then f d else true) = true := by
  rw [List.all_eq_true]
  intro d hd
  cases hc : canAddDesc placed d
  · rfl
  · exact h d hd hc

theorem all_step_sym (descs : List ElemDesc) (placed lastPow : Nat) (f : ElemDesc → Bool)
    (h : ∀ d ∈ descs, canAddDesc placed d = true →
      (Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0) = false → f d = true) :
    (descs.all fun d =>
      if canAddDesc placed d then
        if Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0 then true else f d
      else true) = true := by
  rw [List.all_eq_true]
  intro d hd
  cases hc : canAddDesc placed d
  · rfl
  · cases hs : (Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0)
    · exact h d hd hc hs
    · rfl

private theorem foldl_add_shift {β : Type} (f : β → Nat) (l : List β) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    exact Nat.add_assoc init (f a) _

def kCountBranch (isMode1 symHalf : Bool) (n : Nat) (g : CDGoal) (descs : List ElemDesc)
    (byRank : List (List Nat)) (fuel lastPow rem placed : Nat) (revPref : List ElemDesc)
    (d : ElemDesc) : Nat :=
  if canAddDesc placed d then
    if symHalf && Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0 then 0
    else kCountGoodAux isMode1 symHalf n g descs byRank fuel lastPow rem (placed + d.1) (d :: revPref)
  else 0

theorem kCountGood_unfold (isMode1 symHalf : Bool) (n : Nat) (g : CDGoal) (descs : List ElemDesc)
    (byRank : List (List Nat)) (fuel lastPow rem placed : Nat) (revPref : List ElemDesc) :
    kCountGoodAux isMode1 symHalf n g descs byRank fuel lastPow (rem + 1) placed revPref =
      (descs.map (kCountBranch isMode1 symHalf n g descs byRank fuel lastPow rem placed revPref)).sum := by
  unfold kCountGoodAux
  have hfn : (fun acc d =>
      if canAddDesc placed d then
        if symHalf && Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0 then acc
        else acc + kCountGoodAux isMode1 symHalf n g descs byRank fuel lastPow rem (placed + d.1) (d :: revPref)
      else acc) =
      (fun acc d => acc + kCountBranch isMode1 symHalf n g descs byRank fuel lastPow rem placed revPref d) := by
    funext acc d
    unfold kCountBranch
    cases canAddDesc placed d
    · simp
    · cases (symHalf && Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0) <;> simp
  rw [hfn, foldl_add_shift, Nat.zero_add]

theorem kCountBranch_cant {isMode1 symHalf : Bool} {n : Nat} {g : CDGoal} {descs : List ElemDesc}
    {byRank : List (List Nat)} {fuel lastPow rem placed : Nat} {revPref : List ElemDesc}
    {d : ElemDesc} (h : canAddDesc placed d = false) :
    kCountBranch isMode1 symHalf n g descs byRank fuel lastPow rem placed revPref d = 0 := by
  simp [kCountBranch, h]

theorem kCountBranch_sym {isMode1 symHalf : Bool} {n : Nat} {g : CDGoal} {descs : List ElemDesc}
    {byRank : List (List Nat)} {fuel lastPow rem placed : Nat} {revPref : List ElemDesc}
    {d : ElemDesc} (h : (symHalf && Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0) = true) :
    kCountBranch isMode1 symHalf n g descs byRank fuel lastPow rem placed revPref d = 0 := by
  unfold kCountBranch
  cases canAddDesc placed d <;> simp [h]

theorem kCountBranch_hit {isMode1 symHalf : Bool} {n : Nat} {g : CDGoal} {descs : List ElemDesc}
    {byRank : List (List Nat)} {fuel lastPow rem placed v : Nat} {revPref : List ElemDesc}
    {d : ElemDesc} (hc : canAddDesc placed d = true)
    (hs : (symHalf && Nat.beq d.1 lastPow && Nat.beq (placed % 2) 0) = false)
    (hv : kCountGoodAux isMode1 symHalf n g descs byRank fuel lastPow rem (placed + d.1) (d :: revPref) = v) :
    kCountBranch isMode1 symHalf n g descs byRank fuel lastPow rem placed revPref d = v := by
  simp [kCountBranch, hc, hs, hv]

-- HeadDiagAcc additivity helpers (zero Mathlib)
private theorem kAddList_zero_right : ∀ l : List Nat, kAddList l (List.replicate l.length 0) = l
  | [] => rfl
  | x :: xs => by
    simp only [List.length_cons, List.replicate_succ, kAddList, Nat.add_zero]
    exact congrArg (x :: ·) (kAddList_zero_right xs)

private theorem kAddList_assoc : ∀ a b c : List Nat,
    kAddList (kAddList a b) c = kAddList a (kAddList b c)
  | [], b, c => rfl
  | a :: as, [], c => rfl
  | a :: as, b :: bs, [] => rfl
  | a :: as, b :: bs, c :: cs => by
    simp only [kAddList, Nat.add_assoc]
    exact congrArg ((a + (b + c)) :: ·) (kAddList_assoc as bs cs)

private theorem kBumpAt_eq_addList : ∀ (k : Nat) (l : List Nat),
    kBumpAt k l = kAddList l (kBumpAt k (List.replicate l.length 0))
  | _, [] => rfl
  | 0, x :: xs => by
    simp only [List.length_cons, List.replicate_succ, kBumpAt, kAddList, Nat.zero_add]
    exact congrArg ((x + 1) :: ·) (kAddList_zero_right xs).symm
  | k + 1, x :: xs => by
    simp only [List.length_cons, List.replicate_succ, kBumpAt, kAddList, Nat.add_zero]
    exact congrArg (x :: ·) (kBumpAt_eq_addList k xs)

private theorem kAddList_len_eq : ∀ {a b : List Nat}, a.length = b.length →
    (kAddList a b).length = a.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [List.length_cons, kAddList] at h ⊢
    exact congrArg Nat.succ (kAddList_len_eq (Nat.succ.inj h))

private theorem kBumpAt_len (k : Nat) : ∀ l : List Nat, (kBumpAt k l).length = l.length
  | [] => by cases k <;> rfl
  | _ :: xs => by cases k with | zero => rfl | succ k' => exact congrArg Nat.succ (kBumpAt_len k' xs)

theorem HeadDiagAcc.add_assoc (a b c : HeadDiagAcc) :
    HeadDiagAcc.add (HeadDiagAcc.add a b) c = HeadDiagAcc.add a (HeadDiagAcc.add b c) := by
  cases a; cases b; cases c
  simp only [HeadDiagAcc.add, Nat.add_assoc, kAddList_assoc]

theorem HeadDiagAcc.add_zero_right (a : HeadDiagAcc)
    (ho : a.offHist.length = 23) (hc : a.chainHist.length = 27) :
    HeadDiagAcc.add a HeadDiagAcc.zero = a := by
  cases a with
  | mk t oh ch f18 =>
    simp only [HeadDiagAcc.add, HeadDiagAcc.zero, Nat.add_zero] at ho hc ⊢
    congr 1
    · rw [← ho]; exact kAddList_zero_right oh
    · rw [← hc]; exact kAddList_zero_right ch

theorem kRecordHeadIvs_shift (ivs : List (Nat × Nat)) (acc : HeadDiagAcc)
    (ho : acc.offHist.length = 23) (hc : acc.chainHist.length = 27) :
    kRecordHeadIvs ivs acc = HeadDiagAcc.add acc (kRecordHeadIvs ivs HeadDiagAcc.zero) := by
  unfold kRecordHeadIvs HeadDiagAcc.add HeadDiagAcc.zero
  dsimp only
  cases acc with
  | mk t oh ch f18 =>
    dsimp only at ho hc ⊢
    have h1 : kBumpAt (kAnalyzeHeadIvs ivs 0 0 false false).1 oh =
        kAddList oh (kBumpAt (kAnalyzeHeadIvs ivs 0 0 false false).1 (List.replicate 23 0)) := by
      rw [← ho]; exact kBumpAt_eq_addList _ oh
    have h2 : kBumpAt (kAnalyzeHeadIvs ivs 0 0 false false).2.1 ch =
        kAddList ch (kBumpAt (kAnalyzeHeadIvs ivs 0 0 false false).2.1 (List.replicate 27 0)) := by
      rw [← hc]; exact kBumpAt_eq_addList _ ch
    cases (kAnalyzeHeadIvs ivs 0 0 false false).2.2 <;> simp [h1, h2]

theorem kDiagHeadM1Aux_lens : ∀ (rem placed prefUsed : Nat) (revPref : List ElemDesc) (acc : HeadDiagAcc),
    acc.offHist.length = 23 → acc.chainHist.length = 27 →
    (kDiagHeadM1Aux rem placed prefUsed revPref acc).offHist.length = 23 ∧
    (kDiagHeadM1Aux rem placed prefUsed revPref acc).chainHist.length = 27
  | 0, _, _, _, acc, ho, hc => by
    unfold kDiagHeadM1Aux kRecordHeadIvs; dsimp only
    exact ⟨by rw [kBumpAt_len]; exact ho, by rw [kBumpAt_len]; exact hc⟩
  | rem + 1, placed, prefUsed, revPref, acc, ho, hc => by
    unfold kDiagHeadM1Aux
    suffices ∀ (l : List ElemDesc) (a : HeadDiagAcc), a.offHist.length = 23 → a.chainHist.length = 27 →
        (l.foldl (fun a d => if canAddDesc placed d then
          kDiagHeadM1Aux rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) a else a) a).offHist.length = 23 ∧
        (l.foldl (fun a d => if canAddDesc placed d then
          kDiagHeadM1Aux rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) a else a) a).chainHist.length = 27 from
      this headDescs acc ho hc
    intro l
    induction l with
    | nil => intro a ha1 ha2; exact ⟨ha1, ha2⟩
    | cons d rest ih =>
      intro a ha1 ha2
      simp only [List.foldl_cons]
      cases canAddDesc placed d
      · exact ih a ha1 ha2
      · have hstep := kDiagHeadM1Aux_lens rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) a ha1 ha2
        exact ih _ hstep.1 hstep.2

theorem kDiagHeadM1Aux_shift : ∀ (rem placed prefUsed : Nat) (revPref : List ElemDesc) (acc : HeadDiagAcc),
    acc.offHist.length = 23 → acc.chainHist.length = 27 →
    kDiagHeadM1Aux rem placed prefUsed revPref acc =
      HeadDiagAcc.add acc (kDiagHeadM1Aux rem placed prefUsed revPref HeadDiagAcc.zero)
  | 0, _, _, _, acc, ho, hc => kRecordHeadIvs_shift _ acc ho hc
  | rem + 1, placed, prefUsed, revPref, acc, ho, hc => by
    unfold kDiagHeadM1Aux
    suffices ∀ (l : List ElemDesc) (a : HeadDiagAcc), a.offHist.length = 23 → a.chainHist.length = 27 →
        l.foldl (fun a d => if canAddDesc placed d then
          kDiagHeadM1Aux rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) a else a) a =
        HeadDiagAcc.add a (l.foldl (fun a d => if canAddDesc placed d then
          kDiagHeadM1Aux rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) a else a) HeadDiagAcc.zero) from
      this headDescs acc ho hc
    intro l
    induction l with
    | nil =>
      intro a ha1 ha2
      simp only [List.foldl_nil]
      exact (HeadDiagAcc.add_zero_right a ha1 ha2).symm
    | cons d rest ih =>
      intro a ha1 ha2
      simp only [List.foldl_cons]
      cases canAddDesc placed d
      · exact ih a ha1 ha2
      · simp only [↓reduceIte]
        have hsub_l := kDiagHeadM1Aux_lens rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) HeadDiagAcc.zero rfl rfl
        have hstep_a := kDiagHeadM1Aux_lens rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) a ha1 ha2
        rw [ih _ hstep_a.1 hstep_a.2, ih _ hsub_l.1 hsub_l.2]
        rw [kDiagHeadM1Aux_shift rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) a ha1 ha2]
        exact HeadDiagAcc.add_assoc a _ _

def kDiagBranch (rem placed prefUsed : Nat) (revPref : List ElemDesc) (d : ElemDesc) : HeadDiagAcc :=
  if canAddDesc placed d then
    kDiagHeadM1Aux rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) HeadDiagAcc.zero
  else HeadDiagAcc.zero

theorem kDiagHeadM1_unfold (rem placed prefUsed : Nat) (revPref : List ElemDesc) :
    kDiagHeadM1Aux (rem + 1) placed prefUsed revPref HeadDiagAcc.zero =
      headDescs.foldl (fun a d => HeadDiagAcc.add a (kDiagBranch rem placed prefUsed revPref d)) HeadDiagAcc.zero := by
  unfold kDiagHeadM1Aux
  suffices ∀ (l : List ElemDesc) (a : HeadDiagAcc), a.offHist.length = 23 → a.chainHist.length = 27 →
      l.foldl (fun a d => if canAddDesc placed d then
        kDiagHeadM1Aux rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) a else a) a =
      l.foldl (fun a d => HeadDiagAcc.add a (kDiagBranch rem placed prefUsed revPref d)) a from
    this headDescs HeadDiagAcc.zero rfl rfl
  intro l
  induction l with
  | nil => intros; rfl
  | cons d rest ih =>
    intro a ha1 ha2
    simp only [List.foldl_cons]
    cases hc : canAddDesc placed d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbr : kDiagBranch rem placed prefUsed revPref d = HeadDiagAcc.zero := by simp [kDiagBranch, hc]
      rw [hbr, HeadDiagAcc.add_zero_right a ha1 ha2]
      exact ih a ha1 ha2
    · simp only [↓reduceIte]
      have hbr : kDiagBranch rem placed prefUsed revPref d =
          kDiagHeadM1Aux rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) HeadDiagAcc.zero := by
        simp [kDiagBranch, hc]
      rw [hbr, kDiagHeadM1Aux_shift rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) a ha1 ha2]
      have hstep := kDiagHeadM1Aux_lens rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) HeadDiagAcc.zero rfl rfl
      refine ih _ ?_ ?_
      · simp only [HeadDiagAcc.add]; rw [kAddList_len_eq (ha1.trans hstep.1.symm)]; exact ha1
      · simp only [HeadDiagAcc.add]; rw [kAddList_len_eq (ha2.trans hstep.2.symm)]; exact ha2

theorem kDiagBranch_cant {rem placed prefUsed : Nat} {revPref : List ElemDesc} {d : ElemDesc}
    (h : canAddDesc placed d = false) :
    kDiagBranch rem placed prefUsed revPref d = HeadDiagAcc.zero := by
  simp [kDiagBranch, h]

theorem kDiagBranch_hit {rem placed prefUsed : Nat} {revPref : List ElemDesc} {d : ElemDesc}
    {val : HeadDiagAcc} (hc : canAddDesc placed d = true)
    (hv : kDiagHeadM1Aux rem (placed + d.1) (prefUsed + Nat.pow 2 (placed + d.1)) (d :: revPref) HeadDiagAcc.zero = val) :
    kDiagBranch rem placed prefUsed revPref d = val := by
  simp only [kDiagBranch, hc, ↓reduceIte]
  exact hv

def f3223Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 0), (4, 2, 0), (8, 4, 16), (16, 0, 32), (32, 0, 0), (64, 32, 0), (128, 64, 256), (256, 0, 512), (512, 0, 1024), (1024, 0, 0)]

def f3223ByRankAll : List (List Nat) :=
  [
    [0],
    [1024, 32, 1],
    [1536, 1056, 96, 48, 1025, 33, 3],
    [1792, 1568, 1120, 1072, 112, 1537, 1057, 97, 49, 1027, 35, 7],
    [1824, 1632, 1584, 1136, 1793, 1569, 1121, 1073, 113, 1539, 1059, 99, 51, 1031, 39],
    [1888, 1840, 1648, 1825, 1633, 1585, 1137, 1795, 1571, 1123, 1075, 115, 1543, 1063, 103, 55],
    [2016, 1904, 1889, 1841, 1649, 1827, 1635, 1587, 1139, 1799, 1575, 1127, 1079, 119, 63],
    [2032, 2017, 1905, 1891, 1843, 1651, 1831, 1639, 1591, 1143, 1087, 127],
    [2033, 2019, 1907, 1895, 1847, 1655, 1599, 1151],
    [2035, 2023, 1911, 1855, 1663],
    [2039, 1919],
    [2047] ]

def f3223ByRank2 : List (List Nat) :=
  [
    [1536, 1056, 96, 48, 1025, 33, 3],
    [1792, 1568, 1120, 1072, 112, 1537, 1057, 97, 49, 1027, 35, 7],
    [1824, 1632, 1584, 1136, 1793, 1569, 1121, 1073, 113, 1539, 1059, 99, 51, 1031, 39],
    [1888, 1840, 1648, 1825, 1633, 1585, 1137, 1795, 1571, 1123, 1075, 115, 1543, 1063, 103, 55],
    [2016, 1904, 1889, 1841, 1649, 1827, 1635, 1587, 1139, 1799, 1575, 1127, 1079, 119, 63],
    [2032, 2017, 1905, 1891, 1843, 1651, 1831, 1639, 1591, 1143, 1087, 127],
    [2033, 2019, 1907, 1895, 1847, 1655, 1599, 1151],
    [2035, 2023, 1911, 1855, 1663],
    [2039, 1919],
    [2047] ]

def f311113Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 0), (4, 2, 0), (8, 4, 16), (16, 0, 0), (32, 16, 64), (64, 0, 0), (128, 64, 256), (256, 0, 512), (512, 0, 1024), (1024, 0, 0)]

def f311113ByRankAll : List (List Nat) :=
  [
    [0],
    [1024, 64, 16, 1],
    [1536, 1088, 1040, 80, 1025, 65, 17, 3],
    [1792, 1600, 1552, 1104, 112, 1537, 1089, 1041, 81, 1027, 67, 19, 7],
    [1856, 1808, 1616, 1136, 1793, 1601, 1553, 1105, 113, 1539, 1091, 1043, 83, 1031, 71, 23],
    [1984, 1872, 1648, 1857, 1809, 1617, 1137, 1795, 1603, 1555, 1107, 115, 1543, 1095, 1047, 87, 31],
    [2000, 1904, 1985, 1873, 1649, 1859, 1811, 1619, 1139, 1799, 1607, 1559, 1111, 119, 1055, 95],
    [2032, 2001, 1905, 1987, 1875, 1651, 1863, 1815, 1623, 1143, 1567, 1119, 127],
    [2033, 2003, 1907, 1991, 1879, 1655, 1823, 1631, 1151],
    [2035, 2007, 1911, 1887, 1663],
    [2039, 2015, 1919],
    [2047] ]

def f311113ByRank2 : List (List Nat) :=
  [
    [1536, 1088, 1040, 80, 1025, 65, 17, 3],
    [1792, 1600, 1552, 1104, 112, 1537, 1089, 1041, 81, 1027, 67, 19, 7],
    [1856, 1808, 1616, 1136, 1793, 1601, 1553, 1105, 113, 1539, 1091, 1043, 83, 1031, 71, 23],
    [1984, 1872, 1648, 1857, 1809, 1617, 1137, 1795, 1603, 1555, 1107, 115, 1543, 1095, 1047, 87, 31],
    [2000, 1904, 1985, 1873, 1649, 1859, 1811, 1619, 1139, 1799, 1607, 1559, 1111, 119, 1055, 95],
    [2032, 2001, 1905, 1987, 1875, 1651, 1863, 1815, 1623, 1143, 1567, 1119, 127],
    [2033, 2003, 1907, 1991, 1879, 1655, 1823, 1631, 1151],
    [2035, 2007, 1911, 1887, 1663],
    [2039, 2015, 1919],
    [2047] ]

def m2f01Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 8), (8, 0, 0), (16, 8, 32), (32, 0, 64), (64, 0, 0), (128, 64, 0)]

def m2f01ByRank2 : List (List Nat) :=
  [
    [192, 96, 72, 12, 65, 9],
    [224, 200, 104, 76, 193, 97, 73, 13],
    [232, 120, 204, 108, 225, 201, 105, 77, 15],
    [248, 236, 124, 233, 121, 205, 109, 79],
    [252, 249, 237, 125, 207, 111],
    [253, 239, 127],
    [255] ]

def m2f02Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 8), (8, 0, 0), (16, 8, 32), (32, 0, 64), (64, 0, 128), (128, 0, 0), (256, 128, 0)]

def m2f02ByRank2 : List (List Nat) :=
  [
    [384, 192, 136, 12, 129, 9],
    [448, 224, 392, 200, 140, 385, 193, 137, 13],
    [480, 456, 232, 396, 204, 449, 225, 393, 201, 141, 15],
    [488, 248, 460, 236, 481, 457, 233, 397, 205, 143],
    [504, 492, 252, 489, 249, 461, 237, 399, 207],
    [508, 505, 493, 253, 463, 239],
    [509, 495, 255],
    [511] ]

def m2f03Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 8), (8, 0, 16), (16, 0, 0), (32, 16, 64), (64, 0, 128), (128, 0, 0), (256, 128, 0)]

def m2f03ByRank2 : List (List Nat) :=
  [
    [384, 192, 144, 24, 129, 17],
    [448, 400, 208, 152, 28, 385, 193, 145, 25],
    [464, 240, 408, 216, 156, 449, 401, 209, 153, 29],
    [496, 472, 248, 412, 220, 465, 241, 409, 217, 157, 31],
    [504, 476, 252, 497, 473, 249, 413, 221, 159],
    [508, 505, 477, 253, 415, 223],
    [509, 479, 255],
    [511] ]

def m2f04Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 8), (8, 0, 0), (16, 8, 32), (32, 0, 64), (64, 0, 128), (128, 0, 256), (256, 0, 0), (512, 256, 0)]

def m2f04ByRank2 : List (List Nat) :=
  [
    [768, 384, 264, 12, 257, 9],
    [896, 448, 776, 392, 268, 769, 385, 265, 13],
    [960, 480, 904, 456, 780, 396, 897, 449, 777, 393, 269, 15],
    [992, 968, 488, 908, 460, 961, 481, 905, 457, 781, 397, 271],
    [1000, 504, 972, 492, 993, 969, 489, 909, 461, 783, 399],
    [1016, 1004, 508, 1001, 505, 973, 493, 911, 463],
    [1020, 1017, 1005, 509, 975, 495],
    [1021, 1007, 511],
    [1023] ]

def m2f05Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 8), (8, 0, 16), (16, 0, 32), (32, 0, 0), (64, 32, 128), (128, 0, 256), (256, 0, 0), (512, 256, 0)]

def m2f05ByRank2 : List (List Nat) :=
  [
    [768, 384, 288, 48, 257, 33],
    [896, 800, 416, 304, 56, 769, 385, 289, 49],
    [928, 480, 816, 432, 312, 60, 897, 801, 417, 305, 57],
    [992, 944, 496, 824, 440, 316, 929, 481, 817, 433, 313, 61],
    [1008, 952, 504, 828, 444, 993, 945, 497, 825, 441, 317, 63],
    [1016, 956, 508, 1009, 953, 505, 829, 445, 319],
    [1020, 1017, 957, 509, 831, 447],
    [1021, 959, 511],
    [1023] ]

def m2f06Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 8), (8, 0, 16), (16, 0, 0), (32, 16, 64), (64, 0, 128), (128, 0, 256), (256, 0, 0), (512, 256, 0)]

def m2f06ByRank2 : List (List Nat) :=
  [
    [768, 384, 272, 24, 257, 17],
    [896, 448, 784, 400, 280, 28, 769, 385, 273, 25],
    [960, 912, 464, 792, 408, 284, 897, 449, 785, 401, 281, 29],
    [976, 496, 920, 472, 796, 412, 961, 913, 465, 793, 409, 285, 31],
    [1008, 984, 504, 924, 476, 977, 497, 921, 473, 797, 413, 287],
    [1016, 988, 508, 1009, 985, 505, 925, 477, 799, 415],
    [1020, 1017, 989, 509, 927, 479],
    [1021, 991, 511],
    [1023] ]

def m2f07Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 8), (8, 0, 0), (16, 8, 0), (32, 16, 0), (64, 32, 128), (128, 0, 256), (256, 0, 0), (512, 256, 0)]

def m2f07ByRank2 : List (List Nat) :=
  [
    [768, 384, 264, 24, 12, 257, 9],
    [896, 776, 392, 280, 56, 268, 28, 769, 385, 265, 25, 13],
    [904, 792, 408, 312, 780, 396, 284, 60, 897, 777, 393, 281, 57, 269, 29, 15],
    [920, 824, 440, 908, 796, 412, 316, 905, 793, 409, 313, 781, 397, 285, 61, 271, 31],
    [952, 504, 924, 828, 444, 921, 825, 441, 909, 797, 413, 317, 783, 399, 287, 63],
    [1016, 956, 508, 953, 505, 925, 829, 445, 911, 799, 415, 319],
    [1020, 1017, 957, 509, 927, 831, 447],
    [1021, 959, 511],
    [1023] ]

def m2f08Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 0), (4, 2, 8), (8, 0, 16), (16, 0, 0), (32, 16, 64), (64, 0, 128), (128, 0, 0), (256, 128, 0), (512, 256, 0)]

def m2f08ByRank2 : List (List Nat) :=
  [
    [384, 192, 144, 24, 129, 17, 3],
    [896, 448, 400, 208, 152, 385, 193, 145, 25, 131, 19],
    [960, 912, 464, 240, 408, 216, 897, 449, 401, 209, 153, 387, 195, 147, 27],
    [976, 496, 920, 472, 248, 961, 913, 465, 241, 409, 217, 899, 451, 403, 211, 155, 31],
    [1008, 984, 504, 977, 497, 921, 473, 249, 963, 915, 467, 243, 411, 219, 159],
    [1016, 1009, 985, 505, 979, 499, 923, 475, 251, 415, 223],
    [1017, 1011, 987, 507, 927, 479, 255],
    [1019, 991, 511],
    [1023] ]

def m2f09Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 0), (8, 4, 16), (16, 0, 32), (32, 0, 64), (64, 0, 0), (128, 64, 256), (256, 0, 0), (512, 256, 0)]

def m2f09ByRank2 : List (List Nat) :=
  [
    [768, 320, 96, 260, 68, 257, 65, 5],
    [832, 448, 352, 112, 772, 324, 100, 769, 321, 97, 261, 69, 7],
    [960, 864, 480, 368, 836, 452, 356, 116, 833, 449, 353, 113, 773, 325, 101, 263, 71],
    [992, 880, 496, 964, 868, 484, 372, 124, 961, 865, 481, 369, 837, 453, 357, 117, 775, 327, 103],
    [1008, 996, 884, 500, 380, 993, 881, 497, 965, 869, 485, 373, 125, 839, 455, 359, 119],
    [1012, 892, 508, 1009, 997, 885, 501, 381, 967, 871, 487, 375, 127],
    [1020, 1013, 893, 509, 999, 887, 503, 383],
    [1021, 1015, 895, 511],
    [1023] ]

def m2f10Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 0), (8, 4, 16), (16, 0, 32), (32, 0, 0), (64, 32, 128), (128, 0, 256), (256, 0, 0), (512, 256, 0)]

def m2f10ByRank2 : List (List Nat) :=
  [
    [768, 384, 288, 48, 260, 36, 257, 33, 5],
    [896, 800, 416, 304, 772, 388, 292, 52, 769, 385, 289, 49, 261, 37, 7],
    [928, 480, 816, 432, 900, 804, 420, 308, 60, 897, 801, 417, 305, 773, 389, 293, 53, 263, 39],
    [992, 944, 496, 932, 484, 820, 436, 316, 929, 481, 817, 433, 901, 805, 421, 309, 61, 775, 391, 295, 55],
    [1008, 996, 948, 500, 828, 444, 993, 945, 497, 933, 485, 821, 437, 317, 903, 807, 423, 311, 63],
    [1012, 956, 508, 1009, 997, 949, 501, 829, 445, 935, 487, 823, 439, 319],
    [1020, 1013, 957, 509, 999, 951, 503, 831, 447],
    [1021, 1015, 959, 511],
    [1023] ]

def m2f11Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 8), (8, 0, 0), (16, 8, 32), (32, 0, 64), (64, 0, 0), (128, 64, 256), (256, 0, 0), (512, 256, 0)]

def m2f11ByRank2 : List (List Nat) :=
  [
    [768, 320, 96, 264, 72, 12, 257, 65, 9],
    [832, 448, 352, 776, 328, 104, 268, 76, 769, 321, 97, 265, 73, 13],
    [960, 864, 480, 840, 456, 360, 120, 780, 332, 108, 833, 449, 353, 777, 329, 105, 269, 77, 15],
    [992, 968, 872, 488, 376, 844, 460, 364, 124, 961, 865, 481, 841, 457, 361, 121, 781, 333, 109, 271, 79],
    [1000, 888, 504, 972, 876, 492, 380, 993, 969, 873, 489, 377, 845, 461, 365, 125, 783, 335, 111],
    [1016, 1004, 892, 508, 1001, 889, 505, 973, 877, 493, 381, 847, 463, 367, 127],
    [1020, 1017, 1005, 893, 509, 975, 879, 495, 383],
    [1021, 1007, 895, 511],
    [1023] ]

def m2f12Descs : List ElemDesc :=
  [(1, 0, 0), (2, 1, 4), (4, 0, 8), (8, 0, 0), (16, 8, 32), (32, 0, 0), (64, 32, 128), (128, 0, 256), (256, 0, 0), (512, 256, 0)]

def m2f12ByRank2 : List (List Nat) :=
  [
    [768, 384, 288, 264, 40, 12, 257, 33, 9],
    [896, 800, 416, 776, 392, 296, 56, 268, 44, 769, 385, 289, 265, 41, 13],
    [928, 480, 904, 808, 424, 312, 780, 396, 300, 60, 897, 801, 417, 777, 393, 297, 57, 269, 45, 15],
    [992, 936, 488, 824, 440, 908, 812, 428, 316, 929, 481, 905, 809, 425, 313, 781, 397, 301, 61, 271, 47],
    [1000, 952, 504, 940, 492, 828, 444, 993, 937, 489, 825, 441, 909, 813, 429, 317, 783, 399, 303, 63],
    [1016, 1004, 956, 508, 1001, 953, 505, 941, 493, 829, 445, 911, 815, 431, 319],
    [1020, 1017, 1005, 957, 509, 943, 495, 831, 447],
    [1021, 1007, 959, 511],
    [1023] ]

end FenceLexCounterexample.MaxLeanKernel
