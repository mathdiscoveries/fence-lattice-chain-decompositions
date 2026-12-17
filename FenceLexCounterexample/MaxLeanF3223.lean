/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FenceLexCounterexample.MaxLeanBridge
public import FenceLexCounterexample.MaxLeanChunks.F3223_M1_Agg
public import FenceLexCounterexample.MaxLeanChunks.F3223_M2Cnt_Agg
public import FenceLexCounterexample.MaxLeanChunks.F311113_M1_Agg
import FenceLexCounterexample.MaxLeanHeadDiag -- serialize CI lake build RAM

/-!
# Complete Pure-Kernel Verification of Proposition 7 (`F(3, 2, 2, 3)`) and `F(3, 1, 1, 1, 1, 3)`

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Upgrades Proposition 7 (`prop_f3223_sep`) from partial certificate coverage to 100% pure-kernel
Lean 4 verification, and also proves the Mode-1 refutation of the second named `n = 11` failure
`F(3, 1, 1, 1, 1, 3)` from Proposition 8(1):
1. `rankCount_f3223`: exact rank sequence `[1, 3, 7, 12, 15, 16, 15, 12, 8, 5, 2, 1]`.
2. `card_linearExtension_f3223`: exact `12,000` linear extensions (pure-kernel DP).
3. `f3223_refutation_mode1`: **`0 / 12,000`** linear extensions of `F(3, 2, 2, 3)` yield a Mode-1 BCD
   (exhausting the palindromic symmetry half `6,000` via `fencePosetReverseIso`).
4. `f3223_mode2_bcd_count`: exact **`598 / 12,000`** (`2 × 299`) linear extensions of `F(3, 2, 2, 3)`
   yield a Mode-2 BCD.
5. `card_orderIdeal_f311113` (`106`), `card_linearExtension_f311113` (`19,392`), and
   `f311113_refutation_mode1` (`0 / 19,392` Mode-1 BCDs via palindromic half-symmetry `9,696`).
-/

@[expose] public section

namespace FenceLexCounterexample

open HeadKernel MaxLeanKernel

/-! ## Section 1: Proposition 7 — Complete Pure-Kernel Verification of `F(3, 2, 2, 3)` -/

/-- Exact rank sequence `[1, 3, 7, 12, 15, 16, 15, 12, 8, 5, 2, 1]` of `L(F(3, 2, 2, 3))`. -/
theorem rankCount_f3223 (r : ℕ) (hr : r ≤ 11) :
    rankCount f3223Fence r = ([1, 3, 7, 12, 15, 16, 15, 12, 8, 5, 2, 1] : List ℕ).getD r 0 := by
  change rankCount (fencePoset f3223Alpha) r = _
  rw [rankCount_eq_kRankSeq f3223Alpha r hr]
  have hseq : kRankSeq f3223Alpha = [1, 3, 7, 12, 15, 16, 15, 12, 8, 5, 2, 1] := by decide +kernel
  have hlt : r < ([1, 3, 7, 12, 15, 16, 15, 12, 8, 5, 2, 1] : List ℕ).length := by simp; omega
  simp only [hseq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

private def f3223DPTable : List (ℕ × ℕ) :=
  [(0, 1), (1, 1), (32, 1), (1024, 1), (3, 1), (33, 2), (48, 1), (96, 1), (1025, 2), (1056, 2),
   (1536, 1), (7, 1), (35, 3), (49, 3), (97, 3), (112, 2), (1027, 3), (1057, 6), (1072, 3),
   (1120, 3), (1537, 3), (1568, 3), (1792, 1), (39, 4), (51, 6), (99, 6), (113, 8), (1031, 4),
   (1059, 12), (1073, 12), (1121, 12), (1136, 8), (1539, 6), (1569, 12), (1584, 6), (1632, 6),
   (1793, 4), (1824, 4), (55, 10), (103, 10), (115, 20), (1063, 20), (1075, 30), (1123, 30),
   (1137, 40), (1543, 10), (1571, 30), (1585, 30), (1633, 30), (1648, 20), (1795, 10), (1825, 20),
   (1840, 10), (1888, 10), (63, 10), (119, 40), (1079, 60), (1127, 60), (1139, 120), (1575, 60),
   (1587, 90), (1635, 90), (1649, 120), (1799, 20), (1827, 60), (1841, 60), (1889, 60), (1904, 40),
   (2016, 10), (127, 50), (1087, 70), (1143, 280), (1591, 210), (1639, 210), (1651, 420),
   (1831, 140), (1843, 210), (1891, 210), (1905, 280), (2017, 70), (2032, 50), (1151, 400),
   (1599, 280), (1655, 1120), (1847, 560), (1895, 560), (1907, 1120), (2019, 280), (2033, 400),
   (1663, 1800), (1855, 840), (1911, 3360), (2023, 840), (2035, 1800), (1919, 6000), (2039, 6000),
   (2047, 12000)]

/-- `F(3, 2, 2, 3)` has exactly `12,000` linear extensions. -/
theorem card_linearExtension_f3223 :
    Fintype.card { L : Fin 11 ≃ Fin 11 // IsLinearExtension f3223Fence L } = 12000 :=
  card_linearExtension_of_dp f3223Alpha f3223DPTable 12000 (by decide +kernel)

/-- **Proposition 7 (Negative Half, Pure Kernel):** No linear extension of `F(3, 2, 2, 3)` yields
a Mode-1 bottom-centered chain decomposition (`0 / 12,000`). -/
theorem f3223_refutation_mode1 (L : Fin 11 ≃ Fin 11) (hL : IsLinearExtension f3223Fence L) :
    ¬ IsBCD (lcd .mode1 f3223Fence L) := by
  have hd : MaxLeanKernel.f3223Descs = kFenceDescs f3223Alpha := by decide +kernel
  have hb : MaxLeanKernel.f3223ByRank2 = (kByRank f3223Alpha).drop 2 := by decide +kernel
  have hall := f3223AllM1Sym
  rw [hd, hb] at hall
  exact refutation_mode1_of_kCheckAllM1Sym f3223Alpha rfl rfl (by decide) .bcd
    ((kByRank f3223Alpha).drop 2) 14 (kByRank_drop2_exact f3223Alpha) hall L hL

/-- **Proposition 7 (Exact Mode-2 Count, Pure Kernel):** Exactly `598` of the `12,000` linear
extensions of `F(3, 2, 2, 3)` yield a Mode-2 BCD. -/
theorem f3223_mode2_bcd_count :
    (by
      classical
      exact Fintype.card { L : Fin 11 ≃ Fin 11 //
        IsLinearExtension f3223Fence L ∧ IsBCD (lcd .mode2 f3223Fence L) }) = 598 := by
  have h := card_goodLinExt_eq_two_mul_sym f3223Alpha rfl rfl (by decide) .mode2 .bcd
  have hd : MaxLeanKernel.f3223Descs = kFenceDescs f3223Alpha := by decide +kernel
  have hb : MaxLeanKernel.f3223ByRankAll = kByRank f3223Alpha := by decide +kernel
  have hlen : (kGenIdeals f3223Alpha).length = 97 := by decide +kernel
  have hcnt' : kCountGoodAux (LexMode.mode2 == LexMode.mode1) true (f3223Alpha.sum + 1) .bcd
      (kFenceDescs f3223Alpha) (kByRank f3223Alpha) (kGenIdeals f3223Alpha).length
      (2 ^ f3223Alpha.sum) (f3223Alpha.sum + 1) 0 [] = 299 := by
    rw [← hd, ← hb, hlen,
      show (LexMode.mode2 == LexMode.mode1) = false from rfl,
      show f3223Alpha.sum + 1 = 11 from rfl,
      show 2 ^ f3223Alpha.sum = 1024 from rfl]
    exact f3223M2HalfCount
  rw [hcnt'] at h
  exact h

/-! ## Section 2: Second Named `n = 11` Mode-1 Failure `F(3, 1, 1, 1, 1, 3)` -/

/-- The six-part fence composition `α = (3, 1, 1, 1, 1, 3)` (`n = 11`, `106` ideals). -/
def f311113Alpha : List ℕ := [3, 1, 1, 1, 1, 3]

/-- The 11-element fence poset `F(3, 1, 1, 1, 1, 3)`. -/
abbrev f311113Fence : FinPoset (Fin 11) := fencePoset f311113Alpha

/-- `L(F(3, 1, 1, 1, 1, 3))` has exactly `106` order ideals. -/
theorem card_orderIdeal_f311113 : Fintype.card (OrderIdeal f311113Fence) = 106 :=
  (card_orderIdeal_eq_kGenIdeals f311113Alpha).trans (by decide +kernel)

private def f311113DPTable : List (ℕ × ℕ) :=
  [(0, 1), (1, 1), (16, 1), (64, 1), (1024, 1), (3, 1), (17, 2), (65, 2), (80, 2), (1025, 2),
   (1040, 2), (1088, 2), (1536, 1), (7, 1), (19, 3), (67, 3), (81, 6), (112, 2), (1027, 3),
   (1041, 6), (1089, 6), (1104, 6), (1537, 3), (1552, 3), (1600, 3), (1792, 1), (23, 4), (71, 4),
   (83, 12), (113, 8), (1031, 4), (1043, 12), (1091, 12), (1105, 24), (1136, 8), (1539, 6),
   (1553, 12), (1601, 12), (1616, 12), (1793, 4), (1808, 4), (1856, 4), (31, 4), (87, 20),
   (115, 20), (1047, 20), (1095, 20), (1107, 60), (1137, 40), (1543, 10), (1555, 30), (1603, 30),
   (1617, 60), (1648, 20), (1795, 10), (1809, 20), (1857, 20), (1872, 20), (1984, 4), (95, 24),
   (119, 40), (1055, 24), (1111, 120), (1139, 120), (1559, 60), (1607, 60), (1619, 180),
   (1649, 120), (1799, 20), (1811, 60), (1859, 60), (1873, 120), (1904, 40), (1985, 24),
   (2000, 24), (127, 64), (1119, 168), (1143, 280), (1567, 84), (1623, 420), (1651, 420),
   (1815, 140), (1863, 140), (1875, 420), (1905, 280), (1987, 84), (2001, 168), (2032, 64),
   (1151, 512), (1631, 672), (1655, 1120), (1823, 224), (1879, 1120), (1907, 1120), (1991, 224),
   (2003, 672), (2033, 512), (1663, 2304), (1887, 2016), (1911, 3360), (2007, 2016),
   (2035, 2304), (1919, 7680), (2015, 4032), (2039, 7680), (2047, 19392)]

/-- `F(3, 1, 1, 1, 1, 3)` has exactly `19,392` linear extensions. -/
theorem card_linearExtension_f311113 :
    Fintype.card { L : Fin 11 ≃ Fin 11 // IsLinearExtension f311113Fence L } = 19392 :=
  card_linearExtension_of_dp f311113Alpha f311113DPTable 19392 (by decide +kernel)

/-- **Proposition 8(1) Named `n = 11` Failure (Pure Kernel):** No linear extension of
`F(3, 1, 1, 1, 1, 3)` yields a Mode-1 BCD (`0 / 19,392`). -/
theorem f311113_refutation_mode1 (L : Fin 11 ≃ Fin 11) (hL : IsLinearExtension f311113Fence L) :
    ¬ IsBCD (lcd .mode1 f311113Fence L) := by
  have hd : f311113Descs = kFenceDescs f311113Alpha := by decide +kernel
  have hb : f311113ByRank2 = (kByRank f311113Alpha).drop 2 := by decide +kernel
  have hall := f311113AllM1Sym
  rw [hd, hb] at hall
  exact refutation_mode1_of_kCheckAllM1Sym f311113Alpha rfl rfl (by decide) .bcd
    ((kByRank f311113Alpha).drop 2) 14 (kByRank_drop2_exact f311113Alpha) hall L hL

end FenceLexCounterexample
