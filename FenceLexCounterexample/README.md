# `FenceLexCounterexample` — Lean 4 + Mathlib Formalization of the Elizalde–Sagan Fence-Lattice Lexicographic Counterexample & All-`(a, d)` Repaired Peel Nested BCD

**Author:** Tyler B. Hughes
**Disclosure:** Generated and mechanically checked by AI systems. No human mathematician has yet refereed the proof.

Formalizes the two fence-lattice results of the companion preprint (https://mathdiscoveries.org/results/fence-lattice-chain-decompositions), incorporating its three numbered corrections to the original computational record:

1. **Unconditional Pure-Kernel Refutation at `α = (2, 1, 1, 1, 1, 1, 2)`:**
   For the 10-element rising-first fence poset `F(2, 1, 1, 1, 1, 1, 2)` (`x₀ < x₁ < x₂ > x₃ < x₄ > x₅ < x₆ > x₇ < x₈ < x₉`), its distributive lattice of order ideals has exactly `105` elements with symmetric unimodal rank sequence `[1, 4, 8, 13, 17, 19, 17, 13, 8, 4, 1]` and exactly `16,451` linear extensions. Across **all `16,451` linear extensions**, the greedy lexicographic chain decomposition (LCD) fails to be an SCD, BCD, TCD, or NCD under **both**:
   - **Mode 1 (Elizalde–Sagan printed increasing-sequence reading)** — refuting Conjecture 4.6 of Elizalde–Sagan (arXiv:2201.03044 v1) / answering "no" to Question 4.6 of the published journal version (*Ann. Comb.*, DOI `10.1007/s00026-022-00600-8`); and
   - **Mode 2 (genuine 0/1-word reading with `0 < 1`)** — confirming corrections #1 and #3 independently of the reading-mode defect in the original census script.
2. **MSS Conjecture 6.2 Survival Witness & Mode 1 vs. Mode 2 Separation (corrections #1 and #3):**
   - Exhibits the explicit non-linear-extension labeling `x₁, x₂, x₃, x₅, x₇, x₈, x₄, x₉, x₁₀, x₆` (`[0, 1, 2, 4, 6, 7, 3, 8, 9, 5]`) of `F(2, 1, 1, 1, 1, 1, 2)` whose Mode-1 LCD is an SCD and NCD (`19` chains).
   - At `F(3, 2, 2, 3)` (`n = 11`, `97` ideals, `12,000` linear extensions), proves both that **0/12,000** linear extensions yield a Mode-1 BCD (`f3223_refutation_mode1`) and that **598/12,000** linear extensions yield a Mode-2 BCD (`f3223_mode2_bcd_count`, witnessed by the linear extension `[0, 1, 2, 5, 10, 4, 3, 9, 6, 8, 7]` giving a `16`-chain Mode-2 nested BCD, `f3223Mode2_bcd_ncd`), establishing complete Mode-1 vs. Mode-2 separation at `k = 3` (whereas the general-`k` `k ≥ 3` Mode-1 LCD refutation remains open), while proving that the non-linear-extension labeling `R₃` (`[0, 1, 2, 3, 5, 7, 9, 10, 4, 8, 6]`) gives a Mode-1 nested BCD (`16` chains).
3. **Unconditional All-`(a, d)` Repaired Peel Nested-BCD Theorem for Every Four-Part Fence `F(a, 2, 2, d)` (correction #2):**
   Formalizes the exact ideal count `|L(F(a, 2, 2, d))| = 5ad + 7a + 7d + 10` (`5k² + 14k + 10` for `a = d = k`), proves a formal witness of the unrepaired Step-3 gap at `d ≥ a + 2` (`unrepaired_step3_misses_point`), and proves **unconditionally for every `a ≥ 1, d ≥ 1`** that `L(F(a, 2, 2, d))` admits a bottom-interlacing nested chain decomposition (`IsBCD ∧ IsNCD`), including the reviewer's Step-3 repair (extra hook `i = a + 1` for chains lying wholly in `W₁` when `d ≥ a + 2`), the `d = 1` case, poset-reversal reduction for `a = 1, d ≥ 2`, and the base case `F(1, 2, 2, 1)`.

## Module Layout

| File | Role |
|---|---|
| [`../FenceLexCounterexample.lean`](../FenceLexCounterexample.lean) | Root library module re-exporting all submodules. |
| [`Basic.lean`](Basic.lean) | Finite posets `FinPoset`, compositions and rising-first fences `fencePoset α`, order ideals `OrderIdeal P` (`DistribLattice`, `Fintype`, `rank`), `Covers`, `SaturatedChain`, `ChainDecomp`, `IsSCD` / `IsBCD` / `IsTCD` / `IsNCD`, unconditional implications `IsSCD → IsBCD/IsTCD → IsNCD`, general symmetry collapse theorems (`isBCD_iff_isSCD_of_symmetric_ranks`, `isTCD_iff_isSCD_of_symmetric_ranks`, `isNCD_iff_isSCD_of_symmetric_peak`), `PosetIso`, `fencePosetReverseIso`, and `IsLinearExtension`. |
| [`LexChainDecomp.lean`](LexChainDecomp.lean) | Mode 1 (`lexIncLT`, increasing-sequence lex) and Mode 2 (`lexWordLT`, genuine 0/1-word lex with `0 < 1`), exact reversal equivalence on equal-rank subsets (`lexIncLT_iff_lexWordLT_rev_of_card_eq`), single-element insertion lemmas, greedy `pickLexMin`, `extendChain`, and `lcd` partition theorem (`lcdAux_spec`, `lcd_mapChainDecomp`). |
| [`PeelBCDAllAD.lean`](PeelBCDAllAD.lean) | Complete unconditional repaired peel nested-BCD theorem for every `F(a, 2, 2, d)` (`a ≥ 1, d ≥ 1`): `PeelCoord` bijection, `card_orderIdeal_F_a22d`, `card_orderIdeal_F_k22k`, `unrepaired_step3_misses_point`, `exists_bcd_F_a22d_ge2`, `exists_bcd_F_a221`, `exists_bcd_F_1221`, `exists_bcd_and_ncd_F_a22d`, and `exists_bcd_and_ncd_F_k22k`. |
| [`HeadKernel.lean`](HeadKernel.lean) | Zero-Mathlib pure-kernel bitmask LCD evaluator (`checkAllM1`, `checkAllM2`, `checkFailsM1`, `checkFailsM2`, `runFullLCD`). |
| `HeadChunks/M1_01.lean` .. `M1_14.lean` & `M2_01.lean` .. `M2_14.lean` | 28 pure-kernel length-2 prefix chunks verifying `checkAllM1` and `checkAllM2` across all `16,451` linear extensions of `F(2, 1, 1, 1, 1, 1, 2)` via `by decide +kernel`. |
| [`HeadChunks.lean`](HeadChunks.lean) | Combines the 28 chunks into `headAllM1` and `headAllM2`. |
| [`HeadBridge.lean`](HeadBridge.lean) | Bitmask soundness proofs connecting `HeadKernel` to the project-local `OrderIdeal` (`Basic.lean`) and `lcd` (`LexChainDecomp.lean`) definitions built on Mathlib, exact `headFence` invariants (`105` ideals, rank sequence `[1,4,8,13,17,19,17,13,8,4,1]`, `16,451` linear extensions via certified ideal DP), soundness theorems `refutation_mode1_of_checkAllM1` / `refutation_mode2_of_checkAllM2`, MSS 6.2 survival witness (`headWitness_not_linearExtension`, `headWitness_mode1_scd_ncd`), and `F(3, 2, 2, 3)` Mode 1 vs. Mode 2 separation witnesses. |
| [`HeadCounterexample.lean`](HeadCounterexample.lean) | Assembles `HeadBridge` + `HeadChunks` into the headline theorems `headFence_refutation_mode1` and `headFence_refutation_mode2`. |
| [`Verify.lean`](Verify.lean) / [`VerifyDraft2.lean`](VerifyDraft2.lean) | Axiom verification hubs printing `#print axioms` for **517 explicitly listed declarations**; [`Sanity.lean`](Sanity.lean) checks **196 sanity theorems** separately. |

## English-to-Lean Theorem Mapping

| Claim / Source Statement (companion preprint and corrections) | Lean Declaration | Status |
|---|---|---|
| Every SCD is a BCD, TCD, and NCD; every BCD or TCD is an NCD | `FenceLexCounterexample.IsSCD.isBCD`, `IsSCD.isTCD`, `IsBCD.isNCD`, `IsTCD.isNCD`, `IsSCD.isNCD` | **100% Unconditional** (all finite posets) |
| Symmetry Lemma: on any finite poset with symmetric rank counts, `IsBCD ↔ IsSCD` and `IsTCD ↔ IsSCD` | `FenceLexCounterexample.isBCD_iff_isSCD_of_symmetric_ranks`, `isTCD_iff_isSCD_of_symmetric_ranks` | **100% Unconditional** (all finite posets) |
| Symmetric Peak Collapse: with symmetric ranks and unique middle peak `m` (`2m = \|V\|`), `IsNCD ↔ IsSCD` | `FenceLexCounterexample.isNCD_iff_isSCD_of_symmetric_peak` | **100% Unconditional** (all finite posets) |
| Mode 1 (increasing-sequence lex) is the exact reverse of Mode 2 (genuine 0/1-word lex with `0 < 1`) on equal-rank subsets (corrections #1 and #3) | `FenceLexCounterexample.lexIncLT_iff_lexWordLT_rev_of_card_eq` | **100% Unconditional** |
| Greedy `lcd mode P L` partitions `OrderIdeal P` into pairwise-disjoint saturated chains | `FenceLexCounterexample.lcd`, `lcdAux_spec`, `lcd_mapChainDecomp` | **100% Unconditional** |
| `\|L(F(2,1,1,1,1,1,2))\| = 105`, symmetric ranks `[1,4,8,13,17,19,17,13,8,4,1]`, all 4 chain-decomposition classes collapse, and `16,451` linear extensions | `FenceLexCounterexample.card_orderIdeal_headFence`, `rankCount_headFence`, `hasSymmetricRanks_headFence`, `headFence_equiv_cd_classes`, `card_linearExtension_headFence` | **100% Unconditional** (pure kernel) |
| **Headline Mode-1 Refutation :** `0/16,451` linear extensions of `F(2,1,1,1,1,1,2)` yield an SCD, BCD, TCD, or NCD under Elizalde–Sagan's printed reading (refuting Conjecture 4.6 / answering Question 4.6 "no") | `FenceLexCounterexample.headFence_refutation_mode1` | **100% Unconditional** (pure kernel, 14 chunks) |
| **Headline Mode-2 Refutation (corrections #1 and #3):** `0/16,451` linear extensions of `F(2,1,1,1,1,1,2)` yield an SCD, BCD, TCD, or NCD under the genuine 0/1-word reading | `FenceLexCounterexample.headFence_refutation_mode2` | **100% Unconditional** (pure kernel, 14 chunks) |
| **MSS Conjecture 6.2 Survival Witness at `headFence`:** non-linear-extension `[0,1,2,4,6,7,3,8,9,5]` yields a Mode-1 SCD & NCD (`19` chains) | `FenceLexCounterexample.headWitness_not_linearExtension`, `headWitness_mode1_scd_ncd` | **100% Unconditional** (pure kernel) |
| **Mode 1 vs. Mode 2 Separation at `F(3,2,2,3)` (corrections #1 and #3):** `\|L(F(3,2,2,3))\| = 97`; linear extension `[0,1,2,5,10,4,3,9,6,8,7]` gives a Mode-2 nested BCD (`16` chains); non-linear-extension `R₃` gives a Mode-1 nested BCD (`16` chains) | `FenceLexCounterexample.card_orderIdeal_f3223`, `f3223Mode2_isLinearExtension`, `f3223Mode2_bcd_ncd`, `f3223R3_not_linearExtension`, `f3223R3_mode1_bcd_ncd` | **100% Unconditional** (pure kernel) |
| Exact four-part fence ideal counts `\|L(F(a,2,2,d))\| = 5ad + 7a + 7d + 10` and `\|L(F(k,2,2,k))\| = 5k² + 14k + 10` | `FenceLexCounterexample.card_orderIdeal_F_a22d`, `card_orderIdeal_F_k22k` | **100% Unconditional** (`∀ a d : ℕ`) |
| Step-3 gap in unrepaired peel BCD (correction #2): when `d ≥ a + 2`, omitting hook `i = a + 1` leaves `(a + 1, (0, cVM1))` uncovered | `FenceLexCounterexample.unrepaired_step3_misses_point` | **100% Unconditional** (`∀ a d, a + 2 ≤ d`) |
| **Headline All-`(a, d)` Repaired Peel Nested-BCD Theorem (correction #2):** every `F(a, 2, 2, d)` (`a ≥ 1, d ≥ 1`) admits a nested BCD, settling Conjecture 1.5 for the entire two-parameter family (and all `F(k, 2, 2, k)`, `k ≥ 1`) | `FenceLexCounterexample.exists_bcd_and_ncd_F_a22d`, `exists_bcd_and_ncd_F_k22k` | **100% Unconditional** (`∀ a d ≥ 1`) |

## Trust Boundary & Honest Scope

1. **Mechanically Verified in Lean 4's Pure Kernel (`517` declarations explicitly listed in `Verify.lean` / `VerifyDraft2.lean` and `196` separately checked sanity theorems in `Sanity.lean`, `allow_native_decide: false`):**
   - `Solution.lean` and the audited `FenceLexCounterexample` library use standard 3 axioms only (`propext`, `Classical.choice`, `Quot.sound`) with **zero** `sorry`, `admit`, custom `axiom`, `opaque`, `unsafe`, `implemented_by`, `@[extern]`, `partial`, `native_decide`, `set_option`, or compiler warnings across all `228` receipt-tracked library `.lean` files (`FenceLexCounterexample.lean` plus `227` submodules; `230` `.lean` files total including `Challenge.lean` and `Solution.lean`), while `Challenge.lean` holds the `88` intentional Palomar Comparator `sorry` placeholders (checked by Palomar Comparator after submission).
   - All finite exhaustive checks formalised in this repository — including all `16,451 × 2 = 32,902` linear-extension evaluations at `F(2, 1, 1, 1, 1, 1, 2)`, the `0/12,000` Mode-1 refutation (`f3223_refutation_mode1`) and `598/12,000` Mode-2 count (`f3223_mode2_bcd_count`) at `F(3, 2, 2, 3)`, the exhaustive `2 ≤ n ≤ 10` census across all `511` compositions in both modes (`census_mode1_n2_10`, `census_mode2_n2_10`, including all `13` Mode-2 failures through `n = 10`), the `16,451`-extension Mode-1 diagnostics (`headFence_mode1_diagnostics`), `499` verified Mode-1 and `485` verified Mode-2 passing witnesses at `n = 11` (`census_mode1_n11_passing`, `census_mode2_n11_passing`, establishing passing lower bounds `≥ 499` and `≥ 485`, equivalently failure upper bounds `≤ 13` and `≤ 27`), and the named `n = 11` Mode-1 refutation `f311113_refutation_mode1` — run inside Lean 4's pure kernel via `by decide +kernel`, with proved mathematical soundness bridges (`HeadBridge.lean`, `MaxLeanBridge.lean`) tying every bitmask computation back to the project-local `OrderIdeal`, `IsLinearExtension` (`Basic.lean`), and `lcd` (`LexChainDecomp.lean`) definitions built on Mathlib.
   - The all-`(a, d)` peel nested-BCD theorem `exists_bcd_and_ncd_F_a22d` is proved symbolically for all `a ≥ 1, d ≥ 1` with no upper cutoff and no unproved computational hypotheses.
2. **Outside the Lean Formalization (Cited as External Computational / Open):**
   - In Proposition 9 (the externally reported exact `n = 11` census: `13` Mode-1 and `27` Mode-2 failures), pure-kernel Lean 4 proves passing lower bounds (`≥ 499` Mode-1 and `≥ 485` Mode-2 passing compositions, equivalently failure upper bounds `≤ 13` and `≤ 27`) together with two named Mode-1 refutations (`F(3, 2, 2, 3)` and `F(3, 1, 1, 1, 1, 3)`); the remaining `38` unnamed `n = 11` refutations (`11` unnamed Mode-1 and `27` Mode-2 failures across `3,037,595` linear extensions) are external C/Python census counts reported in the companion verification archive (https://mathdiscoveries.org/results/fence-lattice-chain-decompositions) and not replayed by this standalone Lean package.
   - The general-`k` (`k ≥ 3`) LCD conjectures in the companion preprint (that no linear extension of `F(k, 2, 2, k)` yields a Mode-1 BCD, and that the non-linear-extension labeling `R_k` always yields a Mode-1 nested BCD) remain open conjectures for general `k`; the unconditionally proved all-parameter theorem is the all-`(a, d)` repaired peel nested BCD (`exists_bcd_and_ncd_F_a22d`).

## Verification Receipt

- **Gate record:** pure-kernel gate record `FenceLexCounterexample/receipt.json`
- **Status:** `PASS` (`allow_native_decide: false`, `source_files: 228`, `declarations_verified: 517`)
- **`axioms_stdout_sha256`:** `1d3e471776c9c362e2b7cb55ee9cb4f32a6feebb1f246b334da8ade6669852f9`

```bash
lake build FenceLexCounterexample FenceLexCounterexample.Verify
```
