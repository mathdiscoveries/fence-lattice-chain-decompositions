# Fence Posets and Lexicographic Chain Decompositions: A 10-Element Counterexample and Nested $F(a, 2, 2, d)$ Chains

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization covering **6 of 7 main results (86%)** and **all 6 of 6 abstract claims (100%)** unconditionally in pure-kernel Lean 4, together with Lean-verified upper bounds and two named Mode-1 refutations for Proposition 9 (the exact $n = 11$ census, `lean_plus_cert`): **88 compared theorems** in `Challenge.lean` / `Solution.lean` (`224` Lean modules; `514` axiom-audited public declarations in the companion manuscript's verification archive at mathdiscoveries.org, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/fence-lattice-chain-decompositions
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

> **Metric transparency note:** Of the `88` entries in `comparator.json`, **81** are substantive compared mathematical theorems and **7** are structure/definition-field proof obligations required by `Challenge.lean` definitions (e.g., symmetry, looplessness, or equivalence inverse fields).

## Highlights

- **Counterexample to Elizalde--Sagan Conjecture/Question 4.6 (`headFence_refutation_mode1`, `headFence_refutation_mode2`):** Across all $16{,}451$ linear extensions of the $10$-element fence $F(2,1,1,1,1,1,2)$ ($105$ ideals, symmetric rank sequence $1,4,8,13,17,19,17,13,8,4,1$), the greedy lexicographic chain decomposition fails to be an SCD, BCD, TCD, or NCD under both Mode 1 (printed increasing-sequence reading) and Mode 2 (genuine $0/1$-word reading, $0 < 1$).
- **Conjecture 6.2 survival witness (`headWitness_not_linearExtension`, `headWitness_mode1_scd_ncd`):** An explicit non-linear-extension labeling $L_{\mathrm{wit}}$ of $F(2,1,1,1,1,1,2)$ yields a $19$-chain Mode-1 SCD and NCD.
- **All-$(a, d)$ nested BCD theorem (`exists_bcd_and_ncd_F_a22d`, `card_orderIdeal_F_a22d`):** For every $a \ge 1$ and $d \ge 1$, $|L(a, 2, 2, d)| = 5ad + 7a + 7d + 10$ and a repaired peel hook-grid proof constructs a bottom-centered nested chain decomposition, settling McConville--Sagan--Smyth Conjecture 1.5 for the entire two-parameter family $F(a, 2, 2, d)$.
- **Mode-1 vs. Mode-2 separation (`paper_prop_f3223_sep`, `f3223_refutation_mode1`, `f3223_mode2_bcd_count`, `f3223Mode2_bcd_ncd`):** On $F(3, 2, 2, 3)$ ($97$ ideals, $12{,}000$ linear extensions), $0$ linear extensions yield a Mode-1 BCD whereas exactly $598$ yield a Mode-2 BCD (witnessed by a $16$-chain Mode-2 nested BCD).
- **Exhaustive $n \le 10$ census, $16{,}451$-extension diagnostics, and $n = 11$ upper bounds (`paper_prop_census_n10_diag`, `census_mode1_n2_10`, `census_mode2_n2_10`, `headFence_mode1_diagnostics`, `census_mode1_n11_passing`, `census_mode2_n11_passing`, `f311113_refutation_mode1`, `theorem12_interlacing_n2_11`):** Classifies all $511$ compositions for $2 \le n \le 10$ in both modes, certifies the exact off-center and chain-count histograms on $F(2,1,1,1,1,1,2)$ (every extension leaves at least $2$ chains off center), verifies all $499$ Mode-1 and $485$ Mode-2 passing compositions at $n = 11$, and certifies Oğuz--Ravichandran Theorem 1.2 rank interlacing across all $1{,}023$ compositions with $2 \le n \le 11$.

## Verification

```sh
lake build Challenge Solution
```

General Conjectures 1.5 and 6.2 of McConville, Sagan, and Smyth (2021) remain open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Sergi Elizalde, Bruce E. Sagan**, *"Partial rank symmetry of distributive lattices for fences"* ([arXiv:2201.03044](https://arxiv.org/abs/2201.03044), [doi:10.1007/s00026-022-00600-8](https://doi.org/10.1007/s00026-022-00600-8)) — Poses Conjecture/Question 4.6 on linear-extension lexicographic chain decompositions of fence lattices. Preprint: https://arxiv.org/abs/2201.03044 (arXiv:2201.03044).
- **Thomas McConville, Bruce E. Sagan, Clifford Smyth**, *"On a rank-unimodality conjecture of Morier-Genoud and Ovsienko"* ([arXiv:2008.13232](https://arxiv.org/abs/2008.13232), [doi:10.1016/j.disc.2021.112483](https://doi.org/10.1016/j.disc.2021.112483)) — Formulates Conjectures 1.4, 1.5, and 6.2 and introduces greedy lexicographic chain decompositions. Preprint: https://arxiv.org/abs/2008.13232 (arXiv:2008.13232).
- **Ezgi Kantarci Oguz, Mohan Ravichandran**, *"Rank polynomials of fence posets are unimodal"* ([doi:10.1016/j.disc.2022.113218](https://doi.org/10.1016/j.disc.2022.113218)) — Proves rank unimodality and interlacing of fence ideal lattices (Theorem 1.2 of Elizalde-Sagan).
