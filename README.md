# Finite Cyclic Covers of the Möbius Group Amalgamate Freely over Rotations

Lean 4 formalization of the main theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25136766](https://doi.org/10.5281/zenodo.25136766)).

Lift Möbius transformations of the unit disk to the circle through the coverings $`v\mapsto v^m`$. If the degrees of consecutive lifts differ and no lift is a rotation, can the composition of one or more lifts be a rotation? The answer is no, also when the same degree occurs many times.

## The objects

For $`m\ge1`$ let $`G_m`$ be the group of all continuous circle maps $`f`$ with

```math
f(v)^m=M(v^m)\quad(v\in S^1),\qquad M\in\mathrm{Aut}(\mathbb D).
```

Each of them is an orientation preserving real analytic diffeomorphism of the circle, and every $`G_m`$ contains the group $`\mathbb T`$ of rotations. On the line let $`P`$ be the universal covering group of $`\mathrm{PSL}(2,\mathbb R)`$, realized by all lifts of $`G_1`$, and let $`A_\Lambda`$ be the group of all maps $`x\mapsto\lambda x+t`$ with $`\lambda`$ in a group $`\Lambda`$ of positive rational numbers and $`t\in\mathbb R`$.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has the definitions and fourteen theorems. It imports Mathlib only. The library in `lean/MobiusLifts/` proves them, and [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean) collects them.

| Paper | Lean | Result | Proof uses facts on curves |
| --- | --- | --- | --- |
| Theorem 1.1 | `theorem_1_1_circle_amalgam` | the natural homomorphism from the free product of all $`G_m`$, amalgamated over $`\mathbb T`$, to the diffeomorphisms of the circle is injective | yes |
| Section 1 | `theorem_1_1_reduced_word_equiv` | this is equivalent to the statement on words: no nonempty reduced word acts as a rotation | no |
| Section 1 | `corollary_tsuboi_q86` | two different levels generate their free product amalgamated over rotations, Question 8.6 of Tsuboi | yes |
| Theorem 1.2 | `theorem_1_2_line_action` | the homomorphism from $`P*_{\mathbb R}A_\Lambda`$ to the diffeomorphisms of the line is injective for every group $`\Lambda`$ of positive rational numbers | yes |
| Section 1.1 | `corollary_kmm_injective` | the case $`\Lambda=\langle2,3\rangle`$, the map of Kitano, Mitsumatsu and Morita | yes |
| Section 8 | `corollary_8_unique_reduced_word` | reduced words are unique up to rotations between the letters | yes |
| Example 2.1 | eight theorems `example_2_1_...` | for levels (2, 4, 2) with two different parameters at level 2 the four outputs at $`x=1`$ lie on two curves, each of degree 2 | no |

**No hypothesis from the literature.** The proofs of five of the theorems use textbook facts on smooth projective curves over $`\mathbb C`$. The library proves these facts too:

1. the places of a function field of one variable over $`\mathbb C`$, with their valuations and residue field $`\mathbb C`$,
2. finite fibres of a nonconstant function, with ramification indices that add up to the degree, and finitely many ramified places,
3. the Riemann-Hurwitz formula for maps to the projective line,
4. finitely many automorphisms if the genus is at least 2.

The theory behind them is the one of function fields in the public library [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (release v4.35.0+patch1, Apache License 2.0), which this project uses like Mathlib, as a dependency at a fixed commit. `lean/MobiusLifts/Proofs/CurveTheory.lean` derives the four facts from it.

The footnote on Lean in the paper describes v2 of this repository, which had these facts as hypotheses of the theorems. The present version proves them.

**Not compared:** the steps of the proof of Theorem 1.1 (Lemmas 3.1 to 3.3, Corollary 3.4, Lemma 4.1, Proposition 5.1). The library proves what the proof here uses of them. Not formalized are the surjectivity and the lifting of germs in Lemma 3.1 and the exact ramification and genus in Lemma 3.3. Lemma 3.2 and Proposition 5.1 have the induction hypothesis of the proof as a hypothesis, the circle theorem for fewer levels. The genus part of Lemma 3.3, Corollary 3.4 and Proposition 5.1 use the facts on curves.

The guide in the folder [`lean`](lean/README.md) explains the definitions, the conditions of each theorem and how the proof goes.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
