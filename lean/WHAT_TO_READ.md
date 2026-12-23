# What to read

This guide explains what the Lean files prove about *Finite Cyclic Covers of the Möbius Group Amalgamate Freely over Rotations* and where to look.

## The short version

1. All definitions of the compared theorems are in `MobiusLifts/Core.lean`.
2. `RegistryChallenge.lean` has the same definitions and the fourteen theorems with open proofs.
3. `MobiusLifts/Paper/Statements.lean` has these theorems and the steps of the proof, under the numbers of the paper. The proofs are in `MobiusLifts/Proofs/`.

To trust the result, read `RegistryChallenge.lean`. Lean checks the rest.

## The definitions

- **Disk automorphisms.** `DiskAut` is $\mathrm{Aut}(\mathbb D)$. An element is a rotation ζ and a shift a in the disk, for the map $z\mapsto\zeta(z+a)/(1+\bar az)$. The product is the composition.
- **Diffeomorphisms.** `DiffOmegaPosR` is the group of increasing real analytic bijections of ℝ with real analytic inverse. `DiffOmegaPosCircle` is the group of bijections of the circle that have such a map as a lift.
- **Lifts.** `IsContinuousLift m M f` says that f is continuous with $f(v)^m=M(v^m)$. `liftGroup m` is $G_m$, and `rotationGroup` is the group 𝕋 of rotations.
- **Amalgams.** `circleAmalgam` is the free product of all $G_m$ with 𝕋 identified, by Mathlib's `Monoid.PushoutI`, and `circleAmalgamHom` is the natural homomorphism to the diffeomorphisms. `circleAmalgamSub S` and `circleAmalgamSubHom S` are the same for the levels in a set S.
- **The line.** `universalCoverPSL2R` is P, all maps in `DiffOmegaPosR` that commute with $x\mapsto x+1$ and are lifts of an element of $\mathrm{Aut}(\mathbb D)$ under $x\mapsto e^{2\pi ix}$. `affineGroup Λ` is $A_\Lambda$, `lineAmalgamHom Λ` is the homomorphism of Theorem 1.2, and `kmmSubgroup` is $\langle2,3\rangle$.
- **Example 2.1.** `dpFormula31` is the quotient of the product of the levels by the product of the greatest common divisors of neighbours. `mapA`, `mapB`, `mapC` are the three automorphisms, `factorPlusC` and `factorMinusC` the two quadratic expressions, `rootU` and `rootV` the points u and v.

## The facts on curves, which are proved too

The proofs of five theorems use textbook facts on smooth projective curves over ℂ. No compared theorem mentions them. `MobiusLifts/Defs/CurveInterface.lean` states them for function fields: `IsFunctionField1 L` says that L is a function field of one variable over ℂ, and `CurveTheory Ω` is a record with the facts on all such fields L inside Ω. For every L it has a set of places, a genus, the order and the value of an element at a place, and ramification indices. The properties are:

| Part | Content | Source in the literature |
| --- | --- | --- |
| 1 | the order at a place is a valuation that is trivial on ℂ, and every element without a pole there has exactly one value in ℂ | Stacks Project, Section 53.2 |
| 2 | the fibres of a nonconstant x are finite, the ramification indices in a fibre add up to $[L:\mathbb C(x)]$, and only finitely many places ramify | Stacks Project, Remark 15.113.6 (tag 09E8), with residue degrees 1 over ℂ. Lemma 53.12.4 (tag 0C1F) for the ramified places |
| 3 | $2g-2=-2[L:\mathbb C(x)]+\sum(e_P-1)$, the Riemann-Hurwitz formula for a map to the projective line | Oort, *The Riemann-Hurwitz formula*, Theorem 1.1. Also Stacks Project, Lemma 53.12.4 (tag 0C1F) |
| 4 | L has only finitely many automorphisms over ℂ if $g\ge2$ | Oort, Theorem 1.5, with the bound $84(g-1)$ of Hurwitz in Theorem 1.6 |

`MobiusLifts/Proofs/CurveTheory.lean` proves that such a record exists for every algebraically closed field Ω over ℂ (`CurveFacts.curveTheoryHyp`). The theory of function fields is the one of the public library [Tau Ceti](https://github.com/TauCetiProject/TauCeti): places, the fundamental identity for finite extensions, the Hurwitz genus formula and the finiteness of the automorphism group. It is a dependency of this project beside Mathlib, at the commit `040e460d13a512f97280ca701265d75f71114490` (release v4.35.0+patch1, Apache License 2.0). `RegistryChallenge.lean` does not import it.

## The theorems and their conditions

| Paper | Lean | File of the proof | Conditions to know |
| --- | --- | --- | --- |
| Theorem 1.1 | `theorem_1_1_circle_amalgam` | `CircleAmalgam` | uses the facts on curves. All levels $m\ge1$ at once |
| Section 1 | `theorem_1_1_reduced_word_equiv` | `AmalgamCore` | an equivalence. The product is composed from right to left |
| Section 1, Question 8.6 of Tsuboi | `corollary_tsuboi_q86` | `AmalgamCore` | uses Theorem 1.1. Two different levels |
| Theorem 1.2 | `theorem_1_2_line_action` | `LineAction` | uses Theorem 1.1. Every group Λ of positive rational numbers |
| Section 1.1 | `corollary_kmm_injective` | `LineAction` | the case of Theorem 1.2 for ⟨2, 3⟩ |
| Section 8 | `corollary_8_unique_reduced_word` | `AmalgamCore` | uses Theorem 1.1. Both words reduced, equal up to a rotation on each side |
| Example 2.1 | `example_2_1_dp_formula_31`, `example_2_1_maps`, `example_2_1_elimination`, `example_2_1_quadratics_distinct_irreducible`, `example_2_1_discriminant_not_square`, `example_2_1_fiber_at_one` | `Example21` | the fractions and the elimination are stated where the denominators are not 0 |
| Example 2.1, Figure 1 | `example_2_1_loop_orbit_separation`, `example_2_1_figure_1_loop_swap` | `ExampleSplit`, `ExampleSplitMonodromy` | closed paths from $x=1$ and continuous solutions along them |

## How the proof goes

1. **Words.** The amalgam embeds if and only if no nonempty reduced word acts as a rotation. This is the normal form theorem of amalgams in Mathlib.
2. **Curves.** A relation is cut at every letter of its smallest level a. The words between two cuts define function fields, generated by the two end coordinates to the power a. A ramification count gives lower bounds for their genera.
3. **Finiteness.** The field that belongs to the whole relation has genus at least 2, so it has only finitely many automorphisms. A shortest arc of the relation that generates this field gives automorphisms at both of its ends.
4. **Paths.** An induction on the length of a path shows that two such automorphisms generate an infinite group. This contradicts step 3.
5. **The line.** Finitely many positive rational scales have a common denominator. In a suitable variable $e^{2\pi icx}$ a word on the line becomes a word of circle lifts, and Theorem 1.1 applies.
6. **The example.** Everything follows from explicit fractions, an irreducibility argument over ℂ(x), and one explicit closed path.

## What is not covered

- **In the library, not compared:** Lemmas 3.1 to 3.3, Corollary 3.4, Lemma 4.1 and Proposition 5.1, which are steps of the proof of Theorem 1.1, the example of Section 7 and the remark on irrational scales in Section 8. The genus part of Lemma 3.3, Corollary 3.4 and Proposition 5.1 are proved for a given `CurveTheory Ω`. Lemma 3.2 and Proposition 5.1 have the induction hypothesis of the proof of Theorem 1.1 as a hypothesis, the injectivity for fewer levels.
- **Not formalized:** the surjectivity and the lifting of germs in Lemma 3.1, and the exact ramification and genus in Lemma 3.3. The proof here uses an inequality instead.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
