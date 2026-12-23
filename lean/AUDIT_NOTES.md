# Notes on scope

## Assumptions

No file declares an axiom, and no compared theorem has a hypothesis from the literature.

**The facts on curves.** The proofs of `theorem_1_1_circle_amalgam`, `corollary_tsuboi_q86`, `theorem_1_2_line_action`, `corollary_kmm_injective` and `corollary_8_unique_reduced_word` use a record `CurveTheory Ω` with four textbook facts on function fields of one variable over ℂ. `CurveFacts.curveTheoryHyp` proves that it exists: the places of L over ℂ with their normalized valuations, the genus of L and the usual ramification indices are such data. The theory behind it is the one of [Tau Ceti](https://github.com/TauCetiProject/TauCeti), a dependency at a fixed commit. [WHAT_TO_READ.md](WHAT_TO_READ.md) names the sources of the four facts in the literature.

**What is proved here.** The facts speak about function fields only. The step from words of circle maps to function fields, the bounds for the genera and the induction on paths are proved here.

## Conventions

- **Order of a word.** The product `f_r * ... * f_1` applies `f_1` first. In Lean it is the product of the reversed list.
- **Groups.** The groups $G_m$ are subgroups of the diffeomorphisms of the circle, and their elements are given by the existence of M, which is then unique. P and $A_\Lambda$ are subgroups of the diffeomorphisms of the line.
- **Amalgam.** Mathlib's `Monoid.PushoutI` identifies the images of the common subgroup in all factors. The common subgroup is the circle group for Theorem 1.1 and the additive group ℝ for Theorem 1.2.
- **Closed paths.** In Example 2.1 a path is a continuous map on [0, 1], and a solution along it is a continuous function w on [0, 1].

## Default values

Lean gives a value to every expression, for example 0 to $x/0$. The statements avoid these cases:

- **Disk automorphisms.** $1+\bar az\ne0$ for $|a|<1$ and $|z|\le1$, so the quotient has its usual meaning on the closed disk. In `example_2_1_maps` and `example_2_1_elimination` the variable is any complex number, and there the denominators are assumed to be different from 0. In `example_2_1_fiber_at_one` the denominators are not 0 for the solutions in question.
- **The lift of Example 2.1.** `dpPrincipalLift` uses the argument of $1+bv^m$, which has positive real part because $|b|<1$.
- **Orders at a place.** The order of the element 0 has no meaning. The properties of `CurveTheory` that name an order are for elements different from 0, or do not depend on this value.
- **Degrees.** L is finite over ℂ(x) for every nonconstant x, so $[L:\mathbb C(x)]$ is the usual degree.
- **The formula for the degree.** The levels are at least 1, so the greatest common divisors are not 0. For the empty list `dpFormula31` is 1, and only the list (2, 4, 2) occurs.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
