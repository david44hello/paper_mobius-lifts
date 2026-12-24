<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_mobius-lifts/
<!-- LIVE-LINKS-END -->

# Finite cyclic covers of the Möbius group amalgamate freely over rotations

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mobius-lifts).

Forty-one mapped claims are formalized in Lean 4 with zero custom postulates and only Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`). Of the 41 mapped declarations, 33 take no curve-theory input. Four of these deduce consequences from circle injectivity: Theorem 1.2 for positive rational slope subgroups (`theorem_1_2_line_action_of_circle`) and its specialization to the Kitano–Mitsumatsu–Morita map (9) (`corollary_kmm_injective_of_circle`), together with the separate circle consequences Tsuboi Question 8.6 (`corollary_tsuboi_q86_of_circle`) and full reduced-word uniqueness (`corollary_8_unique_reduced_word_of_circle`); injectivity for arbitrary positive real slope subgroups remains open. Lemma 3.2 (`lemma_3_2_intermediate_powers`) assumes injectivity on the smaller set of levels. The remaining eight use explicit curve theory (`CurveTheory` in `MobiusLifts/Defs/CurveInterface.lean`, lines 31–88, and the abbreviation `CurveTheoryHyp` in `MobiusLifts/Paper/Statements.lean`, lines 36–37, citing Oort [refereed], the Stacks Project, and the manuscript reference Farkas–Kra [refereed]): Theorem 1.1 (`theorem_1_1_circle_amalgam`), Tsuboi Question 8.6 (`corollary_tsuboi_q86`), Theorem 1.2 (`theorem_1_2_line_action`), the Kitano–Mitsumatsu–Morita map (9) (`corollary_kmm_injective`), Lemma 3.3 (`lemma_3_3_gap_genus_and_branch_values`), Corollary 3.4 (`corollary_3_4_adjacent_gaps`, `corollary_3_4_gap_strict_gt_endpoint`), and Proposition 5.1 (`proposition_5_1_path`). Among them Proposition 5.1 also assumes the smaller-set induction hypothesis. The circle proof supplies that induction hypothesis internally. Example 2.1 (`example_2_1_quadratics_distinct_irreducible`, `example_2_1_loop_orbit_separation`, `example_2_1_figure_1_loop_swap`) is proved without curve-theory input, with the loop statements proved as continuous branch endpoint separation along each quadratic factor and explicit continuous loop exchange (`u -> -v` and `-u -> v`), matching the local simple-root holomorphic interpretation without claiming general analytic-continuation machinery. Two background sub-claims (`C09b` and `C12a2`) are marked `not formalized` in `CLAIM_MAP.tsv`.

The [reading guide](WHAT_TO_READ.md) gives the exact assumptions, citations, and proof-method notes and points to each proof.

## How to verify

Install Git, Python 3, and elan. Run the following command from the `lean/` directory.

```sh
./scripts/check.sh
```

The command checks the frozen definition hashes, scans the sources, builds the project, and verifies `AUDIT.md` against Lean's axiom reports. Its last line is

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
