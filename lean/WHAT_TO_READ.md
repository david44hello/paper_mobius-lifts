# What to Read — Proof Guide

This guide summarizes the Lean 4.35 formalization of *Finite cyclic covers of the Möbius group
amalgamate freely over rotations* (Dave Goel, `v1.00`, commit
`e1e2b6d1f82405f4bf274ed0b3ac16319df3beae`), how the 41 mapped declarations in
`MobiusLifts/Paper/Statements.lean` correspond to the paper, what each declaration takes as given,
and how to inspect and verify the release.

## 1. Entry Points for Readers

1. **`MobiusLifts/Paper/Statements.lean`** — All `41` mapped statements corresponding to the `41`
   formalized rows of `CLAIM_MAP.tsv` (`33 PROVED`, `4 PROVED GIVEN CurveTheoryHyp`,
   `4 PROVED GIVEN CurveTheory`; zero `sorry` in `lean/`).
2. **`MobiusLifts/Defs/`** (hash-locked in `FROZEN_STATEMENTS_SHA256SUMS`):
   - `DiskAut.lean` — `Aut(𝔻)` with group structure, `evalC`, `evalDisc`, `evalCircle`,
     circle reflection `reflect`, Poincaré distance `hypDist`, and displacement `displacement`.
   - `CircleLine.lean` — `DiffOmegaPosR`, `DiffOmegaPosCircle`, `IsContinuousLift`, `liftGroup m`,
     `circleAmalgamHom`, `circleAmalgamSubHom`, `universalCoverPSL2R`, `affineGroup`,
     `lineAmalgamHom`, and `kmmSubgroup`.
   - `Example21.lean` — Parameters `(1/2, -1/4, i/2)`, projected maps `A, B, C`, Dalthorp–Pickrell
     formula `(3.1)` (`dpFormula31`), principal lifts (`dpPrincipalLift`), quadratic factors
     `quadPlus`/`quadMinus`, roots `rootU`/`rootV`, and `branchLocus`.
   - `CurveInterface.lean` — Minimal textbook `CurveTheory Ω` interface (lines 31–88: `Place`,
     `genus`, `ord`, `valAt`, `ramIdx`, `fiber_sum_ramIdx`, `riemann_hurwitz`, `hurwitz_finite`)
     and `IsFunctionField1`.
   - `PathDefs.lean` — `DiskAut.evalField`, `ChainWord`, `IsChainTuple`, `IsFold`, `foldFromGap`,
     `dispList`, `GapInField`, `EndAction`, and `PathData`.
3. **`CLAIM_MAP.tsv` & `PROOF_STEPS.tsv`** — Claim and proof-step map between
   `Goel_Mobius_lifts.tex` and the Lean declarations (`33 PROVED`, `4 PROVED GIVEN CurveTheoryHyp`,
   `4 PROVED GIVEN CurveTheory`, `2 not formalized`: `C09b` and `C12a2`).
4. **`PrintAxioms.lean` & `comparator/Challenge.lean`** — `PrintAxioms.lean` prints exact types
   and kernel dependencies for nine headline theorems (`lake env lean PrintAxioms.lean`);
   `scripts/audit.py` and full verification cover all `41` mapped declarations.
   `comparator/Challenge.lean` reproduces all `41` theorem statements verbatim with intentional
   open proofs and zero proof-module imports (importing the five shared definition modules at
   lines 6–10).
5. **`AUDIT.md` & `AUDIT_NOTES.md`** — Machine-verified kernel dependency table (`audit.py`) and
   detailed scope, citation, and proof-method notes.

## 2. Headline Results and Explicit Assumptions

Zero custom postulates exist in `lean/`. Every mapped declaration uses only Lean's three standard
kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

Of the 41 mapped declarations, 33 take no curve-theory input. Four of these deduce consequences
from circle injectivity. Lemma 3.2 assumes injectivity on the smaller set of levels. The remaining
eight use explicit curve theory. Among them Proposition 5.1 also assumes the smaller-set induction
hypothesis. The circle proof supplies that induction hypothesis internally.

- **Example 2.1 & Figure 1 (`C08a–C08h`, `PROVED`, no curve-theory input):**
  Dalthorp–Pickrell formula `(3.1)` equals `4` on `(2, 4, 2)` (`C08a`), the elimination quartic
  factors into two distinct irreducible quadratics of exact degree `2` over `ℂ(X)` (`C08b–C08e`),
  the fiber at `x = 1` consists of `{u, -u, v, -v}` with principal lifts `(1, 1, u)` (`C08f`),
  `C08g` proves continuous branch endpoint separation (for any continuous loop at `1` avoiding
  `{0, ±i/√2}` and any continuous solution `w` along it, `w` stays on its quadratic factor and
  ends in `{u, -v}` when starting at `u`, or in `{-u, v}` when starting at `-u`), and `C08h`
  constructs an explicit continuous loop avoiding the larger `branchLocus` exchanging `u → -v` and
  `-u → v`. These continuous branch statements match the paper's simple-root local holomorphic
  branch interpretation without claiming general formal analytic-continuation machinery.
- **Line-action reduction and separate circle-injectivity consequences (`C06a`, `C07a`, `C04a`,
  `C22`, `PROVED`, conditional on circle injectivity alone with no curve-theory input):**
  - **Line-action reduction (`C06a`, `theorem_1_2_line_action_of_circle`) and its specialization
    (`C07a`, `corollary_kmm_injective_of_circle`):** for every positive rational slope subgroup
    `Λ ≤ ℚ_{>0}`, `P ∗_ℝ A_Λ → Diff^ω_+(ℝ)` is injective given circle injectivity, specializing to
    the Kitano–Mitsumatsu–Morita map `(9)` for `Z_{(2,3)} = ⟨2, 3⟩` (`C07a`).
  - **Separate consequences of circle injectivity (`C04a`, `C22`):** Tsuboi's Question 8.6 for any
    two distinct levels (`C04a`, `corollary_tsuboi_q86_of_circle`) and full uniqueness of
    right-to-left reduced expressions up to intermediate rotations (`C22`,
    `corollary_8_unique_reduced_word_of_circle`) follow directly from circle injectivity.
  - **Real and irrational slopes (`C05`, `C23`, `C24`):** for every positive real slope subgroup
    `Λ ≤ ℝ_{>0}`, `A_Λ ∩ P = ℝ` (`C05`); irrational slopes admit no positive common scale (`C23`);
    and `exp(2πix), exp(2πiqx)` satisfy no nonzero polynomial relation over `ℂ` (`C24`).
    **Injectivity of the line amalgam for arbitrary positive real slope subgroups remains open**
    (TeX lines 985–988).
- **Circle amalgam and curve-theory results (`C02`, `C04b`, `C06b`, `C07b`,
  `PROVED GIVEN CurveTheoryHyp`; `C12b`, `C13a`, `C13b`, `C19`, `PROVED GIVEN CurveTheory`):**
  Theorem 1.1 (`C02`, `theorem_1_1_circle_amalgam`: `∗_{𝕋, m ≥ 1} G_m → Diff^ω_+(S¹)` is injective)
  and its direct corollaries (`C04b`, `C06b`, `C07b`) are proved from Lean's three standard axioms
  and the explicit textbook curve-theory hypothesis (`CurveTheory` in
  `MobiusLifts/Defs/CurveInterface.lean`, lines 31–88, and the abbreviation `CurveTheoryHyp` in
  `MobiusLifts/Paper/Statements.lean`, lines 36–37, capturing smooth projective models of
  one-variable function fields over `ℂ`, discrete valuations with residue field `ℂ`, fiber degree
  sums, Riemann–Hurwitz to `ℙ¹`, and Hurwitz finiteness of `Aut_ℂ(L)` for genus `≥ 2`; citing
  F. Oort, *The Riemann–Hurwitz Formula*, pp. 568–569 Thms 1.1 & 1.5, §3.1 p. 580, §4.1 p. 581
  [refereed, statement-level verified]; The Stacks Project, §53.2 Thm 53.2.6 & Lem 53.2.8
  [tag `0BXX`], §53.12 [tag `0C1B`], and Rem. 15.113.6 [tag `0EXQ`] (statement-level
  verified]; and the manuscript reference H. M. Farkas & I. Kra, *Riemann Surfaces*, 2nd ed.,
  GTM 71, Springer, 1992, Ch. I & V.1.3 [refereed, edition and contents verified]). The interface
  mentions no paper-specific objects.

## 3. Proof Architecture (`MobiusLifts/Proofs/`, 14 Modules)

| Module | Sections / Claims Covered | Premise / Status |
| --- | --- | --- |
| `CircleLift.lean` | §1 lift existence, cardinality `m`, rotation criterion, Lemma 3.1 (`C01a–C01c`, `C09a`) | `PROVED` (no curve input) |
| `AmalgamCore.lean` | `PushoutI` normal-word engines, cyclic reduction, finite-support reduction (`C03`; plus `C04a`, `C22` conditional on circle injectivity) | `PROVED` (no curve input) |
| `LineAction.lean` | §1.1, §7 & §8 rotation lifts, `A_Λ ∩ P = ℝ`, denominator clearing, §7 example, irrational no-common-scale (`C01d`, `C05`, `C21`, `C23`; plus `C06a`, `C07a` conditional on circle injectivity) | `PROVED` (no curve input) |
| `ExampleSplit.lean`, `ExampleSplitMonodromy.lean`, `Example21.lean` | §2 & Figure 1 algebra, irreducibility, fiber at `1`, continuous branch endpoint separation & explicit loop exchange (`C08a–C08h`) | `PROVED` (no curve input) |
| `DiskEngines.lean` | §3.3 reflection, §5.1–5.2 barycenter & two rotations, §5.5 hyperbolic cosine rule (`C11`, `C15`, `C16a–C16b`, `C18a`) | `PROVED` (no curve input) |
| `PeakEisenstein.lean` | §3.3 peak-curve degree `B` via Eisenstein's criterion & Gauss's lemma (`C12a`) | `PROVED` (no curve input) |
| `UltrafilterField.lean` | §3.2 ultrafilter-germ field `UFAlg`, Lemma 3.2 intermediate powers (`C10`, assumes smaller-level-set IH `hIH`), §5.5 `dispList` finiteness | `PROVED` (no curve input; `C10` takes `hIH`) |
| `GapGenus.lean` | Function-field finiteness over any transcendental, rational genus `0`, Lemma 3.3, Corollary 3.4 (`C12b`, `C13a`, `C13b`) | `PROVED GIVEN CurveTheory` |
| `KummerEndAction.lean` | §4 Lemma 4.1 Kummer tower & fold realization, §5.4 one-gap example, §5.5 lex growth, §6 shortest arc (`C14`, `C17`, `C18b`, `C20`) | `PROVED` (no curve input) |
| `PathInduction.lean` | §5 Proposition 5.1 nested induction on `k`, `[E : ℂ(z_L)]`, and finite `lexScore` (`C19`, also takes smaller-level-set IH `hIH`) | `PROVED GIVEN CurveTheory` (plus `hIH`) |
| `CircleAmalgam.lean` | §6 finite-level induction closing the circle (`C02`, discharging `hIH` internally; plus `C04b`, `C06b`, `C07b`) | `PROVED GIVEN CurveTheoryHyp` |
| `IrrationalSlopes.lean` | §8 exponential algebraic independence for irrational slopes (`C24`) | `PROVED` (no curve input) |

## 4. Documented Proof-Method Differences and Open Rows

- **Three proof-method differences (see `AUDIT_NOTES.md` §3):**
  1. Lemma 3.2 (`C10`) uses an ultrafilter-germ embedding into `UFAlg` and finite Galois theory
     instead of projective-curve normalization and trace averaging.
  2. Lemma 3.3 (`C12b`) proves `g ≥ 1` and genus-1 branch values directly on `L` via
     `B(e - 1) ≥ (B - 1)e` (`2(e - 1) ≥ e` at `B = 2`) and downward propagation + word reversal.
  3. Section 5 (`C19`) keeps Figure 2 scoped strictly to the printed diagram and implements the
     generating diagram via distinct rational endpoint subfields and maximum-distance leaf
     deletion.
- **Open rows (tracked separately as `not formalized` in `CLAIM_MAP.tsv`):**
  - `C09b` — Lemma 3.1 projective component surjection and local holomorphic germ lifting on a
    projective curve (no algebraic-curve library in Mathlib `v4.35.0`).
  - `C12a2` — Lemma 3.3 total ramification at the `2A` peak values, absence of further ramification
    elsewhere, and exact peak-curve genus `(A - 1)(B - 1)`.

## 5. How to Verify Locally (Command Recipes)

From `lean/`:

```sh
./scripts/check.sh
lake env lean PrintAxioms.lean
./scripts/kernel_replay.sh
```

See `comparator/README.md` for running `lake comparator` (standard, `--paranoid`, and optional
standalone `nanoda 0.4.32`).

## 6. Recorded Local Verification Runs (Commit `de7e2e8`)

All whole-tree build, kernel-replay, export-checker, and comparator runs below were completed on
commit `de7e2e88d1a66dc07f0a749b97d82de1d68f1f1d` (Lean `v4.35.0` / Mathlib `v4.35.0`). This
documentation-only revision edits only Markdown guides and `CLAIM_MAP.tsv` notes; every `.lean`
file, `comparator/Challenge.lean`, `comparator/comparator.json`, `comparator/lakefile.toml`, and
`lean/AUDIT.md` is byte-for-byte identical to `de7e2e8`.

- **Clean build & axiom audit (`./scripts/check.sh` from empty):** passed (`exit 0`); all 41
  mapped declarations matched `AUDIT.md` and `CLAIM_MAP.tsv` with only `propext`,
  `Classical.choice`, and `Quot.sound` (plus all 9 headline checks in `PrintAxioms.lean`); peak
  observed Lean resident memory was `3,579,052 KiB` (`~3.41 GiB`).
- **Olean kernel replay (`leanchecker`):** all 20 declaration-bearing modules passed (`MobiusLifts`
  root imports only).
- **Six standalone full-library export runs:** on one full-library export (`57,533` declaration
  records, `1,014` requests representing `1,012` distinct safe names including every mapped target
  once; 2 generated unsafe recursion helpers excluded), all six standalone runs passed (Lean
  default, Lean paranoid, `lean4lean`, bundled `nanoda` [zero type-checking errors; one printing
  diagnostic `"Unable to print axioms"`, while the Lean probe verified all 41 axiom lists],
  `con-leche`, and `con-ron`).
- **Three `lake comparator` modes (all 41 targets; identical challenge and solution exports):**
  all three modes returned `Your solution is okay!` (`exit 0`) with only the three standard axioms
  permitted:
  1. **Standard mode:** Lean default accepted.
  2. **`--paranoid` mode:** Lean paranoid, `lean4lean`, bundled `nanoda`, `con-leche`, `con-ron`,
     and Lean default accepted.
  3. **External `nanoda 0.4.32` mode:** external `nanoda 0.4.32` and Lean default accepted
     (bundled and external `nanoda` are counted as separate runs of one implementation).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
