# Audit Notes (`Goel_Mobius_lifts.tex`, v1.00)

## 1. Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` and `PROOF_STEPS.tsv` refer to
the `v1.00` manuscript (*Finite cyclic covers of the Möbius group amalgamate freely over
rotations*, Dave Goel, commit `e1e2b6d1f82405f4bf274ed0b3ac16319df3beae`):

| File | MD5 |
| --- | --- |
| `Goel_Mobius_lifts.tex` | `e0ad4c48323bb8976c0c1f758b0a5716` |
| `Goel_Mobius_lifts.pdf` | `06c22167b304b58c38828638081d8774` |

`lean/AUDIT.md` is generated mechanically by `python3 -B scripts/audit.py --markdown > AUDIT.md`
and verified byte-for-byte by `scripts/check.sh`. This file records the scope, explicit
assumptions, citations, and proof-method notes accompanying `AUDIT.md` and `CLAIM_MAP.tsv`.

## 2. Explicit `CurveTheory` Boundary and Statement Hypotheses

Zero custom Lean postulates exist anywhere in `lean/`. Every one of the **41 mapped declarations**
in `MobiusLifts/Paper/Statements.lean` depends on Lean's three standard kernel foundations
(`propext`, `Classical.choice`, `Quot.sound`) and Mathlib (`v4.35.0`).

Of the 41 mapped declarations, 33 take no curve-theory input. Four of these deduce consequences
from circle injectivity. Lemma 3.2 assumes injectivity on the smaller set of levels. The remaining
eight use explicit curve theory. Among them Proposition 5.1 also assumes the smaller-set induction
hypothesis. The circle proof supplies that induction hypothesis internally.

Concretely, the `CLAIM_MAP.tsv` statuses are:

- **33 declarations `PROVED` (no curve-theory input):**
  - **28 declarations** take neither curve theory nor an injectivity / smaller-set induction
    premise (retaining their individual mathematical hypotheses, such as the intermediate powers
    in `C14`): circle lifts and normal-form equivalence (`C01a–C01d`, `C03`, `C05`, `C09a`),
    complete Example 2.1 and Figure 1 continuous branch separation and loop exchange (`C08a–C08h`),
    reflection (`C11`), peak degree (`C12a`), Kummer end action (`C14`), hyperbolic geometry and
    lexicographic displacement growth (`C15`, `C16a–C16b`, `C17`, `C18a–C18b`), shortest arc
    (`C20`), Section 7 example (`C21`), and Section 8 irrational-slope obstructions (`C23`, `C24`).
  - **4 declarations** deducing consequences from circle injectivity (zero `CurveTheory` binder):
    the rational-slope line theorem `C06a` (`theorem_1_2_line_action_of_circle`) and its
    specialization `C07a` (`corollary_kmm_injective_of_circle`), together with the separate circle
    consequences `C04a` (`corollary_tsuboi_q86_of_circle`) and `C22`
    (`corollary_8_unique_reduced_word_of_circle`). Injectivity for arbitrary positive real slope
    subgroups remains open (TeX lines 985–988).
  - **1 declaration** assuming injectivity on the smaller set of levels `S \ {a}` (zero
    `CurveTheory` binder): `C10` (`lemma_3_2_intermediate_powers`).
- **4 declarations `PROVED GIVEN CurveTheoryHyp`** (polymorphic textbook curve-theory abbreviation
  `CurveTheoryHyp := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω], CurveTheory Ω` in
  `MobiusLifts/Paper/Statements.lean`, lines 36–37):
  - `C02` (`theorem_1_1_circle_amalgam`), `C04b` (`corollary_tsuboi_q86`),
    `C06b` (`theorem_1_2_line_action`), `C07b` (`corollary_kmm_injective`).
- **4 declarations `PROVED GIVEN CurveTheory`** (fixed ambient `CT : CurveTheory Ω` from
  `MobiusLifts/Defs/CurveInterface.lean`, lines 31–88):
  - `C12b` (`lemma_3_3_gap_genus_and_branch_values`), `C13a` (`corollary_3_4_adjacent_gaps`),
    `C13b` (`corollary_3_4_gap_strict_gt_endpoint`), and `C19` (`proposition_5_1_path`, which also
    takes the smaller-set induction hypothesis `hIH`, discharged internally in `C02`).
- **2 background sub-claims `not formalized`** (`C09b`, `C12a2`, detailed in Section 4 below).

### Scope Note on Example 2.1 / Figure 1 (`C08g`, `C08h`)

`C08g` (`example_2_1_loop_orbit_separation`) and `C08h` (`example_2_1_figure_1_loop_swap`) are
proved as **continuous loop-branch separation and exchange** statements, with distinct exclusion
sets:

- **`C08g` (separation):** quantifies over any continuous loop `γ` at `1` avoiding `{0, ±i/√2}`
  (`γ t ≠ 0` and `2 * γ t ^ 2 + 1 ≠ 0`) and any continuous solution `w` along `γ`; `w` stays on
  its quadratic factor along the whole loop and **ends** (`t = 1`) in `{u, -v}` when `w 0 = u` or
  in `{-u, v}` when `w 0 = -u`.
- **`C08h` (explicit swap):** constructs an explicit continuous loop `γ` at `1` avoiding the larger
  `Example21.branchLocus` (`MobiusLifts/Defs/Example21.lean`, lines 88–91) together with
  continuous branches `wPlus`, `wMinus` achieving `u → -v` and `-u → v`.

Off `branchLocus`, both quadratic factors have nonzero leading coefficient, simple roots, and no
shared root, matching the paper's simple-root local holomorphic branch interpretation; the Lean
statements quantify over continuous branches and do not formalize a general theory of analytic
continuation.

### Textbook Interface `CurveTheory` and Sources

Mathlib `v4.35.0` lacks smooth projective curve theory for one-variable function fields over `ℂ`
(places and discrete valuations of smooth projective models, fiber degree sums, Riemann–Hurwitz in
characteristic `0`, and Hurwitz's theorem that `Aut_ℂ(L)` is finite for genus `≥ 2`).
`MobiusLifts/Defs/CurveInterface.lean` (lines 31–88) encapsulates only this standard textbook
interface as `CurveTheory Ω`, mentioning no paper-specific objects (`Circle`, `DiskAut`,
`liftGroup`, `PushoutI`). Its fields correspond to:

1. F. Oort, *The Riemann–Hurwitz Formula*, pp. 568–569, Theorems 1.1 (Riemann–Hurwitz in
   characteristic `0`) and 1.5 (Hurwitz automorphism finiteness for genus `≥ 2`), §3.1 p. 580, and
   §4.1 p. 581 (fiber degree sum) — **refereed** (statement-level correspondence verified directly).
2. The Stacks Project, §53.2 (Theorem 53.2.6, Lemma 53.2.8, tag `0BXX`: discrete valuations and
   smooth projective models of one-variable function fields over an algebraically closed field),
   §53.12 (tag `0C1B`: Riemann–Hurwitz), and Remark 15.113.6 / tag `0EXQ` (after Lemma 15.113.5:
   fiber degree sum) (statement-level correspondence verified directly).
3. H. M. Farkas & I. Kra, *Riemann Surfaces*, 2nd ed., GTM 71, Springer, 1992, Ch. I and V.1.3 —
   **refereed** (manuscript reference `[FK]`; edition and table of contents verified).

## 3. Documented Proof-Method Differences from the Printed Manuscript

Three internal proof steps differ in method from the printed exposition while establishing the
exact statements recorded in `CLAIM_MAP.tsv`:

1. **Lemma 3.2 (`C10`, `MobiusLifts/Proofs/UltrafilterField.lean`):**
   Rather than constructing a projective curve normalization and taking a trace average over fibers
   in `ℂ(v_0^a, v_r^a)`, `UltrafilterField.lean` embeds finitely generated algebraic extensions of
   `ℂ(v_0)` into `UFAlg = AlgebraicClosure (Filter.Germ ufZero ℂ)` (for a nonprincipal ultrafilter
   `ufZero ≤ 𝓝[≠] 0`), realizes chain tuples by unique real-analytic circle lifts via the identity
   principle on `S¹`, applies the induction hypothesis on `S \ {a}` via `AmalgamCore`, and deduces
   `v_j^{g_j} ∈ K = ℂ(v_0^a, v_r^a)` by finite Galois theory on a splitting field over `K`.
2. **Lemma 3.3 (`C12b`, `MobiusLifts/Proofs/GapGenus.lean`):**
   Rather than first computing the exact genus `(A - 1)(B - 1)` of the peak curve `V^B = M(U^A)`
   and pulling back genus via a curve-morphism functor, `GapGenus.lean` proves `1 ≤ CT.genus L hL`
   and the genus-1 branch-locus characterization `{b, -b, b*, -b*}` directly on the ambient
   function field `L` by applying `CT.riemann_hurwitz` to `U` over the `2A` critical fibers using
   the elementary bound `B(e - 1) ≥ (B - 1)e` (specializing to `2(e - 1) ≥ e` at `B = 2`), then
   propagating genus-1 ramification data downward from the first strict local maximum to `y` and
   symmetrically to `z` via word reversal (`ChainWord.reverse`).
3. **Section 5 (`C19`, `MobiusLifts/Proofs/PathInduction.lean`):**
   **Figure 2** remains scoped strictly to the printed diagram. In `PathInduction.lean`, vertices
   of the finite connected generating diagram are represented directly by **distinct rational
   endpoint subfields** `ℂ(z) ≤ E` with original-gap and inserted-fold witnesses stored in the
   adjacency predicate, and leaf deletion uses **maximum-distance leaf deletion**
   (`finset_connected_exists_leaf`), which preserves connectivity directly without constructing an
   auxiliary spanning tree. The nested induction on path length `k`, field degree `[E : ℂ(z_L)]`,
   and the finite lexicographic displacement score (`prop_5_5_lex_score_lt`) matches the paper's
   termination structure.

## 4. Open / Unformalized Rows in `CLAIM_MAP.tsv`

Two background sub-claims in `CLAIM_MAP.tsv` are recorded separately as `not formalized`:

- **`C09b` (Lemma 3.1 projective/local background, lines 307, 309, 311–313, 331–334):**
  projective component surjection onto each line and local holomorphic germ lifting on a projective
  curve (no algebraic-curve library in Mathlib `v4.35.0`). Bypassed by the ultrafilter-germ proof
  of Lemma 3.2 (`C10`), while finite-chart circle-invariance and unique circle-lift extension are
  proved in `C09a`.
- **`C12a2` (Lemma 3.3 exact peak-curve ramification and genus, lines 437–442):**
  total ramification at the `2A` peak values, absence of further ramification elsewhere, and exact
  peak-curve genus `g = (A - 1)(B - 1)`. Bypassed by the direct `B(e - 1) ≥ (B - 1)e` proof of
  `C12b`, while peak-curve degree `B` via Eisenstein's criterion is proved in `C12a`.

## 5. Source Policy and Verification Commands

- **Solution library (`lean/`):** The 5 definition files in `MobiusLifts/Defs/` are hash-locked in
  `FROZEN_STATEMENTS_SHA256SUMS`. The solution library under `lean/` contains zero `sorry`,
  `admit`, `native_decide`, custom postulates, or bare `import Mathlib`.
- **Comparator challenge (`comparator/Challenge.lean`):** Intentionally replaces the 41 theorem
  bodies with open proof placeholders (`sorry`) while matching all 41 frozen statements verbatim
  (retaining `Nat.zero_lt_two` in `C20` / `prop_6_shortest_arc_bounds`) and importing only the
  five shared definition modules (`MobiusLifts/Defs/*`) and five targeted Mathlib modules (zero
  proof-module imports).
- **Verification commands:** `lean/PrintAxioms.lean` inspects nine headline declarations;
  `lean/scripts/check.sh` and `lean/scripts/audit.py` audit all 41 mapped declarations against
  `lean/AUDIT.md`; `lean/scripts/kernel_replay.sh` and `comparator/README.md` (`lake comparator`)
  provide independent kernel replay and statement comparison commands on this tree. Recorded
  verification runs appear separately in `WHAT_TO_READ.md` §6.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
