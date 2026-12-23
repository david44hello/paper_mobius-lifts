/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Core

/-!
# The facts on curves that the proofs use

The proofs of Theorems 1.1 and 1.2 use four textbook facts on smooth projective curves over `ℂ`, stated for
function fields. No compared theorem mentions them. `Proofs/CurveTheory.lean` proves them.
-/

@[expose] public section

open Complex Set Polynomial
open scoped ComplexConjugate

namespace MobiusLifts

/-- A function field of one variable over `ℂ` inside an ambient extension field `Ω`:
there exists a transcendental element `x ∈ L` over `ℂ` such that `L` is finite-dimensional
over `ℂ(x)`. -/
def IsFunctionField1 {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (L : IntermediateField ℂ Ω) : Prop :=
  ∃ x : L, Transcendental ℂ x ∧
    Module.Finite (IntermediateField.adjoin ℂ ({x} : Set L)) L

/-- The part of the textbook theory of smooth projective curves (function fields of one variable
over `ℂ`) that is used:
1. places with discrete valuations trivial on `ℂ` and residue field `ℂ` (Stacks Project §53.2);
2. the ramification indices in a fiber add up to the degree (Stacks Project, Remark 15.113.6, tag
   09E8, where all residue degrees are 1 over `ℂ`), and only finitely many places ramify;
3. Riemann–Hurwitz for morphisms to `ℙ¹` (Oort, *The Riemann–Hurwitz formula*, Theorem 1.1; Stacks
   Project, Lemma 53.12.4, tag 0C1F);
4. `Aut_ℂ(L)` is finite for genus `≥ 2` (Oort, Theorem 1.5).
It mentions no object of the paper (`Circle`, `DiskAut`, `liftGroup`, `PushoutI`). -/
structure CurveTheory (Ω : Type*) [Field Ω] [Algebra ℂ Ω] where
  /-- Closed points / places of the smooth projective model of `L`. -/
  Place : ∀ (L : IntermediateField ℂ Ω), IsFunctionField1 L → Type
  /-- Genus of the smooth projective model of `L`. -/
  genus : ∀ (L : IntermediateField ℂ Ω), IsFunctionField1 L → ℕ
  /-- Order of vanishing (discrete valuation) at a place `P`. The value at `0` is arbitrary. -/
  ord : ∀ {L : IntermediateField ℂ Ω} (hL : IsFunctionField1 L), Place L hL → L → ℤ
  /-- Multiplicativity of the valuation on nonzero elements. -/
  ord_mul : ∀ {L} (hL : IsFunctionField1 L) (P : Place L hL) {a b : L},
    a ≠ 0 → b ≠ 0 → ord hL P (a * b) = ord hL P a + ord hL P b
  /-- Ultrametric inequality for sums. -/
  ord_add_ge : ∀ {L} (hL : IsFunctionField1 L) (P : Place L hL) {a b : L},
    a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord hL P a) (ord hL P b) ≤ ord hL P (a + b)
  /-- Nonzero constants in `ℂ` have order `0`. -/
  ord_algebraMap : ∀ {L} (hL : IsFunctionField1 L) (P : Place L hL) {c : ℂ},
    c ≠ 0 → ord hL P (algebraMap ℂ L c) = 0
  /-- Residue field is `ℂ`: every regular function (`ord ≥ 0`) takes a unique complex value. -/
  exists_unique_val : ∀ {L} (hL : IsFunctionField1 L) (P : Place L hL) (x : L),
    0 ≤ ord hL P x → ∃! c : ℂ, x = algebraMap ℂ L c ∨ 0 < ord hL P (x - algebraMap ℂ L c)
  /-- Value in `ℙ¹(ℂ) = Option ℂ` (`none` = `∞`, `some c` = `c ∈ ℂ`) of a nonconstant element. -/
  valAt : ∀ {L} (hL : IsFunctionField1 L), Place L hL → L → Option ℂ
  /-- Compatibility of `valAt` with `ord`: `none` iff pole (`ord < 0`). -/
  valAt_eq_none_iff : ∀ {L} (hL : IsFunctionField1 L) (P : Place L hL) {x : L},
    Transcendental ℂ x → (valAt hL P x = none ↔ ord hL P x < 0)
  /-- Compatibility of `valAt` with `ord`: `some c` iff `ord(x - c) > 0`. -/
  valAt_eq_some_iff : ∀ {L} (hL : IsFunctionField1 L) (P : Place L hL) {x : L} (c : ℂ),
    Transcendental ℂ x → (valAt hL P x = some c ↔ 0 < ord hL P (x - algebraMap ℂ L c))
  /-- Ramification index `e_P(x) ≥ 1` of a nonconstant element `x : L → ℙ¹`. -/
  ramIdx : ∀ {L} (hL : IsFunctionField1 L), Place L hL → L → ℕ
  /-- At a pole of `x`, `e_P(x) = -ord_P(x)`. -/
  ramIdx_at_none : ∀ {L} (hL : IsFunctionField1 L) (P : Place L hL) {x : L},
    Transcendental ℂ x → valAt hL P x = none → (ramIdx hL P x : ℤ) = -ord hL P x
  /-- At a finite value `c` of `x`, `e_P(x) = ord_P(x - c)`. -/
  ramIdx_at_some : ∀ {L} (hL : IsFunctionField1 L) (P : Place L hL) {x : L} {c : ℂ},
    Transcendental ℂ x → valAt hL P x = some c →
      (ramIdx hL P x : ℤ) = ord hL P (x - algebraMap ℂ L c)
  /-- Every fiber of a nonconstant `x : L → ℙ¹` is finite. -/
  fiber_finite : ∀ {L} (hL : IsFunctionField1 L) {x : L},
    Transcendental ℂ x → ∀ α : Option ℂ,
      Set.Finite { P : Place L hL | valAt hL P x = α }
  /-- Sum of ramification indices over any fiber equals `[L : ℂ(x)]`. -/
  fiber_sum_ramIdx : ∀ {L} (hL : IsFunctionField1 L) {x : L} (hx : Transcendental ℂ x),
    ∀ α : Option ℂ,
      ∑ P ∈ (fiber_finite hL hx α).toFinset, ramIdx hL P x =
        Module.finrank (IntermediateField.adjoin ℂ ({x} : Set L)) L
  /-- Only finitely many places ramify (`ramIdx > 1`) for any nonconstant `x ∈ L`. -/
  ramSupport_finite : ∀ {L} (hL : IsFunctionField1 L) {x : L},
    Transcendental ℂ x → Set.Finite { P : Place L hL | 1 < ramIdx hL P x }
  /-- Riemann–Hurwitz formula for `x : C_L → ℙ¹` in characteristic `0`:
  `2g(L) - 2 = -2[L : ℂ(x)] + ∑_{e_P(x) > 1} (e_P(x) - 1)`. -/
  riemann_hurwitz : ∀ {L} (hL : IsFunctionField1 L) {x : L} (hx : Transcendental ℂ x),
    2 * (genus L hL : ℤ) - 2 =
      -2 * (Module.finrank (IntermediateField.adjoin ℂ ({x} : Set L)) L : ℤ) +
        ∑ P ∈ (ramSupport_finite hL hx).toFinset, ((ramIdx hL P x : ℤ) - 1)
  /-- Finiteness of the automorphism group (Oort, Theorem 1.5):
  a function field of genus `≥ 2` over `ℂ` has finitely many `ℂ`-automorphisms. -/
  hurwitz_finite : ∀ {L} (hL : IsFunctionField1 L),
    2 ≤ genus L hL → Finite (L ≃ₐ[ℂ] L)

/-- A curve theory `CurveTheory Ω` for every algebraically closed field `Ω` that contains `ℂ`.
`CurveFacts.curveTheoryHyp` in `Proofs/CurveTheory.lean` proves that it exists. -/
abbrev CurveTheoryHyp : Type 1 :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω], CurveTheory Ω

end MobiusLifts
