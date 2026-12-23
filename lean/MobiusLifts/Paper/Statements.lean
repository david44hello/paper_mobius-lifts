/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Core
public import MobiusLifts.Defs.DiskAut
public import MobiusLifts.Defs.CircleLine
public import MobiusLifts.Defs.Example21
public import MobiusLifts.Defs.CurveInterface
public import MobiusLifts.Defs.PathDefs
public import MobiusLifts.Proofs.IrrationalSlopes
public import MobiusLifts.Proofs.CircleLift
public import MobiusLifts.Proofs.AmalgamCore
public import MobiusLifts.Proofs.LineAction
public import MobiusLifts.Proofs.UltrafilterField
public import MobiusLifts.Proofs.Example21
public import MobiusLifts.Proofs.DiskEngines
public import MobiusLifts.Proofs.PeakEisenstein
public import MobiusLifts.Proofs.GapGenus
public import MobiusLifts.Proofs.KummerEndAction
public import MobiusLifts.Proofs.PathInduction
public import MobiusLifts.Proofs.CircleAmalgam
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

open Complex Set Polynomial
open scoped ComplexConjugate

namespace MobiusLifts

/-! ### Section 1: Introduction — basic lift properties and Theorem 1.1 -/

/-- Every continuous circle map `f : S¹ → S¹` satisfying `f(v)^m = M(v^m)` is an
orientation-preserving real-analytic circle diffeomorphism belonging to `G_m`. -/
theorem prop_continuous_lift_mem_diff (m : ℕ+) (M : DiskAut) (f : Circle → Circle)
    (hf : IsContinuousLift m M f) :
    ∃ g : liftGroup m, ∀ v : Circle, (g : DiffOmegaPosCircle) v = f v :=
  CircleLift.prop_continuous_lift_mem_diff_proved m M f hf

/-- Each disk automorphism `M ∈ Aut(𝔻)` has exactly `m` continuous level-`m` lifts. -/
theorem prop_lift_card (m : ℕ+) (M : DiskAut) :
    Nat.card { f : Circle → Circle // IsContinuousLift m M f } = (m : ℕ) :=
  CircleLift.prop_lift_card_proved m M

/-- A lift `f ∈ G_m` projecting to `M ∈ Aut(𝔻)` is a rotation iff `M(0) = 0`. -/
theorem prop_lift_mem_rotation_iff (m : ℕ+) (M : DiskAut) (f : DiffOmegaPosCircle)
    (hf : ∀ v : Circle, (f v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ))) :
    f ∈ DiffOmegaPosCircle.rotationGroup ↔ M.IsRotation :=
  CircleLift.prop_lift_mem_rotation_iff_proved m M f hf

/-- Theorem 1.1 (Circle amalgam): the natural homomorphism `∗_{𝕋, m ≥ 1} G_m → Diff^ω_+(S¹)`
is injective, given the curve theory `CurveTheoryHyp`. -/
theorem theorem_1_1_circle_amalgam (hCurve : CurveTheoryHyp) :
    Function.Injective circleAmalgamHom :=
  CircleAmalgam.theorem_1_1_circle_amalgam_of_path (@PathInduction.proposition_5_1_path_proved) hCurve

/-- Equivalent reduced-word form of Theorem 1.1: `circleAmalgamHom` is injective iff no
nonempty reduced word `f_r ⋯ f_1` (composed right to left) with `f_j ∈ G_{m_j} \ 𝕋` and
consecutive levels distinct acts as a rotation. -/
theorem theorem_1_1_reduced_word_equiv :
    Function.Injective circleAmalgamHom ↔
      ∀ (r : ℕ), 0 < r →
        ∀ (ms : Fin r → ℕ+) (fs : ∀ j : Fin r, liftGroup (ms j)),
          (∀ (j : Fin r) (hj : j.1 + 1 < r), ms j ≠ ms ⟨j.1 + 1, hj⟩) →
          (∀ j : Fin r, (fs j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup) →
          (List.ofFn (fun j : Fin r => (fs j : DiffOmegaPosCircle))).reverse.prod ∉
            DiffOmegaPosCircle.rotationGroup :=
  AmalgamCore.theorem_1_1_reduced_word_equiv_proved

/-- Tsuboi's Question 8.6 (conditional on Theorem 1.1): any two distinct levels generate
their free product amalgamated over rotations. -/
theorem corollary_tsuboi_q86_of_circle (hCircle : Function.Injective circleAmalgamHom)
    (m₁ m₂ : ℕ+) (hne : m₁ ≠ m₂) :
    Function.Injective (circleAmalgamSubHom ({m₁, m₂} : Set ℕ+)) :=
  AmalgamCore.corollary_tsuboi_q86_of_circle_proved hCircle m₁ m₂ hne

/-- Tsuboi's Question 8.6: any two distinct levels generate their free product amalgamated
over rotations. -/
theorem corollary_tsuboi_q86 (hCurve : CurveTheoryHyp) (m₁ m₂ : ℕ+) (hne : m₁ ≠ m₂) :
    Function.Injective (circleAmalgamSubHom ({m₁, m₂} : Set ℕ+)) :=
  corollary_tsuboi_q86_of_circle (theorem_1_1_circle_amalgam hCurve) m₁ m₂ hne

/-! ### Section 1.1 & Section 7: Line action — Theorem 1.2 and KMM map (9) -/

/-- Section 1.1: every degree-1 lift of a rotation in `P` is a translation `x ↦ x + t`. -/
theorem prop_rotation_lifts_eq_translations (g : universalCoverPSL2R) :
    (∃ ρ : Circle, ∀ x : ℝ, Real.fourierChar ((g : DiffOmegaPosR) x) = ρ * Real.fourierChar x) ↔
      (g : DiffOmegaPosR) ∈ translationGroup :=
  prop_rotation_lifts_eq_translations_proved g

/-- Section 1.1: for every positive real slope subgroup `Λ ≤ ℝ_{>0}`, the intersection of
`A_Λ` with `P` consists precisely of all translations. -/
theorem prop_real_affine_inter_P (Λ : Subgroup PosReal) :
    realAffineGroup Λ ⊓ universalCoverPSL2R = translationGroup :=
  prop_real_affine_inter_P_proved Λ

/-- Theorem 1.2 (Line action, separated conditional reduction from Theorem 1.1):
for every positive rational slope subgroup `Λ ≤ ℚ_{>0}`, `P ∗_ℝ A_Λ → Diff^ω_+(ℝ)` is
injective given the circle amalgam presentation. -/
theorem theorem_1_2_line_action_of_circle (hCircle : Function.Injective circleAmalgamHom)
    (Λ : Subgroup PosRat) :
    Function.Injective (lineAmalgamHom Λ) :=
  theorem_1_2_line_action_of_circle_proved hCircle Λ

/-- Theorem 1.2 (Line action): for every positive rational slope subgroup `Λ ≤ ℚ_{>0}`,
the natural homomorphism `P ∗_ℝ A_Λ → Diff^ω_+(ℝ)` is injective. -/
theorem theorem_1_2_line_action (hCurve : CurveTheoryHyp) (Λ : Subgroup PosRat) :
    Function.Injective (lineAmalgamHom Λ) :=
  theorem_1_2_line_action_of_circle (theorem_1_1_circle_amalgam hCurve) Λ

/-- Kitano–Mitsumatsu–Morita map (9) (separated conditional reduction from Theorem 1.1):
injectivity for `Z_{(2,3)} = ⟨2, 3⟩ ≤ ℚ_{>0}`. -/
theorem corollary_kmm_injective_of_circle (hCircle : Function.Injective circleAmalgamHom) :
    Function.Injective (lineAmalgamHom kmmSubgroup) :=
  theorem_1_2_line_action_of_circle hCircle kmmSubgroup

/-- Kitano–Mitsumatsu–Morita map (9): injectivity for `Z_{(2,3)} = ⟨2, 3⟩ ≤ ℚ_{>0}`. -/
theorem corollary_kmm_injective (hCurve : CurveTheoryHyp) :
    Function.Injective (lineAmalgamHom kmmSubgroup) :=
  theorem_1_2_line_action hCurve kmmSubgroup

/-- Section 7 numerical example: slopes `2/3, 2/3, 9/4` produce cumulative scales
`1, 2/3, 4/9` (returning to `1`) and with `d = 9` give integer levels `9, 6, 4`. -/
theorem example_7_scales_to_levels :
    let q₁ : ℚ := 1
    let q₂ : ℚ := (2 / 3 : ℚ) * q₁
    let q₃ : ℚ := (2 / 3 : ℚ) * q₂
    let q₄ : ℚ := (9 / 4 : ℚ) * q₃
    q₁ = 1 ∧ q₂ = 2 / 3 ∧ q₃ = 4 / 9 ∧ q₄ = 1 ∧
      (9 : ℚ) * q₁ = 9 ∧ (9 : ℚ) * q₂ = 6 ∧ (9 : ℚ) * q₃ = 4 :=
  example_7_scales_to_levels_proved

/-! ### Section 2 & Figure 1: Example 2.1 (degree split for levels `(2, 4, 2)`) -/

/-- Formula (3.1) of Dalthorp–Pickrell (arXiv v4, Lemma 3) applied to levels `(2, 4, 2)`
evaluates to `4`. -/
theorem example_2_1_dp_formula_31 :
    Example21.dpFormula31 [2, 4, 2] = 4 :=
  example_2_1_dp_formula_31_proved

/-- Explicit fractional-linear formulas for the three projected disk automorphisms
`A, B, C` of Example 2.1. -/
theorem example_2_1_maps (s : ℂ) :
    (s + 2 ≠ 0 → Example21.mapA.evalC s = (2 * s + 1) / (s + 2)) ∧
    (4 - s ≠ 0 → Example21.mapB.evalC s = (4 * s - 1) / (4 - s)) ∧
    (2 + Complex.I * s ≠ 0 →
      Example21.mapC.evalC s = (2 * s - Complex.I) / (2 + Complex.I * s)) :=
  example_2_1_maps_proved s

/-- Elimination and factorization in Example 2.1: any `(x, t, w)` satisfying
`t² = B(A(x²)²)` and `w² = C(t)` satisfies `5[(x²+2)w² + i(2x²+1)]² = 18 i x² w²`,
which factors into the two quadratic equations (2.1). -/
theorem example_2_1_elimination (x t w : ℂ)
    (h1 : x ^ 2 + 2 ≠ 0) (h2 : 4 * x ^ 2 + 5 ≠ 0)
    (h3 : 2 + Complex.I * t ≠ 0) (h4 : 2 - Complex.I * w ^ 2 ≠ 0)
    (ht : t ^ 2 = Example21.mapB.evalC ((Example21.mapA.evalC (x ^ 2)) ^ 2))
    (hw : w ^ 2 = Example21.mapC.evalC t) :
    t ^ 2 = x ^ 2 * (5 * x ^ 2 + 4) / (4 * x ^ 2 + 5) ∧
    t = (2 * w ^ 2 + Complex.I) / (2 - Complex.I * w ^ 2) ∧
    5 * ((x ^ 2 + 2) * w ^ 2 + Complex.I * (2 * x ^ 2 + 1)) ^ 2 =
      18 * Complex.I * x ^ 2 * w ^ 2 ∧
    (Example21.factorPlusC x w = 0 ∨ Example21.factorMinusC x w = 0) :=
  example_2_1_elimination_proved x t w h1 h2 h3 h4 ht hw

/-- Both quadratic factors of Example 2.1 are distinct and irreducible over `ℂ(X)`, so each
component field has exact degree `2` over `ℂ(X)` (neither has degree `4` nor degree `1`). -/
theorem example_2_1_quadratics_distinct_irreducible :
    Example21.quadPlus ≠ Example21.quadMinus ∧
    Irreducible Example21.quadPlus ∧
    Irreducible Example21.quadMinus ∧
    Module.finrank (RatFunc ℂ) (AdjoinRoot Example21.quadPlus) = 2 ∧
    Module.finrank (RatFunc ℂ) (AdjoinRoot Example21.quadMinus) = 2 :=
  example_2_1_quadratics_distinct_irreducible_proved

/-- Discriminant and `t/x` characterization of Example 2.1: the polynomial
`(-2i/5)(5X²+4)(4X²+5)` is not a square in `ℂ(X)`, and `(5X²+4)/(4X²+5)` is not a square in
`ℂ(X)`. Their common factor `5X²+4` has simple zeros at `±2i/√5`. -/
theorem example_2_1_discriminant_not_square :
    ¬ IsSquare ((5 * RatFunc.X ^ 2 + 4) / (4 * RatFunc.X ^ 2 + 5) : RatFunc ℂ) ∧
    ¬ IsSquare (-(2 * RatFunc.C Complex.I / 5) *
      (5 * RatFunc.X ^ 2 + 4) * (4 * RatFunc.X ^ 2 + 5) : RatFunc ℂ) ∧
    Polynomial.rootMultiplicity (2 * Complex.I / (Real.sqrt 5 : ℂ))
      (Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + 4) = 1 ∧
    Polynomial.rootMultiplicity (-(2 * Complex.I / (Real.sqrt 5 : ℂ)))
      (Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + 4) = 1 :=
  example_2_1_discriminant_not_square_proved

/-- Fiber at `x = 1` in Example 2.1: the four outputs `{u, -u, v, -v}` lie on `S¹`, are
pairwise distinct, exhaust all outputs allowed by `t² = B(A(1)²), w² = C(t)`, split as
`{u, -v}` on the `+` factor and `{-u, v}` on the `-` factor, and the three principal lifts
of Dalthorp–Pickrell (0.1) satisfy `φ₂(1/2)(1) = 1`, `φ₄(-1/4)(1) = 1`, `φ₂(i/2)(1) = u`. -/
theorem example_2_1_fiber_at_one :
    ‖Example21.rootU‖ = 1 ∧ ‖Example21.rootV‖ = 1 ∧
    ({Example21.rootU, -Example21.rootU, Example21.rootV, -Example21.rootV} : Finset ℂ).card = 4 ∧
    (∀ w : ℂ, (∃ t : ℂ, t ^ 2 = Example21.mapB.evalC ((Example21.mapA.evalC 1) ^ 2) ∧
        w ^ 2 = Example21.mapC.evalC t) ↔
      w = Example21.rootU ∨ w = -Example21.rootU ∨ w = Example21.rootV ∨ w = -Example21.rootV) ∧
    (∀ w : ℂ, Example21.factorPlusC 1 w = 0 ↔ w = Example21.rootU ∨ w = -Example21.rootV) ∧
    (∀ w : ℂ, Example21.factorMinusC 1 w = 0 ↔ w = -Example21.rootU ∨ w = Example21.rootV) ∧
    IsContinuousLift 2 Example21.mapA (Example21.dpPrincipalLift 2 Example21.paramB1) ∧
    IsContinuousLift 4 Example21.mapB (Example21.dpPrincipalLift 4 Example21.paramB2) ∧
    IsContinuousLift 2 Example21.mapC (Example21.dpPrincipalLift 2 Example21.paramB3) ∧
    Example21.dpPrincipalLift 2 Example21.paramB1 1 = 1 ∧
    Example21.dpPrincipalLift 4 Example21.paramB2 1 = 1 ∧
    (Example21.dpPrincipalLift 2 Example21.paramB3 1 : ℂ) = Example21.rootU :=
  example_2_1_fiber_at_one_proved

/-- Figure 1 & Example 2.1 loop-continuation orbit separation: along any continuous loop
`γ : [0, 1] → ℂ` based at `1` avoiding `{0, ±i/√2}`, any continuous solution `w` of the
elimination quartic starting at `u` stays on the `+` factor and ends in `{u, -v}` (never
`-u` or `v`), while starting at `-u` stays on the `-` factor and ends in `{-u, v}` (never
`u` or `-v`). -/
theorem example_2_1_loop_orbit_separation (γ w : ℝ → ℂ)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hw_cont : ContinuousOn w (Set.Icc 0 1))
    (hγ0 : γ 0 = 1) (hγ1 : γ 1 = 1)
    (hγ_ne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0)
    (hγ_ne_zeroW : ∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * (γ t) ^ 2 + 1 ≠ 0)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      5 * (((γ t) ^ 2 + 2) * (w t) ^ 2 + Complex.I * (2 * (γ t) ^ 2 + 1)) ^ 2 =
        18 * Complex.I * (γ t) ^ 2 * (w t) ^ 2) :
    (w 0 = Example21.rootU →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Example21.factorPlusC (γ t) (w t) = 0) ∧
      (w 1 = Example21.rootU ∨ w 1 = -Example21.rootV) ∧
      w 1 ≠ -Example21.rootU ∧ w 1 ≠ Example21.rootV) ∧
    (w 0 = -Example21.rootU →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Example21.factorMinusC (γ t) (w t) = 0) ∧
      (w 1 = -Example21.rootU ∨ w 1 = Example21.rootV) ∧
      w 1 ≠ Example21.rootU ∧ w 1 ≠ -Example21.rootV) :=
  example_2_1_loop_orbit_separation_proved γ w hγ_cont hw_cont hγ0 hγ1 hγ_ne0 hγ_ne_zeroW heq

/-- Figure 1 loop continuation: there is a continuous loop based at `1` in
`ℂ \ Example21.branchLocus` along which the continuous branches of `factorPlusC` and
`factorMinusC` swap `u ↔ -v` and `-u ↔ v`, realizing the two orbits of size `2`. -/
theorem example_2_1_figure_1_loop_swap :
    ∃ (γ wPlus wMinus : ℝ → ℂ),
      ContinuousOn γ (Set.Icc 0 1) ∧
      ContinuousOn wPlus (Set.Icc 0 1) ∧
      ContinuousOn wMinus (Set.Icc 0 1) ∧
      γ 0 = 1 ∧ γ 1 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ Example21.branchLocus) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Example21.factorPlusC (γ t) (wPlus t) = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Example21.factorMinusC (γ t) (wMinus t) = 0) ∧
      wPlus 0 = Example21.rootU ∧ wPlus 1 = -Example21.rootV ∧
      wMinus 0 = -Example21.rootU ∧ wMinus 1 = Example21.rootV :=
  example_2_1_figure_1_loop_swap_proved

/-! ### Section 3: Curves between successive letters of least level -/

/-- Lemma 3.1 (Circle branches, finite-chart circle-invariance and unique lift extension):
for arbitrary positive levels `ms` and arbitrary disk automorphisms `Ms`, if one coordinate
of a chain `v_j^{m_j} = M_j(v_{j-1}^{m_j})` lies on `S¹`, then all coordinates lie on `S¹`,
and the tuple extends uniquely along `S¹` to a sequence of level-`m_j` circle diffeomorphisms
in `G_{m_j}`. -/
theorem lemma_3_1_circle_branches (r : ℕ) (ms : Fin r → ℕ+) (Ms : Fin r → DiskAut)
    (v : Fin (r + 1) → ℂ)
    (hchain : ∀ j : Fin r,
      1 + conj ((Ms j).shift : ℂ) * (v j.castSucc) ^ (ms j : ℕ) ≠ 0 ∧
      (v j.succ) ^ (ms j : ℕ) = (Ms j).evalC ((v j.castSucc) ^ (ms j : ℕ)))
    (hs1 : ∃ k : Fin (r + 1), ‖v k‖ = 1) :
    (∀ k : Fin (r + 1), ‖v k‖ = 1) ∧
    ∃ (fs : ∀ j : Fin r, liftGroup (ms j)),
      (∀ j : Fin r, IsContinuousLift (ms j) (Ms j) (fs j : DiffOmegaPosCircle)) ∧
      (∀ (j : Fin r) (c : Circle), (c : ℂ) = v j.castSucc →
        ((fs j : DiffOmegaPosCircle) c : ℂ) = v j.succ) ∧
      (∀ (j : Fin r) (g : Circle → Circle),
        IsContinuousLift (ms j) (Ms j) g →
        (∀ c : Circle, (c : ℂ) = v j.castSucc → (g c : ℂ) = v j.succ) →
        ∀ u : Circle, g u = (fs j : DiffOmegaPosCircle) u) :=
  CircleLift.lemma_3_1_circle_branches_proved r ms Ms v hchain hs1

/-- Lemma 3.2 (Intermediate powers): assuming injectivity on `S \ {a}` (with `a = min S`),
for any gap `w` with levels in `S \ {a}` realized by a chain tuple `v` in an algebraically
closed `ℂ`-field `Ω`, every junction power `u_j = v_j^{g_j}` lies in the gap field
`K = ℂ(v_0^a, v_r^a)` and satisfies equation (3.2). -/
theorem lemma_3_2_intermediate_powers
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (w : ChainWord) (hwS : w.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+)) (hwa : w.Above a)
    (v : Fin (w.len + 1) → Ω) (hv : w.IsChainTuple v) :
    let K : IntermediateField ℂ Ω :=
      IntermediateField.adjoin ℂ ({(v 0) ^ (a : ℕ), (v (Fin.last w.len)) ^ (a : ℕ)} : Set Ω)
    (∀ j : Fin (w.len + 1), (v j) ^ (w.junctionGcd a j) ∈ K) ∧
    (∀ j : Fin w.len,
      ((v j.succ) ^ (w.junctionGcd a j.succ)) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ) =
        (w.maps j).evalField
          (((v j.castSucc) ^ (w.junctionGcd a j.castSucc)) ^
            ((w.levels j : ℕ) / w.junctionGcd a j.castSucc))) :=
  UltrafilterField.lemma_3_2_intermediate_powers_proved S a hIH w hwS hwa v hv

/-- Section 3.3 reflection commutation: every disk automorphism commutes with reflection
`b ↦ b* = 1 / conj b` away from poles and zero. -/
theorem prop_diskAut_commutes_reflect (M : DiskAut) (b : ℂ) (hb0 : b ≠ 0)
    (hden1 : 1 + conj (M.shift : ℂ) * b ≠ 0)
    (hden2 : 1 + conj (M.shift : ℂ) * DiskAut.reflect b ≠ 0)
    (hMb0 : M.evalC b ≠ 0) :
    M.evalC (DiskAut.reflect b) = DiskAut.reflect (M.evalC b) :=
  prop_diskAut_commutes_reflect_proved M b hb0 hden1 hden2 hMb0

/-- Section 3.3 peak-curve degree (Eisenstein's criterion): for `V^B = M(U^A)` with
`A, B ≥ 2`, `M.IsConnector`, and transcendental `U`, the polynomial `T^B - M(U^A)` is
irreducible over `ℂ(U)`, so `[ℂ(U, V) : ℂ(U)] = B`. -/
theorem lemma_3_3_peak_degree
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (M : DiskAut) (hM : M.IsConnector)
    (U V : Ω) (hU : Transcendental ℂ U)
    (hVB : V ^ B = M.evalField (U ^ A)) :
    let L : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ ({U, V} : Set Ω)
    let uL : L := ⟨U, IntermediateField.subset_adjoin ℂ ({U, V} : Set Ω) (Or.inl rfl)⟩
    Module.finrank (IntermediateField.adjoin ℂ ({uL} : Set L)) L = B :=
  lemma_3_3_peak_degree_proved A B hA hB M hM U V hU hVB

/-- Lemma 3.3 (Gap genus and genus-one branch values): under `CurveTheory`, any function
field `L` containing a gap's intermediate powers `u_j` has genus `≥ 1`; and if its genus
is `1`, each endpoint projection has branch values `{b, -b, b*, -b*}` for some
`b ∈ 𝔻 \ {0}` with ramification index `2` at every point in each of those four fibers
(and unramified elsewhere). -/
theorem lemma_3_3_gap_genus_and_branch_values
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (L : IntermediateField ℂ Ω) (hL : IsFunctionField1 L)
    (a : ℕ+) (w : ChainWord) (hwa : w.Above a)
    (u : Fin (w.len + 1) → L)
    (hu_trans : Transcendental ℂ (u 0))
    (hpower : ∀ j : Fin w.len,
      ((u j.succ : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ)) =
        (w.maps j).evalField ((u j.castSucc : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.castSucc))) :
    1 ≤ CT.genus L hL ∧
    (CT.genus L hL = 1 →
      let y : L := (u 0) ^ ((a : ℕ) / w.junctionGcd a 0)
      let z : L := (u (Fin.last w.len)) ^ ((a : ℕ) / w.junctionGcd a (Fin.last w.len))
      (∃ b : Complex.UnitDisc, b ≠ 0 ∧
        ∀ P : CT.Place L hL,
          (CT.ramIdx hL P y = 2 ↔
            CT.valAt hL P y = some (b : ℂ) ∨ CT.valAt hL P y = some (-(b : ℂ)) ∨
            CT.valAt hL P y = some (DiskAut.reflect (b : ℂ)) ∨
            CT.valAt hL P y = some (-DiskAut.reflect (b : ℂ))) ∧
          (CT.ramIdx hL P y = 1 ∨ CT.ramIdx hL P y = 2)) ∧
      (∃ c : Complex.UnitDisc, c ≠ 0 ∧
        ∀ P : CT.Place L hL,
          (CT.ramIdx hL P z = 2 ↔
            CT.valAt hL P z = some (c : ℂ) ∨ CT.valAt hL P z = some (-(c : ℂ)) ∨
            CT.valAt hL P z = some (DiskAut.reflect (c : ℂ)) ∨
            CT.valAt hL P z = some (-DiskAut.reflect (c : ℂ))) ∧
          (CT.ramIdx hL P z = 1 ∨ CT.ramIdx hL P z = 2))) :=
  lemma_3_3_gap_genus_and_branch_values_proved CT L hL a w hwa u hu_trans hpower

/-- Corollary 3.4 (Adjacent gaps): if two gaps in a common function field `L` have
endpoints `x` and `J(x)` for a connector `J`, then `L` has genus `≥ 2`. -/
theorem corollary_3_4_adjacent_gaps
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (L : IntermediateField ℂ Ω) (hL : IsFunctionField1 L)
    (a : ℕ+) (w₁ w₂ : ChainWord) (hw₁ : w₁.Above a) (hw₂ : w₂.Above a)
    (u₁ : Fin (w₁.len + 1) → L) (u₂ : Fin (w₂.len + 1) → L)
    (hu₁_trans : Transcendental ℂ (u₁ 0)) (hu₂_trans : Transcendental ℂ (u₂ 0))
    (hp₁ : ∀ j : Fin w₁.len,
      ((u₁ j.succ : Ω) ^ ((w₁.levels j : ℕ) / w₁.junctionGcd a j.succ)) =
        (w₁.maps j).evalField ((u₁ j.castSucc : Ω) ^ ((w₁.levels j : ℕ) / w₁.junctionGcd a j.castSucc)))
    (hp₂ : ∀ j : Fin w₂.len,
      ((u₂ j.succ : Ω) ^ ((w₂.levels j : ℕ) / w₂.junctionGcd a j.succ)) =
        (w₂.maps j).evalField ((u₂ j.castSucc : Ω) ^ ((w₂.levels j : ℕ) / w₂.junctionGcd a j.castSucc)))
    (J : DiskAut) (hJ : J.IsConnector)
    (hadj : ((u₂ 0 : Ω) ^ ((a : ℕ) / w₂.junctionGcd a 0)) =
      J.evalField ((u₁ (Fin.last w₁.len) : Ω) ^ ((a : ℕ) / w₁.junctionGcd a (Fin.last w₁.len)))) :
    2 ≤ CT.genus L hL :=
  corollary_3_4_adjacent_gaps_proved CT L hL a w₁ w₂ hw₁ hw₂ u₁ u₂ hu₁_trans hu₂_trans hp₁ hp₂ J hJ hadj

/-- Corollary 3.4 remark: any function field containing a gap's intermediate powers strictly
contains either rational endpoint field `ℂ(y)` and `ℂ(z)`. -/
theorem corollary_3_4_gap_strict_gt_endpoint
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (L : IntermediateField ℂ Ω) (hL : IsFunctionField1 L)
    (a : ℕ+) (w : ChainWord) (hwa : w.Above a)
    (u : Fin (w.len + 1) → L)
    (hu_trans : Transcendental ℂ (u 0))
    (hpower : ∀ j : Fin w.len,
      ((u j.succ : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ)) =
        (w.maps j).evalField ((u j.castSucc : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.castSucc))) :
    IntermediateField.adjoin ℂ ({((u 0 : Ω) ^ ((a : ℕ) / w.junctionGcd a 0))} : Set Ω) ≠ L ∧
    IntermediateField.adjoin ℂ
      ({((u (Fin.last w.len) : Ω) ^ ((a : ℕ) / w.junctionGcd a (Fin.last w.len)))} : Set Ω) ≠ L :=
  corollary_3_4_gap_strict_gt_endpoint_proved CT L hL a w hwa u hu_trans hpower

/-! ### Section 4: An automorphism at the end of a gap -/

/-- Lemma 4.1 (End action): for a gap `(w, v)` with endpoints `(y, z)` and intermediate
powers `u_j ∈ E`, if `Q ≤ E` contains `y` and `E = Q(z)` is a proper extension of `Q`,
then there is `σ ∈ Aut_Q(E)` with `σ(z) ≠ z` such that either `σ(z) = λ z` for a
nonidentity root of unity `λ`, or `(z, σ(z))` are the powered endpoints of a fold
`foldFromGap w i D` with `D = L R_λ L⁻¹`, `L = M_{i+1}`, `λ = exp(i θ)` of prime order
and `|sin(θ/2)| ≥ √3 / 2`. -/
theorem lemma_4_1_end_action
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (a : ℕ+) (w : ChainWord) (hwa : w.Above a)
    (v : Fin (w.len + 1) → Ω) (hv : w.IsChainTuple v)
    (E Q : IntermediateField ℂ Ω) (hQE : Q ≤ E) (hprop : Q ≠ E)
    (huE : ∀ j : Fin (w.len + 1), (v j) ^ (w.junctionGcd a j) ∈ E)
    (hyQ : (v 0) ^ (a : ℕ) ∈ Q)
    (z : E) (hz_eq : (z : Ω) = (v (Fin.last w.len)) ^ (a : ℕ))
    (hzGen : ∀ x : Ω, x ∈ E ↔ x ∈ IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {(z : Ω)})) :
    ∃ σ : E ≃ₐ[ℂ] E,
      (∀ q : E, (q : Ω) ∈ Q → σ q = q) ∧
      σ z ≠ z ∧
      ((∃ (lam : Circle) (n : ℕ), 0 < n ∧ lam ≠ 1 ∧ lam ^ n = 1 ∧
          (σ z : Ω) = algebraMap ℂ Ω (lam : ℂ) * (z : Ω)) ∨
        (∃ (i : Fin w.len) (p : ℕ) (θ : ℝ) (lam : Circle),
          Nat.Prime p ∧ lam ≠ 1 ∧ lam ^ p = 1 ∧
          (lam : ℂ) = Complex.exp (θ * Complex.I) ∧
          Real.sqrt 3 / 2 ≤ |Real.sin (θ / 2)| ∧
          ∃ (hD : (w.maps i * DiskAut.ofCircle lam * (w.maps i)⁻¹).IsConnector)
            (vFold : Fin ((w.foldFromGap i (w.maps i * DiskAut.ofCircle lam * (w.maps i)⁻¹) hD).len + 1) → Ω),
            (w.foldFromGap i (w.maps i * DiskAut.ofCircle lam * (w.maps i)⁻¹) hD).IsChainTuple vFold ∧
            (vFold 0) ^ (a : ℕ) = (z : Ω) ∧
            (vFold (Fin.last _)) ^ (a : ℕ) = (σ z : Ω))) :=
  lemma_4_1_end_action_proved a w hwa v hv E Q hQE hprop huE hyQ z hz_eq hzGen

/-! ### Section 5: Paths with two end actions -/

/-- Section 5.1: conjugating a nonidentity rotation `R` by a connector `J` yields a
connector whose unique interior fixed point is `J(0) ≠ 0`. -/
theorem prop_5_1_conj_rot_is_connector (J : DiskAut) (hJ : J.IsConnector)
    (R : Circle) (hR : R ≠ 1) :
    (J * DiskAut.ofCircle R * J⁻¹).IsConnector ∧
    (∀ z : Complex.UnitDisc,
      (J * DiskAut.ofCircle R * J⁻¹).evalDisc z = z ↔ z = J.evalDisc 0) :=
  prop_5_1_conj_rot_is_connector_proved J hJ R hR

/-- Section 5.2 (Common fixed point): every finite subgroup of `Aut(𝔻)` has a common fixed
point in `𝔻`. -/
theorem prop_5_2_finite_subgroup_fixed_point (H : Subgroup DiskAut)
    (hfin : (H : Set DiskAut).Finite) :
    ∃ c : Complex.UnitDisc, ∀ g ∈ H, g.evalDisc c = c :=
  prop_5_2_finite_subgroup_fixed_point_proved H hfin

/-- Section 5.2 (`k = 0`, two rotations): no finite subgroup of `Aut(𝔻)` contains two
nonidentity rotations with distinct interior centers. -/
theorem prop_5_2_two_rotations_infinite (R₁ R₂ : Circle) (hR₁ : R₁ ≠ 1) (hR₂ : R₂ ≠ 1)
    (J : DiskAut) (hJ : J.IsConnector) :
    ¬ (Subgroup.closure ({DiskAut.ofCircle R₁, J⁻¹ * DiskAut.ofCircle R₂ * J} : Set DiskAut) :
        Set DiskAut).Finite :=
  prop_5_2_two_rotations_infinite_proved R₁ R₂ hR₁ hR₂ J hJ

/-- Section 5.5 (Hyperbolic displacement & cosine rule): `δ(M⁻¹) = δ(M)`, rotation
invariance, the exact cosine identity `sinh(δ(D)/2) = sinh(s) |sin(θ/2)|`, and strict
growth `δ(D) > δ(L⁻¹)` whenever `|sin(θ/2)| ≥ √3 / 2`. -/
theorem prop_5_5_displacement_cosine (L : DiskAut) (hL : L.IsConnector)
    (ζ₁ ζ₂ : Circle) (θ : ℝ) :
    L⁻¹.displacement = L.displacement ∧
    (DiskAut.ofCircle ζ₁ * L * DiskAut.ofCircle ζ₂).displacement = L.displacement ∧
    let lam : Circle := Circle.exp θ
    let D : DiskAut := L * DiskAut.ofCircle lam * L⁻¹
    let s : ℝ := L.displacement
    Real.sinh (D.displacement / 2) = Real.sinh s * |Real.sin (θ / 2)| ∧
    (Real.sqrt 3 / 2 ≤ |Real.sin (θ / 2)| →
      Real.sqrt 3 * Real.cosh (s / 2) ≤ Real.sinh (D.displacement / 2) / Real.sinh (s / 2) ∧
      1 < Real.sinh (D.displacement / 2) / Real.sinh (s / 2) ∧
      L⁻¹.displacement < D.displacement) :=
  prop_5_5_displacement_cosine_proved L hL ζ₁ ζ₂ θ

/-- Section 5.5 (Fold displacement palindromicity and strict lexicographic increase):
the displacement list of every fold is palindromic, and replacing a gap by `foldFromGap w i D`
with `δ(M_i⁻¹) < δ(D)` strictly increases its reversed displacement list in lexicographic
order. -/
theorem prop_5_5_fold_palindromic_and_lex_growth :
    (∀ w : ChainWord, w.IsFold → w.dispList.reverse = w.dispList) ∧
    (∀ (w : ChainWord) (i : Fin w.len) (D : DiskAut) (hD : D.IsConnector),
      (w.maps i)⁻¹.displacement < D.displacement →
      List.Lex (· < ·) w.dispList.reverse (w.foldFromGap i D hD).dispList) :=
  prop_5_5_fold_palindromic_and_lex_growth_proved

/-- Section 5.4 (One-gap example): for a level-2 insertion leaf `z² = M(y²)` over a
subfield `Q` containing `y` with `z ∉ Q`, the nontrivial automorphism of `Q(z)` over `Q`
sends `z ↦ -z`. -/
theorem prop_5_4_one_gap_example
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (Q : IntermediateField ℂ Ω) (M : DiskAut) (y z : Ω)
    (hy : y ∈ Q) (hz_not : z ∉ Q) (hz2 : z ^ 2 = M.evalField (y ^ 2))
    (hden : 1 + algebraMap ℂ Ω (conj (M.shift : ℂ)) * y ^ 2 ≠ 0) :
    ∀ σ : IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {z}) ≃ₐ[ℂ]
          IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {z}),
      (∀ q : IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {z}), (q : Ω) ∈ Q → σ q = q) →
      (σ ⟨z, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩ : Ω) ≠ z →
      (σ ⟨z, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩ : Ω) = -z :=
  prop_5_4_one_gap_example_proved Q M y z hy hz_not hz2 hden

/-- Proposition 5.1: for any path of length `k ≥ 0` in a function field `F` with two end
actions `s_L, s_R ∈ Aut_ℂ(F)`, under `CurveTheory` and the level-induction hypothesis on
`S \ {a}`, the subgroup `⟨s_L, s_R⟩ ≤ Aut_ℂ(F)` is infinite. -/
theorem proposition_5_1_path
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (F : IntermediateField ℂ Ω) (hF : IsFunctionField1 F)
    (P : PathData F a)
    (hP_in : ∀ j : Fin P.len, (P.gaps j).word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (sL sR : F ≃ₐ[ℂ] F)
    (hL : EndAction F a P.zL sL) (hR : EndAction F a P.zR sR)
    (hL_in : hL.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (hR_in : hR.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+)) :
    ¬ (Subgroup.closure ({sL, sR} : Set (F ≃ₐ[ℂ] F)) : Set (F ≃ₐ[ℂ] F)).Finite :=
  PathInduction.proposition_5_1_path_proved CT S a hIH F hF P hP_in sL sR hL hR hL_in hR_in

/-- Section 6 (Shortest generating arc): in a cycle of `n ≥ 2` gaps joined by connectors
generating `F`, a shortest consecutive arc of gaps whose endpoints generate `F` has length
`m` satisfying `1 ≤ m ≤ n - 1`. -/
theorem prop_6_shortest_arc_bounds
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (n : ℕ) (hn : 2 ≤ n)
    (F : IntermediateField ℂ Ω)
    (ell r : Fin n → F)
    (J : Fin n → DiskAut)
    (hconn : ∀ k : Fin n, (ell ⟨(k.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)⟩ : Ω) =
      (J k).evalField (r k : Ω))
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (fun k : Fin n => (ell k : Ω)) ∪ Set.range (fun k : Fin n => (r k : Ω))) = F) :
    ∃ (start m : ℕ), 1 ≤ m ∧ m ≤ n - 1 ∧
      IntermediateField.adjoin ℂ
        ({ x : Ω | ∃ j : Fin m,
          x = (ell ⟨(start + j.1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)⟩ : Ω) ∨
          x = (r ⟨(start + j.1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)⟩ : Ω) }) = F ∧
      ∀ (start' m' : ℕ), 1 ≤ m' → m' < m →
        IntermediateField.adjoin ℂ
          ({ x : Ω | ∃ j : Fin m',
            x = (ell ⟨(start' + j.1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)⟩ : Ω) ∨
            x = (r ⟨(start' + j.1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)⟩ : Ω) }) ≠ F :=
  prop_6_shortest_arc_bounds_proved n hn F ell r J hconn hgen

/-! ### Section 8: Discussion -/

/-- Section 8: full uniqueness of reduced expressions in `⟨G_m⟩` (composed right to left,
`f_r ⋯ f_1`): if two reduced words agree up to exterior rotations `ρ₀, ρr`, then they have
the same length, the same level sequence, and differ only by intermediate rotations
`f'_j · ρ_{j-1} = ρ_j · f_j`. -/
theorem corollary_8_unique_reduced_word_of_circle
    (hCircle : Function.Injective circleAmalgamHom)
    (r r' : ℕ) (ms : Fin r → ℕ+) (ms' : Fin r' → ℕ+)
    (hne : ∀ (j : Fin r) (hj : j.1 + 1 < r), ms j ≠ ms ⟨j.1 + 1, hj⟩)
    (hne' : ∀ (j : Fin r') (hj : j.1 + 1 < r'), ms' j ≠ ms' ⟨j.1 + 1, hj⟩)
    (f : ∀ j : Fin r, liftGroup (ms j))
    (f' : ∀ j : Fin r', liftGroup (ms' j))
    (hf : ∀ j : Fin r, (f j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup)
    (hf' : ∀ j : Fin r', (f' j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup)
    (ρ₀ ρr : Circle)
    (heq : (List.ofFn (fun j : Fin r' => (f' j : DiffOmegaPosCircle))).reverse.prod *
        DiffOmegaPosCircle.rotation ρ₀ =
      DiffOmegaPosCircle.rotation ρr *
        (List.ofFn (fun j : Fin r => (f j : DiffOmegaPosCircle))).reverse.prod) :
    ∃ (hr : r' = r),
      (∀ j : Fin r, ms' (j.cast hr.symm) = ms j) ∧
      ∃ ρ : Fin (r + 1) → Circle,
        ρ 0 = ρ₀ ∧ ρ (Fin.last r) = ρr ∧
        ∀ j : Fin r,
          (f' (j.cast hr.symm) : DiffOmegaPosCircle) * DiffOmegaPosCircle.rotation (ρ j.castSucc) =
            DiffOmegaPosCircle.rotation (ρ j.succ) * (f j : DiffOmegaPosCircle) :=
  AmalgamCore.corollary_8_unique_reduced_word_of_circle_proved hCircle r r' ms ms' hne hne' f f' hf hf' ρ₀ ρr heq

/-- Section 8: full uniqueness of reduced expressions in `⟨G_m⟩` (composed right to left,
`f_r ⋯ f_1`), under the curve theory `CurveTheoryHyp`: if two reduced words agree up to exterior
rotations `ρ₀, ρr`, then they have the same length, the same level sequence, and differ only by
intermediate rotations `f'_j · ρ_{j-1} = ρ_j · f_j`. -/
theorem corollary_8_unique_reduced_word
    (hCurve : CurveTheoryHyp)
    (r r' : ℕ) (ms : Fin r → ℕ+) (ms' : Fin r' → ℕ+)
    (hne : ∀ (j : Fin r) (hj : j.1 + 1 < r), ms j ≠ ms ⟨j.1 + 1, hj⟩)
    (hne' : ∀ (j : Fin r') (hj : j.1 + 1 < r'), ms' j ≠ ms' ⟨j.1 + 1, hj⟩)
    (f : ∀ j : Fin r, liftGroup (ms j))
    (f' : ∀ j : Fin r', liftGroup (ms' j))
    (hf : ∀ j : Fin r, (f j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup)
    (hf' : ∀ j : Fin r', (f' j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup)
    (ρ₀ ρr : Circle)
    (heq : (List.ofFn (fun j : Fin r' => (f' j : DiffOmegaPosCircle))).reverse.prod *
        DiffOmegaPosCircle.rotation ρ₀ =
      DiffOmegaPosCircle.rotation ρr *
        (List.ofFn (fun j : Fin r => (f j : DiffOmegaPosCircle))).reverse.prod) :
    ∃ (hr : r' = r),
      (∀ j : Fin r, ms' (j.cast hr.symm) = ms j) ∧
      ∃ ρ : Fin (r + 1) → Circle,
        ρ 0 = ρ₀ ∧ ρ (Fin.last r) = ρr ∧
        ∀ j : Fin r,
          (f' (j.cast hr.symm) : DiffOmegaPosCircle) * DiffOmegaPosCircle.rotation (ρ j.castSucc) =
            DiffOmegaPosCircle.rotation (ρ j.succ) * (f j : DiffOmegaPosCircle) :=
  corollary_8_unique_reduced_word_of_circle (theorem_1_1_circle_amalgam hCurve)
    r r' ms ms' hne hne' f f' hf hf' ρ₀ ρr heq

/-- Section 8: for irrational `q`, no positive real rescaling `d` makes both `d · 1` and
`d · q` integers. -/
theorem prop_8_irrational_no_common_scale {q : ℝ} (hq : Irrational q) :
    ¬ ∃ (d : ℝ) (m₁ m₂ : ℤ), 0 < d ∧ d * 1 = (m₁ : ℝ) ∧ d * q = (m₂ : ℝ) :=
  prop_8_irrational_no_common_scale_proved hq

/-- Section 8: for irrational `q`, the coordinates `e^{2πix}` and `e^{2πiqx}` satisfy no
nonzero polynomial relation over `ℂ`. -/
theorem theorem_8_irrational_exp_no_poly_relation {q : ℝ} (hq : Irrational q)
    (P : MvPolynomial (Fin 2) ℂ)
    (hP : ∀ x : ℝ, MvPolynomial.eval
      ![Complex.exp (2 * Real.pi * Complex.I * x),
        Complex.exp (2 * Real.pi * Complex.I * (q * x))] P = 0) :
    P = 0 :=
  irrational_exp_no_poly_relation hq P hP

end MobiusLifts
