/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Hyperbolic Geometry and Automorphism Bounds on `𝔻`

Built directly on `MobiusLifts.Defs.DiskAut`, this module proves unconditionally (using only
Lean's three standard foundations):

1. Action laws (`evalDisc_one`, `evalDisc_mul`, `evalDisc_inv_evalDisc`, `evalDisc_injective`),
   rotation homomorphism `ofCircleHom`, connector invariance under inversion and conjugation,
   and commutation of `evalC` with circle reflection `b ↦ 1 / conj b` away from `0` and poles.
2. Poincaré isometry `hypDist_evalDisc`, symmetry, positivity, `displacement_inv` (palindromicity),
   and two-sided rotation invariance of `displacement`.
3. Exact Section 5.5 hyperbolic cosine identity for `D = L * ofCircle (Circle.exp θ) * L⁻¹`:
   `sinh (displacement D / 2) = sinh (displacement L) * |sin (θ / 2)|`, yielding
   `sinh (displacement D / 2) / sinh (displacement L / 2) ≥ √3 * cosh (displacement L / 2) > 1`
   and `displacement D > displacement L⁻¹` whenever `L.IsConnector` and `|sin (θ / 2)| ≥ √3 / 2`,
   together with the Lemma 4.1 prime-order power selection lemma.
4. Corollary 3.4 antipodal midpoint obstruction (`connector_image_antipodal_ne`) and
   hyperbolic midpoint invariance (`isHypMidpoint_evalDisc`, `isHypMidpoint_zero_antipodal`).
5. Section 5.2 (`k = 0`, two rotations) impossibility: every finite subgroup of `DiskAut`
   fixes a point of `𝔻` (`finite_subgroup_exists_fixed_point`), hence
   `⟨ofCircle ζ₁, J⁻¹ * ofCircle ζ₂ * J⟩` is infinite for `ζ₁ ≠ 1`, `ζ₂ ≠ 1`, and connector `J`.
-/

@[expose] public section

namespace MobiusLifts.DiskAut

open Complex
open scoped Complex.UnitDisc ComplexConjugate BigOperators

noncomputable section

/-! ### Action laws, rotations, connectors, and reflection -/

@[simp]
lemma evalDisc_one (z : Complex.UnitDisc) : (1 : DiskAut).evalDisc z = z := by
  apply Complex.UnitDisc.coe_injective
  change DiskAut.one.evalC z = (z : ℂ)
  simp [DiskAut.one, DiskAut.evalC]

lemma evalDisc_mul (M₂ M₁ : DiskAut) (z : Complex.UnitDisc) :
    (M₂ * M₁).evalDisc z = M₂.evalDisc (M₁.evalDisc z) := by
  apply Complex.UnitDisc.coe_injective
  exact mul_evalC M₂ M₁ (le_of_lt z.norm_lt_one)

lemma evalDisc_inv_evalDisc (M : DiskAut) (z : Complex.UnitDisc) :
    M⁻¹.evalDisc (M.evalDisc z) = z := by
  apply Complex.UnitDisc.coe_injective
  exact inv_evalC M (le_of_lt z.norm_lt_one)

lemma evalDisc_evalDisc_inv (M : DiskAut) (z : Complex.UnitDisc) :
    M.evalDisc (M⁻¹.evalDisc z) = z := by
  rw [← evalDisc_mul, mul_inv_cancel, evalDisc_one]

lemma evalDisc_injective (M : DiskAut) : Function.Injective M.evalDisc := by
  intro z w h
  have := congrArg M⁻¹.evalDisc h
  simpa [evalDisc_inv_evalDisc] using this

@[simp]
lemma evalC_ofCircle (ζ : Circle) (z : ℂ) : (ofCircle ζ).evalC z = (ζ : ℂ) * z := by
  simp [ofCircle, evalC]

@[simp]
lemma evalDisc_ofCircle_zero (ζ : Circle) : (ofCircle ζ).evalDisc 0 = 0 := by
  apply Complex.UnitDisc.coe_injective
  simp [evalC, ofCircle]

/-- Pure rotations as a group homomorphism `S¹ →* DiskAut`. -/
def ofCircleHom : Circle →* DiskAut where
  toFun := ofCircle
  map_one' := rfl
  map_mul' ζ₁ ζ₂ := ext_of_evalDisc fun z => by
    apply Complex.UnitDisc.coe_injective
    rw [evalDisc_mul]
    simp [evalC_ofCircle, mul_assoc]

lemma ofCircle_injective : Function.Injective ofCircle := by
  intro ζ₁ ζ₂ h
  exact congrArg DiskAut.rot h

lemma isConnector_inv_iff (M : DiskAut) : M⁻¹.IsConnector ↔ M.IsConnector := by
  rw [isConnector_iff_shift_ne_zero, isConnector_iff_shift_ne_zero]
  change -(M.rot • M.shift) ≠ 0 ↔ M.shift ≠ 0
  rw [ne_eq, ne_eq, ← Complex.UnitDisc.coe_injective.eq_iff, ← Complex.UnitDisc.coe_injective.eq_iff]
  simp only [Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_circle_smul, Complex.UnitDisc.coe_zero,
    neg_eq_zero, mul_eq_zero, Circle.coe_ne_zero, false_or]

lemma isConnector_conj_rot (J : DiskAut) (hJ : J.IsConnector) (ζ : Circle) (hζ : ζ ≠ 1) :
    (J * ofCircle ζ * J⁻¹).IsConnector := by
  intro h0
  have hfix : (J * ofCircle ζ * J⁻¹).evalDisc 0 = 0 := Complex.UnitDisc.coe_injective h0
  have h1 : (ofCircle ζ).evalDisc (J⁻¹.evalDisc 0) = J⁻¹.evalDisc 0 := by
    have := congrArg J⁻¹.evalDisc hfix
    simpa [evalDisc_mul, evalDisc_inv_evalDisc] using this
  have h1C : (ζ : ℂ) * (J⁻¹.evalDisc 0 : ℂ) = (J⁻¹.evalDisc 0 : ℂ) := by
    have h1' := congrArg Complex.UnitDisc.coe h1
    change (ofCircle ζ).evalC (J⁻¹.evalDisc 0 : ℂ) = (J⁻¹.evalDisc 0 : ℂ) at h1'
    simpa [evalC_ofCircle] using h1'
  have hJinv : (J⁻¹.evalDisc 0 : ℂ) ≠ 0 := by
    intro hc
    exact (isConnector_inv_iff J).mpr hJ hc
  have hζ1 : (ζ : ℂ) = 1 := by
    have : ((ζ : ℂ) - 1) * (J⁻¹.evalDisc 0 : ℂ) = 0 := by linear_combination h1C
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hJinv)
  exact hζ (Circle.coe_injective hζ1)

/-- Every disk automorphism commutes with circle reflection `b ↦ 1 / conj b`
away from `0`, its zero `-M.shift`, and its pole `-1 / conj M.shift`. -/
theorem evalC_reflect (M : DiskAut) (z : ℂ) (hz : z ≠ 0)
    (h1 : 1 + conj (M.shift : ℂ) * z ≠ 0)
    (h2 : z + (M.shift : ℂ) ≠ 0) :
    M.evalC (reflect z) = reflect (M.evalC z) := by
  unfold evalC reflect
  have hzbar : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  have hrot_inv : (M.rot : ℂ) * conj (M.rot : ℂ) = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  have hnum : (conj z)⁻¹ + (M.shift : ℂ) = (1 + (M.shift : ℂ) * conj z) / conj z := by
    rw [eq_div_iff hzbar, add_mul, inv_mul_cancel₀ hzbar]
  have hden : 1 + conj (M.shift : ℂ) * (conj z)⁻¹ =
      (conj z + conj (M.shift : ℂ)) / conj z := by
    rw [eq_div_iff hzbar, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hzbar, mul_one]
  have hconj2 : conj z + conj (M.shift : ℂ) ≠ 0 := by
    have : conj (z + (M.shift : ℂ)) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr h2
    simpa [map_add] using this
  have hconj1 : 1 + (M.shift : ℂ) * conj z ≠ 0 := by
    have : conj (1 + conj (M.shift : ℂ) * z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr h1
    simpa [map_add, map_mul] using this
  have hconj_rot : conj (M.rot : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr M.rot.coe_ne_zero
  rw [hnum, hden, mul_div_assoc, div_div_div_cancel_right₀ hzbar]
  simp only [map_div₀, map_mul, map_add, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [inv_div, ← mul_div_assoc, div_eq_div_iff hconj2 (mul_ne_zero hconj_rot hconj2)]
  calc (M.rot : ℂ) * (1 + (M.shift : ℂ) * conj z) * (conj (M.rot : ℂ) * (conj z + conj (M.shift : ℂ)))
      = ((M.rot : ℂ) * conj (M.rot : ℂ)) * (1 + (M.shift : ℂ) * conj z) * (conj z + conj (M.shift : ℂ)) := by ring
    _ = (1 + (M.shift : ℂ) * conj z) * (conj z + conj (M.shift : ℂ)) := by rw [hrot_inv, one_mul]

/-! ### Hyperbolic distance and Poincaré isometry -/

/-- The Möbius difference `(z - w) / (1 - conj w * z)` for `z, w ∈ 𝔻`. -/
def mobiusDiff (z w : Complex.UnitDisc) : ℂ :=
  ((z : ℂ) - (w : ℂ)) / (1 - conj (w : ℂ) * (z : ℂ))

lemma one_sub_conj_mul_ne_zero (z w : Complex.UnitDisc) :
    (1 : ℂ) - conj (w : ℂ) * (z : ℂ) ≠ 0 := by
  have h := denom_ne_zero_of_norm_le_one (-w) (le_of_lt z.norm_lt_one)
  simpa [Complex.UnitDisc.coe_neg, sub_eq_add_neg] using h

lemma norm_mobiusDiff_lt_one (z w : Complex.UnitDisc) : ‖mobiusDiff z w‖ < 1 := by
  have h := norm_evalC_lt_one ⟨1, -w⟩ z
  simpa [mobiusDiff, evalC, Complex.UnitDisc.coe_neg, sub_eq_add_neg] using h

lemma norm_mobiusDiff_symm (z w : Complex.UnitDisc) : ‖mobiusDiff z w‖ = ‖mobiusDiff w z‖ := by
  unfold mobiusDiff
  rw [norm_div, norm_div, norm_sub_rev (z : ℂ) (w : ℂ)]
  have hden : ‖(1 : ℂ) - conj (w : ℂ) * (z : ℂ)‖ = ‖(1 : ℂ) - conj (z : ℂ) * (w : ℂ)‖ := by
    rw [← Complex.norm_conj (1 - conj (w : ℂ) * (z : ℂ))]
    simp [mul_comm]
  rw [hden]

@[simp]
lemma mobiusDiff_self (z : Complex.UnitDisc) : mobiusDiff z z = 0 := by
  simp [mobiusDiff]

@[simp]
lemma norm_mobiusDiff_zero_right (z : Complex.UnitDisc) : ‖mobiusDiff z 0‖ = ‖(z : ℂ)‖ := by
  simp [mobiusDiff]

@[simp]
lemma norm_mobiusDiff_zero_left (z : Complex.UnitDisc) : ‖mobiusDiff 0 z‖ = ‖(z : ℂ)‖ := by
  rw [norm_mobiusDiff_symm, norm_mobiusDiff_zero_right]

lemma mobiusDiff_eq_zero_iff (z w : Complex.UnitDisc) : mobiusDiff z w = 0 ↔ z = w := by
  unfold mobiusDiff
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact Complex.UnitDisc.coe_injective (sub_eq_zero.mp h)
    · exact absurd h (one_sub_conj_mul_ne_zero z w)
  · rintro rfl
    left; exact sub_self _

/-- Every `M ∈ DiskAut` preserves `‖mobiusDiff z w‖`. -/
theorem norm_mobiusDiff_evalDisc (M : DiskAut) (z w : Complex.UnitDisc) :
    ‖mobiusDiff (M.evalDisc z) (M.evalDisc w)‖ = ‖mobiusDiff z w‖ := by
  unfold mobiusDiff
  simp only [coe_evalDisc, evalC]
  set a : ℂ := (M.shift : ℂ)
  set dz : ℂ := 1 + conj a * (z : ℂ)
  set dw : ℂ := 1 + conj a * (w : ℂ)
  set dwbar : ℂ := 1 + a * conj (w : ℂ)
  have hdz : dz ≠ 0 := denom_ne_zero_of_norm_le_one M.shift (le_of_lt z.norm_lt_one)
  have hdw : dw ≠ 0 := denom_ne_zero_of_norm_le_one M.shift (le_of_lt w.norm_lt_one)
  have hconj_dw : conj dw = dwbar := by simp [dw, dwbar]
  have hdwbar : dwbar ≠ 0 := hconj_dw ▸ (map_ne_zero (starRingEnd ℂ)).mpr hdw
  have h1a : (1 : ℂ) - a * conj a ≠ 0 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast (sub_pos.mpr M.shift.normSq_lt_one).ne'
  have hrot_conj : conj (M.rot : ℂ) * (M.rot : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  have hnum : (M.rot : ℂ) * ((z : ℂ) + a) / dz - (M.rot : ℂ) * ((w : ℂ) + a) / dw =
      (M.rot : ℂ) * (1 - a * conj a) * ((z : ℂ) - (w : ℂ)) / (dz * dw) := by
    rw [div_sub_div _ _ hdz hdw]
    congr 1
    dsimp only [dz, dw]; ring
  have hden : (1 : ℂ) - conj ((M.rot : ℂ) * ((w : ℂ) + a) / dw) *
        ((M.rot : ℂ) * ((z : ℂ) + a) / dz) =
      (1 - a * conj a) * (1 - conj (w : ℂ) * (z : ℂ)) / (dwbar * dz) := by
    simp only [map_div₀, map_mul, map_add, hconj_dw]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hdwbar hdz)]
    congr 1
    dsimp only [dwbar, dz]
    calc (1 + a * conj (w : ℂ)) * (1 + conj a * (z : ℂ)) -
          conj (M.rot : ℂ) * (conj (w : ℂ) + conj a) * ((M.rot : ℂ) * ((z : ℂ) + a))
        = (1 + a * conj (w : ℂ)) * (1 + conj a * (z : ℂ)) -
          (conj (M.rot : ℂ) * (M.rot : ℂ)) * (conj (w : ℂ) + conj a) * ((z : ℂ) + a) := by ring
      _ = (1 + a * conj (w : ℂ)) * (1 + conj a * (z : ℂ)) -
          1 * (conj (w : ℂ) + conj a) * ((z : ℂ) + a) := by rw [hrot_conj]
      _ = (1 - a * conj a) * (1 - conj (w : ℂ) * (z : ℂ)) := by ring
  rw [hnum, hden]
  have hrat :
      ((M.rot : ℂ) * (1 - a * conj a) * ((z : ℂ) - (w : ℂ)) / (dz * dw)) /
      ((1 - a * conj a) * (1 - conj (w : ℂ) * (z : ℂ)) / (dwbar * dz)) =
      ((M.rot : ℂ) * (dwbar / dw)) *
        (((z : ℂ) - (w : ℂ)) / (1 - conj (w : ℂ) * (z : ℂ))) := by
    set X := (z : ℂ) - (w : ℂ)
    set Y := 1 - conj (w : ℂ) * (z : ℂ)
    set K := 1 - a * conj a
    rw [mul_comm dz dw, ← div_div, ← div_div, div_div_div_cancel_right₀ hdz]
    calc (M.rot : ℂ) * K * X / dw / (K * Y / dwbar)
        = (M.rot : ℂ) * (dwbar / dw) * (K / K) * (X / Y) := by
          simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
      _ = (M.rot : ℂ) * (dwbar / dw) * (X / Y) := by rw [div_self h1a, mul_one]
  rw [hrat, norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_div]
  have hnorm_dw : ‖dwbar‖ = ‖dw‖ := by rw [← hconj_dw, Complex.norm_conj]
  rw [hnorm_dw, div_self (norm_ne_zero_iff.mpr hdw), one_mul]

lemma hypDist_eq_log (z w : Complex.UnitDisc) :
    hypDist z w = Real.log ((1 + ‖mobiusDiff z w‖) / (1 - ‖mobiusDiff z w‖)) := rfl

lemma hypDist_symm (z w : Complex.UnitDisc) : hypDist z w = hypDist w z := by
  rw [hypDist_eq_log, hypDist_eq_log, norm_mobiusDiff_symm]

@[simp]
lemma hypDist_self (z : Complex.UnitDisc) : hypDist z z = 0 := by
  simp [hypDist_eq_log]

lemma hypDist_nonneg (z w : Complex.UnitDisc) : 0 ≤ hypDist z w := by
  rw [hypDist_eq_log]
  apply Real.log_nonneg
  have hlt := norm_mobiusDiff_lt_one z w
  have hnn := norm_nonneg (mobiusDiff z w)
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma hypDist_eq_zero_iff (z w : Complex.UnitDisc) : hypDist z w = 0 ↔ z = w := by
  rw [hypDist_eq_log]
  have hlt := norm_mobiusDiff_lt_one z w
  have hnn := norm_nonneg (mobiusDiff z w)
  have hpos : 0 < (1 + ‖mobiusDiff z w‖) / (1 - ‖mobiusDiff z w‖) :=
    div_pos (by linarith) (by linarith)
  rw [Real.log_eq_zero]
  constructor
  · intro h
    rcases h with h0 | h1 | hm1
    · linarith
    · rw [div_eq_one_iff_eq (by linarith)] at h1
      have hr0 : ‖mobiusDiff z w‖ = 0 := by linarith
      exact (mobiusDiff_eq_zero_iff z w).mp (norm_eq_zero.mp hr0)
    · linarith
  · rintro rfl
    right; left; simp

theorem hypDist_evalDisc (M : DiskAut) (z w : Complex.UnitDisc) :
    hypDist (M.evalDisc z) (M.evalDisc w) = hypDist z w := by
  rw [hypDist_eq_log, hypDist_eq_log, norm_mobiusDiff_evalDisc]

lemma displacement_eq_log (M : DiskAut) :
    M.displacement = Real.log ((1 + ‖(M.shift : ℂ)‖) / (1 - ‖(M.shift : ℂ)‖)) := by
  unfold displacement
  rw [hypDist_eq_log, norm_mobiusDiff_zero_left]
  simp [evalC_zero, Circle.norm_coe]

lemma displacement_nonneg (M : DiskAut) : 0 ≤ M.displacement := hypDist_nonneg 0 (M.evalDisc 0)

lemma displacement_pos_iff_isConnector (M : DiskAut) : 0 < M.displacement ↔ M.IsConnector := by
  unfold displacement IsConnector
  constructor
  · intro h h0
    have hz : M.evalDisc 0 = 0 := Complex.UnitDisc.coe_injective h0
    rw [hz, hypDist_self] at h
    exact lt_irrefl 0 h
  · intro hne
    have hnn := hypDist_nonneg 0 (M.evalDisc 0)
    have hne0 : hypDist 0 (M.evalDisc 0) ≠ 0 := by
      intro h0
      exact hne (congrArg Subtype.val ((hypDist_eq_zero_iff 0 (M.evalDisc 0)).mp h0).symm)
    exact lt_of_le_of_ne hnn hne0.symm

/-- Palindromicity: `δ(M⁻¹) = δ(M)`. -/
theorem displacement_inv (M : DiskAut) : M⁻¹.displacement = M.displacement := by
  unfold displacement
  calc hypDist 0 (M⁻¹.evalDisc 0)
      = hypDist (M.evalDisc 0) (M.evalDisc (M⁻¹.evalDisc 0)) :=
        (hypDist_evalDisc M 0 (M⁻¹.evalDisc 0)).symm
    _ = hypDist (M.evalDisc 0) 0 := by rw [evalDisc_evalDisc_inv]
    _ = hypDist 0 (M.evalDisc 0) := hypDist_symm _ _

/-- Left rotation invariance: `δ(R_ζ M) = δ(M)`. -/
theorem displacement_ofCircle_mul (ζ : Circle) (M : DiskAut) :
    (ofCircle ζ * M).displacement = M.displacement := by
  unfold displacement
  calc hypDist 0 ((ofCircle ζ * M).evalDisc 0)
      = hypDist ((ofCircle ζ).evalDisc 0) ((ofCircle ζ).evalDisc (M.evalDisc 0)) := by
        rw [evalDisc_ofCircle_zero, evalDisc_mul]
    _ = hypDist 0 (M.evalDisc 0) := hypDist_evalDisc (ofCircle ζ) 0 (M.evalDisc 0)

/-- Right rotation invariance: `δ(M R_ζ) = δ(M)`. -/
theorem displacement_mul_ofCircle (M : DiskAut) (ζ : Circle) :
    (M * ofCircle ζ).displacement = M.displacement := by
  unfold displacement
  rw [evalDisc_mul, evalDisc_ofCircle_zero]

/-! ### Section 5.5 hyperbolic cosine identity and strict displacement increase -/

/-- `sinh (δ(M) / 2) = ‖M.shift‖ / √(1 - ‖M.shift‖²)`. -/
theorem sinh_half_displacement (M : DiskAut) :
    Real.sinh (M.displacement / 2) = ‖(M.shift : ℂ)‖ / Real.sqrt (1 - ‖(M.shift : ℂ)‖ ^ 2) := by
  set r : ℝ := ‖(M.shift : ℂ)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := M.shift.norm_lt_one
  have hpos1 : 0 < 1 + r := by linarith
  have hpos2 : 0 < 1 - r := by linarith
  have hsq_pos : 0 < 1 - r ^ 2 := by nlinarith
  rw [displacement_eq_log, Real.sinh_eq]
  have hexp_pos : Real.exp (Real.log ((1 + r) / (1 - r)) / 2) =
      Real.sqrt ((1 + r) / (1 - r)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hpos1 hpos2), div_eq_mul_inv, one_div]
  have hexp_neg : Real.exp (-(Real.log ((1 + r) / (1 - r)) / 2)) =
      Real.sqrt ((1 - r) / (1 + r)) := by
    rw [Real.exp_neg, hexp_pos, ← Real.sqrt_inv, inv_div]
  rw [hexp_pos, hexp_neg]
  have hprod : Real.sqrt (1 - r ^ 2) = Real.sqrt (1 + r) * Real.sqrt (1 - r) := by
    rw [← Real.sqrt_mul (le_of_lt hpos1)]
    congr 1; ring
  have hs1 : Real.sqrt (1 + r) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos1
  have hs2 : Real.sqrt (1 - r) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos2
  have h1 : Real.sqrt ((1 + r) / (1 - r)) = (1 + r) / Real.sqrt (1 - r ^ 2) := by
    rw [Real.sqrt_div (le_of_lt hpos1), hprod, div_eq_div_iff hs2 (mul_ne_zero hs1 hs2)]
    calc Real.sqrt (1 + r) * (Real.sqrt (1 + r) * Real.sqrt (1 - r))
        = (Real.sqrt (1 + r) * Real.sqrt (1 + r)) * Real.sqrt (1 - r) := by ring
      _ = (1 + r) * Real.sqrt (1 - r) := by rw [Real.mul_self_sqrt (le_of_lt hpos1)]
  have h2 : Real.sqrt ((1 - r) / (1 + r)) = (1 - r) / Real.sqrt (1 - r ^ 2) := by
    rw [Real.sqrt_div (le_of_lt hpos2), hprod, div_eq_div_iff hs1 (mul_ne_zero hs1 hs2)]
    calc Real.sqrt (1 - r) * (Real.sqrt (1 + r) * Real.sqrt (1 - r))
        = (Real.sqrt (1 - r) * Real.sqrt (1 - r)) * Real.sqrt (1 + r) := by ring
      _ = (1 - r) * Real.sqrt (1 + r) := by rw [Real.mul_self_sqrt (le_of_lt hpos2)]
  rw [h1, h2]
  ring

/-- `cosh (δ(M) / 2) = 1 / √(1 - ‖M.shift‖²)`. -/
theorem cosh_half_displacement (M : DiskAut) :
    Real.cosh (M.displacement / 2) = 1 / Real.sqrt (1 - ‖(M.shift : ℂ)‖ ^ 2) := by
  set r : ℝ := ‖(M.shift : ℂ)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := M.shift.norm_lt_one
  have hsq_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hc_pos : 0 < Real.cosh (M.displacement / 2) := Real.cosh_pos _
  have hrhs_pos : 0 < 1 / Real.sqrt (1 - r ^ 2) :=
    div_pos one_pos (Real.sqrt_pos.mpr hsq_pos)
  have hcsq : Real.cosh (M.displacement / 2) ^ 2 = (1 / Real.sqrt (1 - r ^ 2)) ^ 2 := by
    rw [Real.cosh_sq, sinh_half_displacement, div_pow, Real.sq_sqrt (le_of_lt hsq_pos),
      div_pow, Real.sq_sqrt (le_of_lt hsq_pos)]
    have hne : 1 - r ^ 2 ≠ 0 := ne_of_gt hsq_pos
    field_simp [hne]
    ring
  nlinarith

/-- `sinh (δ(M)) = 2 ‖M.shift‖ / (1 - ‖M.shift‖²)`. -/
theorem sinh_displacement (M : DiskAut) :
    Real.sinh M.displacement = 2 * ‖(M.shift : ℂ)‖ / (1 - ‖(M.shift : ℂ)‖ ^ 2) := by
  have h2 : M.displacement = 2 * (M.displacement / 2) := by ring
  rw [h2, Real.sinh_two_mul, sinh_half_displacement, cosh_half_displacement]
  set r : ℝ := ‖(M.shift : ℂ)‖
  have hsq_pos : 0 < 1 - r ^ 2 := by nlinarith [M.shift.norm_lt_one, norm_nonneg (M.shift : ℂ)]
  calc 2 * (r / Real.sqrt (1 - r ^ 2)) * (1 / Real.sqrt (1 - r ^ 2))
      = 2 * r / (Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) := by ring
    _ = 2 * r / (1 - r ^ 2) := by rw [Real.mul_self_sqrt (le_of_lt hsq_pos)]

/-- `‖1 - exp(θ i)‖ = 2 |sin (θ / 2)|`. -/
lemma norm_one_sub_exp_mul_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (θ * I)‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖(1 : ℂ) - Complex.exp (θ * I)‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      linarith
    have hsc2 := Real.sin_sq_add_cos_sq θ
    rw [mul_pow, sq_abs]
    nlinarith [hcos, hsc2]
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (θ * I)), abs_nonneg (Real.sin (θ / 2))]

/-- Section 5.5 hyperbolic cosine rule for `D = L * ofCircle (Circle.exp θ) * L⁻¹`:
`sinh (δ(D) / 2) = sinh (δ(L)) * |sin (θ / 2)|`. -/
theorem sinh_half_displacement_conj_rot (L : DiskAut) (θ : ℝ) :
    Real.sinh ((L * ofCircle (Circle.exp θ) * L⁻¹).displacement / 2) =
      Real.sinh L.displacement * |Real.sin (θ / 2)| := by
  set D := L * ofCircle (Circle.exp θ) * L⁻¹
  set lam : ℂ := Complex.exp (θ * I)
  set a : ℂ := (L.shift : ℂ)
  set r : ℝ := ‖a‖
  have hr0 : 0 ≤ r := norm_nonneg a
  have hr1 : r < 1 := L.shift.norm_lt_one
  have hsq_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hL_inv_0 : (L⁻¹.evalDisc 0 : ℂ) = -a := by
    change L⁻¹.evalC 0 = -a
    change (L.inv.rot : ℂ) * (0 + (L.inv.shift : ℂ)) / (1 + conj (L.inv.shift : ℂ) * 0) = -a
    simp only [inv, zero_add, mul_zero, add_zero, div_one, Circle.coe_inv,
      Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_circle_smul]
    have hne : (L.rot : ℂ) ≠ 0 := Circle.coe_ne_zero L.rot
    calc (L.rot : ℂ)⁻¹ * -((L.rot : ℂ) * a)
        = -((L.rot : ℂ)⁻¹ * (L.rot : ℂ)) * a := by ring
      _ = -1 * a := by rw [inv_mul_cancel₀ hne]
      _ = -a := by ring
  have hD0 : (D.evalDisc 0 : ℂ) =
      (L.rot : ℂ) * (a * (1 - lam) / (1 - lam * (r ^ 2 : ℝ))) := by
    have h1 : D.evalDisc 0 = L.evalDisc ((ofCircle (Circle.exp θ)).evalDisc (L⁻¹.evalDisc 0)) := by
      rw [evalDisc_mul, evalDisc_mul]
    rw [h1, coe_evalDisc, coe_evalDisc, evalC_ofCircle, hL_inv_0]
    have hexp : (Circle.exp θ : ℂ) = lam := by simp [lam, Circle.coe_exp]
    rw [hexp]
    unfold evalC
    have ha_conj : conj a * a = (r ^ 2 : ℝ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [mul_div_assoc]
    congr 1
    have hnum : lam * -a + a = a * (1 - lam) := by ring
    have hden : (1 : ℂ) + conj a * (lam * -a) = 1 - lam * (r ^ 2 : ℝ) := by
      calc (1 : ℂ) + conj a * (lam * -a)
          = 1 - lam * (conj a * a) := by ring
        _ = 1 - lam * (r ^ 2 : ℝ) := by rw [ha_conj]
    rw [hnum, hden]
  have hDshift_norm : ‖(D.shift : ℂ)‖ = ‖a * (1 - lam) / (1 - lam * (r ^ 2 : ℝ))‖ := by
    have h1 : ‖(D.evalDisc 0 : ℂ)‖ = ‖(D.shift : ℂ)‖ := by
      simp [evalC_zero, Circle.norm_coe]
    rw [← h1, hD0, norm_mul, Circle.norm_coe, one_mul]
  have hlam_norm : ‖lam‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hden_ne : (1 : ℂ) - lam * (r ^ 2 : ℝ) ≠ 0 := by
    intro hc
    have h1 : lam * (r ^ 2 : ℝ) = 1 := by linear_combination -hc
    have hn := congrArg norm h1
    rw [norm_mul, hlam_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r),
      norm_one] at hn
    nlinarith
  have hmiracle :
      ‖(1 : ℂ) - lam * (r ^ 2 : ℝ)‖ ^ 2 - ‖a * (1 - lam)‖ ^ 2 = (1 - r ^ 2) ^ 2 := by
    rw [norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have hlam_sq : lam.re ^ 2 + lam.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq lam
      rw [hlam_norm, Complex.normSq_apply] at this
      nlinarith
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hlam_sq]
  have h1sub : 1 - ‖(D.shift : ℂ)‖ ^ 2 =
      ((1 - r ^ 2) / ‖(1 : ℂ) - lam * (r ^ 2 : ℝ)‖) ^ 2 := by
    rw [hDshift_norm, norm_div, div_pow, div_pow]
    have hdne : ‖(1 : ℂ) - lam * (r ^ 2 : ℝ)‖ ^ 2 ≠ 0 :=
      ne_of_gt (pow_pos (norm_pos_iff.mpr hden_ne) 2)
    rw [one_sub_div hdne, hmiracle]
  rw [sinh_half_displacement D, h1sub,
    Real.sqrt_sq (div_nonneg (le_of_lt hsq_pos) (norm_nonneg _)),
    hDshift_norm, norm_div, div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hden_ne),
    norm_mul, norm_one_sub_exp_mul_I, sinh_displacement L]
  ring

private lemma real_sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma real_one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq_nonneg (Real.exp x - 1)]

private lemma real_sinh_strictMono : StrictMono Real.sinh := by
  intro x y hxy
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have h2 : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Section 5.5 ratio bound: when `L.IsConnector` and `|sin (θ / 2)| ≥ √3 / 2`,
`sinh (δ(D) / 2) / sinh (δ(L) / 2) ≥ √3 * cosh (δ(L) / 2) > 1`. -/
theorem sinh_half_displacement_conj_rot_ratio (L : DiskAut) (hL : L.IsConnector) (θ : ℝ)
    (hθ : Real.sqrt 3 / 2 ≤ |Real.sin (θ / 2)|) :
    Real.sqrt 3 * Real.cosh (L.displacement / 2) ≤
      Real.sinh ((L * ofCircle (Circle.exp θ) * L⁻¹).displacement / 2) /
        Real.sinh (L.displacement / 2) ∧
    1 < Real.sqrt 3 * Real.cosh (L.displacement / 2) := by
  have hLpos : 0 < L.displacement := (displacement_pos_iff_isConnector L).mpr hL
  have hsinh_pos : 0 < Real.sinh (L.displacement / 2) := real_sinh_pos_of_pos (by linarith)
  have hcosh_ge : 1 ≤ Real.cosh (L.displacement / 2) := real_one_le_cosh _
  have h2 : L.displacement = 2 * (L.displacement / 2) := by ring
  have hrat : Real.sinh ((L * ofCircle (Circle.exp θ) * L⁻¹).displacement / 2) /
      Real.sinh (L.displacement / 2) =
      2 * Real.cosh (L.displacement / 2) * |Real.sin (θ / 2)| := by
    rw [sinh_half_displacement_conj_rot, h2, Real.sinh_two_mul]
    have hne : Real.sinh (L.displacement / 2) ≠ 0 := ne_of_gt hsinh_pos
    field_simp [hne]
  constructor
  · rw [hrat]
    have hcosh_nn : 0 ≤ Real.cosh (L.displacement / 2) := by linarith
    nlinarith
  · have hsqrt3 : 1 < Real.sqrt 3 := by
      have : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    nlinarith

/-- Strict displacement increase `δ(L⁻¹) < δ(L R_λ L⁻¹)` for Section 5.5 termination. -/
theorem displacement_conj_rot_gt (L : DiskAut) (hL : L.IsConnector) (θ : ℝ)
    (hθ : Real.sqrt 3 / 2 ≤ |Real.sin (θ / 2)|) :
    L⁻¹.displacement < (L * ofCircle (Circle.exp θ) * L⁻¹).displacement := by
  rw [displacement_inv]
  have hLpos : 0 < L.displacement := (displacement_pos_iff_isConnector L).mpr hL
  have hsinh_pos : 0 < Real.sinh (L.displacement / 2) := real_sinh_pos_of_pos (by linarith)
  have ⟨h1, h2⟩ := sinh_half_displacement_conj_rot_ratio L hL θ hθ
  have hlt_sinh : Real.sinh (L.displacement / 2) <
      Real.sinh ((L * ofCircle (Circle.exp θ) * L⁻¹).displacement / 2) := by
    have hgt1 : 1 < Real.sinh ((L * ofCircle (Circle.exp θ) * L⁻¹).displacement / 2) /
        Real.sinh (L.displacement / 2) := lt_of_lt_of_le h2 h1
    have := (lt_div_iff₀ hsinh_pos).mp hgt1
    linarith
  have hlt_half : L.displacement / 2 < (L * ofCircle (Circle.exp θ) * L⁻¹).displacement / 2 :=
    real_sinh_strictMono.lt_iff_lt.mp hlt_sinh
  linarith

/-- Prime-order root-of-unity half-angle bound (Lemma 4.1):
for any prime `p` and `ζ ∈ Circle` with `ζ ^ p = 1` and `ζ ≠ 1`, there exist `k`
(`1 ≤ k < p`) and `θ : ℝ` such that `ζ ^ k = Circle.exp θ` and `|sin (θ / 2)| ≥ √3 / 2`. -/
theorem exists_pow_sin_half_ge_sqrt3_div_2 {p : ℕ} (hp : Nat.Prime p) {ζ : Circle}
    (hpow : ζ ^ p = 1) (hne : ζ ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p ∧
      ∃ θ : ℝ, ζ ^ k = Circle.exp θ ∧ Real.sqrt 3 / 2 ≤ |Real.sin (θ / 2)| := by
  have hζC : (ζ : ℂ) ^ p = 1 := by
    rw [← Circle.coe_pow, hpow, Circle.coe_one]
  have harg : (ζ : ℂ) = Complex.exp ((Complex.arg (ζ : ℂ) : ℂ) * I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hexp_p : Complex.exp (((p : ℝ) * Complex.arg (ζ : ℂ) : ℝ) * I) = 1 := by
    calc Complex.exp (((p : ℝ) * Complex.arg (ζ : ℂ) : ℝ) * I)
        = Complex.exp ((p : ℕ) * ((Complex.arg (ζ : ℂ) : ℂ) * I)) := by push_cast; ring_nf
      _ = (Complex.exp ((Complex.arg (ζ : ℂ) : ℂ) * I)) ^ p := Complex.exp_nat_mul _ p
      _ = (ζ : ℂ) ^ p := by rw [← harg]
      _ = 1 := hζC
  rw [Complex.exp_eq_one_iff] at hexp_p
  rcases hexp_p with ⟨n, hn⟩
  have hnR : (p : ℝ) * Complex.arg (ζ : ℂ) = n * (2 * Real.pi) := by
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    have hmul : (((p : ℝ) * Complex.arg (ζ : ℂ) : ℝ) : ℂ) * I =
        ((n * (2 * Real.pi) : ℝ) : ℂ) * I := by
      simpa [mul_assoc] using hn
    exact Complex.ofReal_injective (mul_right_cancel₀ hI hmul)
  have hndiv : ¬ ((p : ℤ) ∣ n) := by
    rintro ⟨q, rfl⟩
    apply hne
    apply Circle.coe_injective
    rw [harg, Circle.coe_one]
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have harg_eq : Complex.arg (ζ : ℂ) = q * (2 * Real.pi) := by
      apply mul_left_cancel₀ hpR
      push_cast at hnR
      linarith
    rw [harg_eq, Complex.exp_eq_one_iff]
    exact ⟨q, by push_cast; ring⟩
  let r : ℕ := p / 2
  have hp2 : 2 ≤ p := hp.two_le
  have hr1 : 1 ≤ r := Nat.div_pos hp2 (by norm_num)
  have hrlt : r < p := Nat.div_lt_self (by omega) (by norm_num)
  have hcop : IsCoprime n (p : ℤ) := by
    have hgcd : Int.gcd n p = 1 := by
      have hd : Int.gcd n p ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n (p : ℤ))
      rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
      · exact h1
      · exfalso
        apply hndiv
        rw [← hp']
        exact Int.gcd_dvd_left n p
    exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rcases hcop with ⟨u, v, huv⟩
  let kZ : ℤ := (r * u) % (p : ℤ)
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by omega
  have hkZ_nn : 0 ≤ kZ := Int.emod_nonneg _ (ne_of_gt hpZ_pos)
  have hkZ_lt : kZ < (p : ℤ) := Int.emod_lt_of_pos _ hpZ_pos
  let k : ℕ := kZ.toNat
  have hk_cast : (k : ℤ) = kZ := Int.toNat_of_nonneg hkZ_nn
  have hk_lt : k < p := by omega
  have hcong : (p : ℤ) ∣ (n * (k : ℤ) - (r : ℤ)) := by
    have hmod : (p : ℤ) ∣ ((r : ℤ) * u - kZ) := by
      have := Int.emod_add_mul_ediv ((r : ℤ) * u) (p : ℤ)
      refine ⟨(r : ℤ) * u / (p : ℤ), ?_⟩
      dsimp only [kZ]
      linarith
    rcases hmod with ⟨t, ht⟩
    refine ⟨-(r : ℤ) * v - n * t, ?_⟩
    rw [hk_cast]
    linear_combination (r : ℤ) * huv - n * ht
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    rw [hkeq, Nat.cast_zero, mul_zero, zero_sub, dvd_neg] at hcong
    have hle : (p : ℤ) ≤ (r : ℤ) := Int.le_of_dvd (by omega) hcong
    omega
  rcases hcong with ⟨m, hm⟩
  let θ : ℝ := 2 * Real.pi * (r : ℝ) / (p : ℝ)
  refine ⟨k, hk_pos, hk_lt, θ, ?_, ?_⟩
  · apply Circle.coe_injective
    rw [Circle.coe_pow, Circle.coe_exp, harg, ← Complex.exp_nat_mul]
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdiff : (k : ℂ) * ((Complex.arg (ζ : ℂ) : ℂ) * I) - (θ : ℂ) * I =
        (m : ℂ) * (2 * Real.pi * I) := by
      have hR : (k : ℝ) * Complex.arg (ζ : ℂ) - θ = (m : ℝ) * (2 * Real.pi) := by
        have h1 : (p : ℝ) * ((k : ℝ) * Complex.arg (ζ : ℂ) - θ) =
            (p : ℝ) * ((m : ℝ) * (2 * Real.pi)) := by
          have hmR : (n : ℝ) * (k : ℝ) - (r : ℝ) = (p : ℝ) * (m : ℝ) := by
            exact_mod_cast hm
          dsimp only [θ]
          field_simp [hpR]
          calc (p : ℝ) * (k : ℝ) * Complex.arg (ζ : ℂ) - 2 * Real.pi * (r : ℝ)
              = (k : ℝ) * ((p : ℝ) * Complex.arg (ζ : ℂ)) - 2 * Real.pi * (r : ℝ) := by ring
            _ = (k : ℝ) * ((n : ℝ) * (2 * Real.pi)) - 2 * Real.pi * (r : ℝ) := by rw [hnR]
            _ = ((n : ℝ) * (k : ℝ) - (r : ℝ)) * (2 * Real.pi) := by ring
            _ = (p : ℝ) * (m : ℝ) * (2 * Real.pi) := by rw [hmR]
            _ = (p : ℝ) * 2 * Real.pi * (m : ℝ) := by ring
        exact mul_left_cancel₀ hpR h1
      calc (k : ℂ) * ((Complex.arg (ζ : ℂ) : ℂ) * I) - (θ : ℂ) * I
          = (((k : ℝ) * Complex.arg (ζ : ℂ) - θ : ℝ) : ℂ) * I := by push_cast; ring
        _ = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by rw [hR]
        _ = (m : ℂ) * (2 * Real.pi * I) := by push_cast; ring
    have hsum : (k : ℂ) * ((Complex.arg (ζ : ℂ) : ℂ) * I) =
        (θ : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) := by linear_combination hdiff
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hθhalf : θ / 2 = Real.pi * (r : ℝ) / (p : ℝ) := by dsimp [θ]; ring
    rw [hθhalf]
    have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hlow : Real.pi / 3 ≤ Real.pi * (r : ℝ) / (p : ℝ) := by
      have h3r : p ≤ 3 * r := by dsimp [r]; omega
      have h3rR : (p : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast h3r
      rw [div_le_div_iff₀ (by norm_num) hpR_pos]
      nlinarith [Real.pi_pos]
    have hhigh : Real.pi * (r : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
      have h2r : 2 * r ≤ p := Nat.mul_div_le p 2
      have h2rR : 2 * (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2r
      rw [div_le_div_iff₀ hpR_pos (by norm_num)]
      nlinarith [Real.pi_pos]
    have hsin_ge : Real.sin (Real.pi / 3) ≤ Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhigh hlow
    rw [Real.sin_pi_div_three] at hsin_ge
    exact le_trans hsin_ge (le_abs_self _)

/-! ### Antipodal midpoint obstruction (Corollary 3.4) -/

/-- For any connector `J` and any `b, c ∈ 𝔻`, the image `{J(b), J(-b)}`
cannot equal an antipodal pair `{c, -c}`. -/
theorem connector_image_antipodal_ne (J : DiskAut) (hJ : J.IsConnector) (b c : Complex.UnitDisc) :
    ({J.evalDisc b, J.evalDisc (-b)} : Set Complex.UnitDisc) ≠ {c, -c} := by
  intro heq
  have hsum0 : (J.evalDisc b : ℂ) + (J.evalDisc (-b) : ℂ) = 0 := by
    have hb1 : J.evalDisc b ∈ ({c, -c} : Set Complex.UnitDisc) := heq ▸ Set.mem_insert _ _
    have hb2 : J.evalDisc (-b) ∈ ({c, -c} : Set Complex.UnitDisc) :=
      heq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
    · have hbb : b = -b := evalDisc_injective J (h1.trans h2.symm)
      have hb0 : (b : ℂ) = 0 := by
        have := congrArg Complex.UnitDisc.coe hbb
        rw [Complex.UnitDisc.coe_neg] at this
        linear_combination (1 / 2 : ℂ) * this
      have hc0 : (c : ℂ) = 0 := by
        have hcmem : -c ∈ ({J.evalDisc b, J.evalDisc (-b)} : Set Complex.UnitDisc) :=
          heq.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
        rcases hcmem with hmc | hmc
        · have := congrArg Complex.UnitDisc.coe (hmc.trans h1)
          rw [Complex.UnitDisc.coe_neg] at this
          linear_combination -(1 / 2 : ℂ) * this
        · have := congrArg Complex.UnitDisc.coe (hmc.trans h2)
          rw [Complex.UnitDisc.coe_neg] at this
          linear_combination -(1 / 2 : ℂ) * this
      exfalso
      apply hJ
      have hb0' : b = 0 := Complex.UnitDisc.coe_injective hb0
      change (J.evalDisc 0 : ℂ) = 0
      rw [← hb0', h1]
      exact hc0
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp
    · have hbb : b = -b := evalDisc_injective J (h1.trans h2.symm)
      have hb0 : (b : ℂ) = 0 := by
        have := congrArg Complex.UnitDisc.coe hbb
        rw [Complex.UnitDisc.coe_neg] at this
        linear_combination (1 / 2 : ℂ) * this
      have hc0 : (c : ℂ) = 0 := by
        have hcmem : c ∈ ({J.evalDisc b, J.evalDisc (-b)} : Set Complex.UnitDisc) :=
          heq.symm ▸ Set.mem_insert _ _
        rcases hcmem with hmc | hmc
        · have := congrArg Complex.UnitDisc.coe (hmc.trans h1)
          rw [Complex.UnitDisc.coe_neg] at this
          linear_combination (1 / 2 : ℂ) * this
        · have := congrArg Complex.UnitDisc.coe (hmc.trans h2)
          rw [Complex.UnitDisc.coe_neg] at this
          linear_combination (1 / 2 : ℂ) * this
      exfalso
      apply hJ
      have hb0' : b = 0 := Complex.UnitDisc.coe_injective hb0
      change (J.evalDisc 0 : ℂ) = 0
      rw [← hb0', h1]
      simp [hc0]
  simp only [coe_evalDisc, evalC, Complex.UnitDisc.coe_neg] at hsum0
  set a : ℂ := (J.shift : ℂ)
  have hd1 : (1 : ℂ) + conj a * (b : ℂ) ≠ 0 :=
    denom_ne_zero_of_norm_le_one J.shift (le_of_lt b.norm_lt_one)
  have hd2 : (1 : ℂ) + conj a * -(b : ℂ) ≠ 0 :=
    denom_ne_zero_of_norm_le_one J.shift (le_of_lt (-b).norm_lt_one)
  have hsum_eq :
      (J.rot : ℂ) * ((b : ℂ) + a) / (1 + conj a * (b : ℂ)) +
      (J.rot : ℂ) * (-(b : ℂ) + a) / (1 + conj a * -(b : ℂ)) =
      (J.rot : ℂ) * (2 * (a - conj a * (b : ℂ) ^ 2)) /
        ((1 + conj a * (b : ℂ)) * (1 + conj a * -(b : ℂ))) := by
    rw [div_add_div _ _ hd1 hd2]
    congr 1; ring
  rw [hsum_eq, div_eq_zero_iff] at hsum0
  rcases hsum0 with hnum | hden
  · have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hdiff0 : a - conj a * (b : ℂ) ^ 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left (Circle.coe_ne_zero J.rot))).resolve_left h2
    have heq_a : a = conj a * (b : ℂ) ^ 2 := sub_eq_zero.mp hdiff0
    have hnorm := congrArg norm heq_a
    rw [norm_mul, Complex.norm_conj, norm_pow] at hnorm
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (by
      intro ha0
      exact (isConnector_iff_shift_ne_zero J).mp hJ (Complex.UnitDisc.coe_injective ha0))
    have hb_lt : ‖(b : ℂ)‖ ^ 2 < 1 := by
      nlinarith [b.norm_lt_one, norm_nonneg (b : ℂ)]
    nlinarith
  · exact mul_ne_zero hd1 hd2 hden

/-- Hyperbolic midpoint predicate on `𝔻`. -/
def IsHypMidpoint (m x y : Complex.UnitDisc) : Prop :=
  hypDist m x = hypDist m y ∧ hypDist m x + hypDist m y = hypDist x y

theorem isHypMidpoint_evalDisc (M : DiskAut) {m x y : Complex.UnitDisc} :
    IsHypMidpoint (M.evalDisc m) (M.evalDisc x) (M.evalDisc y) ↔ IsHypMidpoint m x y := by
  simp only [IsHypMidpoint, hypDist_evalDisc]

theorem isHypMidpoint_zero_antipodal (b : Complex.UnitDisc) : IsHypMidpoint 0 b (-b) := by
  unfold IsHypMidpoint
  have h1 : hypDist 0 b = Real.log ((1 + ‖(b : ℂ)‖) / (1 - ‖(b : ℂ)‖)) := by
    simp [hypDist_eq_log]
  have h2 : hypDist 0 (-b) = Real.log ((1 + ‖(b : ℂ)‖) / (1 - ‖(b : ℂ)‖)) := by
    simp [hypDist_eq_log]
  have h3 : hypDist b (-b) = 2 * Real.log ((1 + ‖(b : ℂ)‖) / (1 - ‖(b : ℂ)‖)) := by
    rw [hypDist_eq_log]
    have hmd : ‖mobiusDiff b (-b)‖ = 2 * ‖(b : ℂ)‖ / (1 + ‖(b : ℂ)‖ ^ 2) := by
      unfold mobiusDiff
      simp only [Complex.UnitDisc.coe_neg]
      have hnum : (b : ℂ) - -(b : ℂ) = 2 * (b : ℂ) := by ring
      have hden : (1 : ℂ) - conj (-(b : ℂ)) * (b : ℂ) =
          ((1 + ‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_neg, neg_mul, sub_neg_eq_add, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [hnum, hden, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hmd]
    set r : ℝ := ‖(b : ℂ)‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr1 : r < 1 := b.norm_lt_one
    have hrat : (1 + 2 * r / (1 + r ^ 2)) / (1 - 2 * r / (1 + r ^ 2)) =
        ((1 + r) / (1 - r)) ^ 2 := by
      have h1r2 : 1 + r ^ 2 ≠ 0 := by positivity
      have hnum : 1 + 2 * r / (1 + r ^ 2) = (1 + r) ^ 2 / (1 + r ^ 2) := by
        rw [one_add_div h1r2]; congr 1; ring
      have hden : 1 - 2 * r / (1 + r ^ 2) = (1 - r) ^ 2 / (1 + r ^ 2) := by
        rw [one_sub_div h1r2]; congr 1; ring
      rw [hnum, hden, div_div_div_cancel_right₀ h1r2, div_pow]
    rw [hrat, Real.log_pow]
    ring
  exact ⟨h1.trans h2.symm, by linarith⟩

/-! ### Finite subgroups of `DiskAut` have a common fixed point (Section 5.2, `k = 0`) -/

/-- Embed `𝔻` into the upper sheet of the hyperboloid `t² - x² - y² = 1` in `ℝ³`. -/
private def toHyp (z : Complex.UnitDisc) : ℝ × ℝ × ℝ :=
  ((1 + ‖(z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2),
   2 * (z : ℂ).re / (1 - ‖(z : ℂ)‖ ^ 2),
   2 * (z : ℂ).im / (1 - ‖(z : ℂ)‖ ^ 2))

/-- Minkowski bilinear form `B(u, v) = u₀ v₀ - u₁ v₁ - u₂ v₂`. -/
private def minkB (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 - u.2.1 * v.2.1 - u.2.2 * v.2.2

private lemma minkB_toHyp (z w : Complex.UnitDisc) :
    minkB (toHyp z) (toHyp w) =
      (1 + ‖mobiusDiff z w‖ ^ 2) / (1 - ‖mobiusDiff z w‖ ^ 2) := by
  unfold minkB toHyp mobiusDiff
  dsimp only
  have hdz : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [z.norm_lt_one, norm_nonneg (z : ℂ)]
  have hdw : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [w.norm_lt_one, norm_nonneg (w : ℂ)]
  have hden : (1 : ℂ) - conj (w : ℂ) * (z : ℂ) ≠ 0 := one_sub_conj_mul_ne_zero z w
  have hden_pos : 0 < Complex.normSq (1 - conj (w : ℂ) * (z : ℂ)) :=
    Complex.normSq_pos.mpr hden
  have hdiff : Complex.normSq (1 - conj (w : ℂ) * (z : ℂ)) -
        Complex.normSq ((z : ℂ) - (w : ℂ)) =
      (1 - Complex.normSq (z : ℂ)) * (1 - Complex.normSq (w : ℂ)) := by
    have h := normSq_denom_sub_num (-(w : ℂ)) (z : ℂ)
    simp only [map_neg, neg_mul, Complex.normSq_neg] at h
    have h1 : (1 : ℂ) + -(conj (w : ℂ) * (z : ℂ)) = 1 - conj (w : ℂ) * (z : ℂ) := by ring
    have h2 : (z : ℂ) + -(w : ℂ) = (z : ℂ) - (w : ℂ) := by ring
    rw [h1, h2] at h
    linarith
  have hsum : Complex.normSq (1 - conj (w : ℂ) * (z : ℂ)) +
        Complex.normSq ((z : ℂ) - (w : ℂ)) =
      (1 + Complex.normSq (z : ℂ)) * (1 + Complex.normSq (w : ℂ)) -
        4 * ((z : ℂ).re * (w : ℂ).re + (z : ℂ).im * (w : ℂ).im) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hdz' : 1 - ‖(z : ℂ)‖ ^ 2 ≠ 0 := ne_of_gt hdz
  have hdw' : 1 - ‖(w : ℂ)‖ ^ 2 ≠ 0 := ne_of_gt hdw
  have hden' : Complex.normSq (1 - conj (w : ℂ) * (z : ℂ)) ≠ 0 := ne_of_gt hden_pos
  have hrhs : (1 + ‖((z : ℂ) - (w : ℂ)) / (1 - conj (w : ℂ) * (z : ℂ))‖ ^ 2) /
      (1 - ‖((z : ℂ) - (w : ℂ)) / (1 - conj (w : ℂ) * (z : ℂ))‖ ^ 2) =
      (Complex.normSq (1 - conj (w : ℂ) * (z : ℂ)) + Complex.normSq ((z : ℂ) - (w : ℂ))) /
      (Complex.normSq (1 - conj (w : ℂ) * (z : ℂ)) - Complex.normSq ((z : ℂ) - (w : ℂ))) := by
    rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      one_add_div hden', one_sub_div hden', div_div_div_cancel_right₀ hden']
  rw [hrhs, hsum, hdiff, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  field_simp [hdz', hdw']
  ring

private lemma minkB_toHyp_ge_one (z w : Complex.UnitDisc) :
    1 ≤ minkB (toHyp z) (toHyp w) := by
  rw [minkB_toHyp]
  have hlt := norm_mobiusDiff_lt_one z w
  have hnn := norm_nonneg (mobiusDiff z w)
  have hden : 0 < 1 - ‖mobiusDiff z w‖ ^ 2 := by nlinarith
  rw [le_div_iff₀ hden]
  nlinarith

private lemma minkB_toHyp_eq_one_iff (z w : Complex.UnitDisc) :
    minkB (toHyp z) (toHyp w) = 1 ↔ z = w := by
  rw [minkB_toHyp]
  have hlt := norm_mobiusDiff_lt_one z w
  have hnn := norm_nonneg (mobiusDiff z w)
  have hden : 0 < 1 - ‖mobiusDiff z w‖ ^ 2 := by nlinarith
  rw [div_eq_one_iff_eq (ne_of_gt hden)]
  constructor
  · intro h
    have h0 : ‖mobiusDiff z w‖ = 0 := by nlinarith
    exact (mobiusDiff_eq_zero_iff z w).mp (norm_eq_zero.mp h0)
  · rintro rfl
    simp

private lemma minkB_toHyp_evalDisc (M : DiskAut) (z w : Complex.UnitDisc) :
    minkB (toHyp (M.evalDisc z)) (toHyp (M.evalDisc w)) = minkB (toHyp z) (toHyp w) := by
  rw [minkB_toHyp, minkB_toHyp, norm_mobiusDiff_evalDisc]

private lemma toHyp_fst_ge_one (z : Complex.UnitDisc) : 1 ≤ (toHyp z).1 := by
  unfold toHyp
  have hdz : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [z.norm_lt_one, norm_nonneg (z : ℂ)]
  rw [le_div_iff₀ hdz]
  nlinarith [norm_nonneg (z : ℂ)]

/-- Every finite subgroup of `DiskAut` fixes a point in the open unit disk `𝔻`. -/
theorem finite_subgroup_exists_fixed_point (H : Subgroup DiskAut) [Finite H] :
    ∃ p : Complex.UnitDisc, ∀ M ∈ H, M.evalDisc p = p := by
  let _ : Fintype H := Fintype.ofFinite H
  let S : Finset H := Finset.univ
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_univ 1⟩
  let v0 : ℝ := ∑ h ∈ S, (toHyp ((h : DiskAut).evalDisc 0)).1
  let v1 : ℝ := ∑ h ∈ S, (toHyp ((h : DiskAut).evalDisc 0)).2.1
  let v2 : ℝ := ∑ h ∈ S, (toHyp ((h : DiskAut).evalDisc 0)).2.2
  let v : ℝ × ℝ × ℝ := (v0, v1, v2)
  have hmink_sum : ∀ z : Complex.UnitDisc,
      minkB (toHyp z) v = ∑ h ∈ S, minkB (toHyp z) (toHyp ((h : DiskAut).evalDisc 0)) := by
    intro z
    simp only [minkB, v, v0, v1, v2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hvv : minkB v v =
      ∑ h ∈ S, ∑ k ∈ S, minkB (toHyp ((h : DiskAut).evalDisc 0)) (toHyp ((k : DiskAut).evalDisc 0)) := by
    calc minkB v v
        = (∑ h ∈ S, (toHyp ((h : DiskAut).evalDisc 0)).1) * v0 -
          (∑ h ∈ S, (toHyp ((h : DiskAut).evalDisc 0)).2.1) * v1 -
          (∑ h ∈ S, (toHyp ((h : DiskAut).evalDisc 0)).2.2) * v2 := rfl
      _ = ∑ h ∈ S, minkB (toHyp ((h : DiskAut).evalDisc 0)) v := by
          simp only [minkB, v, Finset.sum_mul, ← Finset.sum_sub_distrib]
      _ = ∑ h ∈ S, ∑ k ∈ S, minkB (toHyp ((h : DiskAut).evalDisc 0))
            (toHyp ((k : DiskAut).evalDisc 0)) := by
          congr 1; ext h; exact hmink_sum ((h : DiskAut).evalDisc 0)
  have hvv_pos : 0 < minkB v v := by
    rw [hvv]
    have hge : (S.card : ℝ) * (S.card : ℝ) ≤
        ∑ h ∈ S, ∑ k ∈ S, minkB (toHyp ((h : DiskAut).evalDisc 0))
          (toHyp ((k : DiskAut).evalDisc 0)) := by
      calc (S.card : ℝ) * (S.card : ℝ)
          = ∑ _h ∈ S, ∑ _k ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ h ∈ S, ∑ k ∈ S, minkB (toHyp ((h : DiskAut).evalDisc 0))
              (toHyp ((k : DiskAut).evalDisc 0)) := by
            apply Finset.sum_le_sum
            intro h _
            apply Finset.sum_le_sum
            intro k _
            exact minkB_toHyp_ge_one _ _
    have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    nlinarith
  have hv0_pos : 0 < v0 := by
    have hge : (S.card : ℝ) ≤ v0 := by
      calc (S.card : ℝ) = ∑ _h ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ h ∈ S, (toHyp ((h : DiskAut).evalDisc 0)).1 :=
            Finset.sum_le_sum (fun h _ => toHyp_fst_ge_one _)
    have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    linarith
  set N : ℝ := Real.sqrt (minkB v v)
  have hN_pos : 0 < N := Real.sqrt_pos.mpr hvv_pos
  have hN_sq : N ^ 2 = minkB v v := Real.sq_sqrt (le_of_lt hvv_pos)
  let u0 : ℝ := v0 / N
  let u1 : ℝ := v1 / N
  let u2 : ℝ := v2 / N
  let u : ℝ × ℝ × ℝ := (u0, u1, u2)
  have hu_mink : u0 ^ 2 - u1 ^ 2 - u2 ^ 2 = 1 := by
    dsimp only [u0, u1, u2]
    have hnum : v0 ^ 2 - v1 ^ 2 - v2 ^ 2 = N ^ 2 := by
      rw [hN_sq]; unfold minkB; dsimp [v]; ring
    field_simp [ne_of_gt hN_pos]
    linarith
  have hu0_pos : 0 < u0 := div_pos hv0_pos hN_pos
  have hu0_ge1 : 1 ≤ u0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
  let pC : ℂ := ⟨u1 / (u0 + 1), u2 / (u0 + 1)⟩
  have hp_norm_sq : ‖pC‖ ^ 2 = (u0 - 1) / (u0 + 1) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp only [pC]
    have h1 : u1 ^ 2 + u2 ^ 2 = u0 ^ 2 - 1 := by linarith
    have hpos : u0 + 1 ≠ 0 := by linarith
    field_simp [hpos]
    nlinarith [h1]
  have hp_lt : ‖pC‖ < 1 := by
    have hlt1 : ‖pC‖ ^ 2 < 1 := by
      rw [hp_norm_sq, div_lt_one (by linarith)]
      linarith
    nlinarith [norm_nonneg pC]
  let p : Complex.UnitDisc := Complex.UnitDisc.mk pC hp_lt
  have htoHyp_p : toHyp p = u := by
    unfold toHyp
    have hp1 : 1 - ‖(p : ℂ)‖ ^ 2 = 2 / (u0 + 1) := by
      change 1 - ‖pC‖ ^ 2 = _
      rw [hp_norm_sq]
      have hpos : u0 + 1 ≠ 0 := by linarith
      field_simp [hpos]; ring
    have hp2 : 1 + ‖(p : ℂ)‖ ^ 2 = 2 * u0 / (u0 + 1) := by
      change 1 + ‖pC‖ ^ 2 = _
      rw [hp_norm_sq]
      have hpos : u0 + 1 ≠ 0 := by linarith
      field_simp [hpos]; ring
    have hpos : u0 + 1 ≠ 0 := by linarith
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only [u]; rw [hp2, hp1]; field_simp [hpos]
    · dsimp only [u]; rw [hp1]; change 2 * (u1 / (u0 + 1)) / (2 / (u0 + 1)) = u1
      field_simp [hpos]
    · dsimp only [u]; rw [hp1]; change 2 * (u2 / (u0 + 1)) / (2 / (u0 + 1)) = u2
      field_simp [hpos]
  refine ⟨p, fun M hM => ?_⟩
  have hmink_u : ∀ z : Complex.UnitDisc, minkB (toHyp z) u = minkB (toHyp z) v / N := by
    intro z
    simp only [minkB, u, u0, u1, u2, v]
    ring
  have hinv_sum :
      ∑ h ∈ S, minkB (toHyp (M.evalDisc p)) (toHyp ((h : DiskAut).evalDisc 0)) =
      ∑ h ∈ S, minkB (toHyp p) (toHyp ((h : DiskAut).evalDisc 0)) := by
    let g : H := ⟨M, hM⟩
    calc ∑ h ∈ S, minkB (toHyp (M.evalDisc p)) (toHyp ((h : DiskAut).evalDisc 0))
        = ∑ h ∈ S, minkB (toHyp p) (toHyp ((M⁻¹ * (h : DiskAut)).evalDisc 0)) := by
          congr 1; ext h
          calc minkB (toHyp (M.evalDisc p)) (toHyp ((h : DiskAut).evalDisc 0))
              = minkB (toHyp (M⁻¹.evalDisc (M.evalDisc p)))
                  (toHyp (M⁻¹.evalDisc ((h : DiskAut).evalDisc 0))) :=
                (minkB_toHyp_evalDisc M⁻¹ _ _).symm
            _ = minkB (toHyp p) (toHyp ((M⁻¹ * (h : DiskAut)).evalDisc 0)) := by
                rw [evalDisc_inv_evalDisc, ← evalDisc_mul]
      _ = ∑ h ∈ S, minkB (toHyp p) (toHyp (((g⁻¹ * h : H) : DiskAut).evalDisc 0)) := rfl
      _ = ∑ h ∈ S, minkB (toHyp p) (toHyp ((h : DiskAut).evalDisc 0)) := by
          exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun _ => rfl)
  have hMp_eq1 : minkB (toHyp (M.evalDisc p)) (toHyp p) = 1 := by
    rw [htoHyp_p, hmink_u, hmink_sum, hinv_sum, ← hmink_sum, ← hmink_u, ← htoHyp_p]
    rw [htoHyp_p]
    unfold minkB
    dsimp only [u]
    linarith [hu_mink]
  exact (minkB_toHyp_eq_one_iff (M.evalDisc p) p).mp hMp_eq1

/-- Section 5.2 (`k = 0`, two rotations): if `R_L, R_R` are nonidentity rotations and `J`
is a connector, then `⟨R_L, J⁻¹ R_R J⟩` in `DiskAut` is infinite. -/
theorem subgroup_two_rotations_infinite {ζ₁ ζ₂ : Circle} (hζ₁ : ζ₁ ≠ 1) (hζ₂ : ζ₂ ≠ 1)
    {J : DiskAut} (hJ : J.IsConnector) :
    Infinite (Subgroup.closure ({ofCircle ζ₁, J⁻¹ * ofCircle ζ₂ * J} : Set DiskAut)) := by
  by_contra hnotinf
  rw [not_infinite_iff_finite] at hnotinf
  have : Finite (Subgroup.closure ({ofCircle ζ₁, J⁻¹ * ofCircle ζ₂ * J} : Set DiskAut)) := hnotinf
  obtain ⟨p, hp⟩ := finite_subgroup_exists_fixed_point
    (Subgroup.closure ({ofCircle ζ₁, J⁻¹ * ofCircle ζ₂ * J} : Set DiskAut))
  have h1 : (ofCircle ζ₁).evalDisc p = p :=
    hp (ofCircle ζ₁) (Subgroup.subset_closure (Set.mem_insert _ _))
  have h2 : (J⁻¹ * ofCircle ζ₂ * J).evalDisc p = p :=
    hp (J⁻¹ * ofCircle ζ₂ * J)
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hp0 : p = 0 := by
    have h1C : (ζ₁ : ℂ) * (p : ℂ) = (p : ℂ) := by
      have h1' := congrArg Complex.UnitDisc.coe h1
      change (ofCircle ζ₁).evalC (p : ℂ) = (p : ℂ) at h1'
      simpa [evalC_ofCircle] using h1'
    have hmul : ((ζ₁ : ℂ) - 1) * (p : ℂ) = 0 := by linear_combination h1C
    have hne : (ζ₁ : ℂ) - 1 ≠ 0 := fun h => hζ₁ (Circle.coe_injective (sub_eq_zero.mp h))
    exact Complex.UnitDisc.coe_injective ((mul_eq_zero.mp hmul).resolve_left hne)
  rw [hp0] at h2
  have hJ0_fix : (ofCircle ζ₂).evalDisc (J.evalDisc 0) = J.evalDisc 0 := by
    have := congrArg J.evalDisc h2
    simpa [evalDisc_mul, evalDisc_evalDisc_inv] using this
  have hJ0C : (ζ₂ : ℂ) * (J.evalDisc 0 : ℂ) = (J.evalDisc 0 : ℂ) := by
    have h2' := congrArg Complex.UnitDisc.coe hJ0_fix
    change (ofCircle ζ₂).evalC (J.evalDisc 0 : ℂ) = (J.evalDisc 0 : ℂ) at h2'
    simpa [evalC_ofCircle] using h2'
  have hmul2 : ((ζ₂ : ℂ) - 1) * (J.evalDisc 0 : ℂ) = 0 := by linear_combination hJ0C
  have hne2 : (ζ₂ : ℂ) - 1 ≠ 0 := fun h => hζ₂ (Circle.coe_injective (sub_eq_zero.mp h))
  exact hJ ((mul_eq_zero.mp hmul2).resolve_left hne2)

end

end MobiusLifts.DiskAut

namespace MobiusLifts

open Complex
open scoped ComplexConjugate

/-- Proved `prop_diskAut_commutes_reflect` (Section 3.3 reflection commutation). -/
theorem prop_diskAut_commutes_reflect_proved (M : DiskAut) (b : ℂ) (hb0 : b ≠ 0)
    (hden1 : 1 + conj (M.shift : ℂ) * b ≠ 0)
    (_hden2 : 1 + conj (M.shift : ℂ) * DiskAut.reflect b ≠ 0)
    (hMb0 : M.evalC b ≠ 0) :
    M.evalC (DiskAut.reflect b) = DiskAut.reflect (M.evalC b) := by
  have h2 : b + (M.shift : ℂ) ≠ 0 := by
    intro h0
    apply hMb0
    unfold DiskAut.evalC
    rw [h0, mul_zero, zero_div]
  exact DiskAut.evalC_reflect M b hb0 hden1 h2

/-- Proved `prop_5_1_conj_rot_is_connector` (Section 5.1 connector and unique interior fixed point). -/
theorem prop_5_1_conj_rot_is_connector_proved (J : DiskAut) (hJ : J.IsConnector)
    (R : Circle) (hR : R ≠ 1) :
    (J * DiskAut.ofCircle R * J⁻¹).IsConnector ∧
    (∀ z : Complex.UnitDisc,
      (J * DiskAut.ofCircle R * J⁻¹).evalDisc z = z ↔ z = J.evalDisc 0) := by
  refine ⟨DiskAut.isConnector_conj_rot J hJ R hR, fun z => ?_⟩
  constructor
  · intro hfix
    have h1 : (DiskAut.ofCircle R).evalDisc (J⁻¹.evalDisc z) = J⁻¹.evalDisc z := by
      have := congrArg J⁻¹.evalDisc hfix
      simpa [DiskAut.evalDisc_mul, DiskAut.evalDisc_inv_evalDisc] using this
    have h1C : (R : ℂ) * (J⁻¹.evalDisc z : ℂ) = (J⁻¹.evalDisc z : ℂ) := by
      have h1' := congrArg Complex.UnitDisc.coe h1
      change (DiskAut.ofCircle R).evalC (J⁻¹.evalDisc z : ℂ) = (J⁻¹.evalDisc z : ℂ) at h1'
      simpa [DiskAut.evalC_ofCircle] using h1'
    have hRne : (R : ℂ) - 1 ≠ 0 := fun h => hR (Circle.coe_injective (sub_eq_zero.mp h))
    have hJinvz : J⁻¹.evalDisc z = 0 := by
      have hmul : ((R : ℂ) - 1) * (J⁻¹.evalDisc z : ℂ) = 0 := by linear_combination h1C
      exact Complex.UnitDisc.coe_injective ((mul_eq_zero.mp hmul).resolve_left hRne)
    have := congrArg J.evalDisc hJinvz
    simpa [DiskAut.evalDisc_evalDisc_inv] using this
  · rintro rfl
    rw [DiskAut.evalDisc_mul, DiskAut.evalDisc_mul, DiskAut.evalDisc_inv_evalDisc,
      DiskAut.evalDisc_ofCircle_zero]

/-- Proved `prop_5_2_finite_subgroup_fixed_point` (Section 5.2 common fixed point). -/
theorem prop_5_2_finite_subgroup_fixed_point_proved (H : Subgroup DiskAut)
    (hfin : (H : Set DiskAut).Finite) :
    ∃ c : Complex.UnitDisc, ∀ g ∈ H, g.evalDisc c = c := by
  have : Finite H := Set.Finite.to_subtype hfin
  exact DiskAut.finite_subgroup_exists_fixed_point H

/-- Proved `prop_5_2_two_rotations_infinite` (Section 5.2, `k = 0`, two rotations). -/
theorem prop_5_2_two_rotations_infinite_proved (R₁ R₂ : Circle) (hR₁ : R₁ ≠ 1) (hR₂ : R₂ ≠ 1)
    (J : DiskAut) (hJ : J.IsConnector) :
    ¬ (Subgroup.closure ({DiskAut.ofCircle R₁, J⁻¹ * DiskAut.ofCircle R₂ * J} : Set DiskAut) :
        Set DiskAut).Finite := by
  intro hfin
  have hinf := DiskAut.subgroup_two_rotations_infinite hR₁ hR₂ hJ
  have hfinSub : Finite (Subgroup.closure ({DiskAut.ofCircle R₁, J⁻¹ * DiskAut.ofCircle R₂ * J} : Set DiskAut)) :=
    Set.Finite.to_subtype hfin
  exact @not_finite _ hinf hfinSub

/-- Proved `prop_5_5_displacement_cosine` (Section 5.5 displacement & cosine rule). -/
theorem prop_5_5_displacement_cosine_proved (L : DiskAut) (hL : L.IsConnector)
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
      L⁻¹.displacement < D.displacement) := by
  refine ⟨DiskAut.displacement_inv L, ?_, DiskAut.sinh_half_displacement_conj_rot L θ, ?_⟩
  · rw [DiskAut.displacement_mul_ofCircle, DiskAut.displacement_ofCircle_mul]
  · intro hθ
    have ⟨h1, h2⟩ := DiskAut.sinh_half_displacement_conj_rot_ratio L hL θ hθ
    exact ⟨h1, lt_of_lt_of_le h2 h1, DiskAut.displacement_conj_rot_gt L hL θ hθ⟩

end MobiusLifts
