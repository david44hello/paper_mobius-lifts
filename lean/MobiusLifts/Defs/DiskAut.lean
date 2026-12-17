/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace MobiusLifts

/-- A holomorphic automorphism of the open unit disk `𝔻`, canonically written as
`M(z) = rot * (z + shift) / (1 + conj shift * z)` with `rot ∈ S¹` and `shift ∈ 𝔻`. -/
@[ext]
structure DiskAut where
  rot : Circle
  shift : Complex.UnitDisc

namespace DiskAut

/-- Underlying fractional linear map on `ℂ`. -/
noncomputable def evalC (M : DiskAut) (z : ℂ) : ℂ :=
  (M.rot : ℂ) * (z + (M.shift : ℂ)) / (1 + conj (M.shift : ℂ) * z)

/-- The identity automorphism. -/
noncomputable def one : DiskAut := ⟨1, 0⟩

/-- Pure rotation `z ↦ ζ * z`. -/
noncomputable def ofCircle (ζ : Circle) : DiskAut := ⟨ζ, 0⟩

/-- Dalthorp–Pickrell convention `s ↦ (s + conj b) / (1 + b * s)` for `b ∈ 𝔻`. -/
noncomputable def dpMap (b : Complex.UnitDisc) : DiskAut := ⟨1, star b⟩

/-- A disk automorphism is a rotation iff `M(0) = 0`, equivalently `M.shift = 0`. -/
def IsRotation (M : DiskAut) : Prop := M.shift = 0

/-- A connector is a disk automorphism moving `0` (`M(0) ≠ 0`, equivalently `M.shift ≠ 0`). -/
def IsConnector (M : DiskAut) : Prop := M.evalC 0 ≠ 0

/-- Reflection across `S¹`: `b* = 1 / conj b`. -/
noncomputable def reflect (b : ℂ) : ℂ := (conj b)⁻¹

lemma denom_ne_zero_of_norm_le_one (a : Complex.UnitDisc) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + conj (a : ℂ) * z ≠ 0 := by
  intro h
  have h1 : ‖conj (a : ℂ) * z‖ = 1 := by
    have : conj (a : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  have h2 : ‖conj (a : ℂ) * z‖ < 1 := by
    calc ‖conj (a : ℂ) * z‖ = ‖(a : ℂ)‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖(a : ℂ)‖ * 1 := by gcongr
      _ = ‖(a : ℂ)‖ := mul_one _
      _ < 1 := a.norm_lt_one
  linarith

lemma normSq_denom_sub_num (a z : ℂ) :
    Complex.normSq (1 + conj a * z) - Complex.normSq (z + a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma norm_evalC_lt_one (M : DiskAut) (z : Complex.UnitDisc) : ‖M.evalC z‖ < 1 := by
  have hd : 1 + conj (M.shift : ℂ) * (z : ℂ) ≠ 0 :=
    denom_ne_zero_of_norm_le_one M.shift (le_of_lt z.norm_lt_one)
  have hpos : 0 < Complex.normSq (1 + conj (M.shift : ℂ) * (z : ℂ)) -
      Complex.normSq ((z : ℂ) + (M.shift : ℂ)) := by
    rw [normSq_denom_sub_num]
    exact mul_pos (sub_pos.mpr M.shift.normSq_lt_one) (sub_pos.mpr z.normSq_lt_one)
  have hsq : Complex.normSq (M.evalC z) < 1 := by
    simp only [evalC, map_div₀, map_mul, Circle.normSq_coe, one_mul]
    rw [div_lt_one (Complex.normSq_pos.mpr hd)]
    linarith
  have h1 : ‖M.evalC z‖ ^ 2 < 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, one_pow]
    exact hsq
  nlinarith [norm_nonneg (M.evalC z)]

lemma norm_evalC_eq_one (M : DiskAut) (v : Circle) : ‖M.evalC v‖ = 1 := by
  have hd : 1 + conj (M.shift : ℂ) * (v : ℂ) ≠ 0 :=
    denom_ne_zero_of_norm_le_one M.shift (le_of_eq v.norm_coe)
  have heq : Complex.normSq (1 + conj (M.shift : ℂ) * (v : ℂ)) =
      Complex.normSq ((v : ℂ) + (M.shift : ℂ)) := by
    have h := normSq_denom_sub_num (M.shift : ℂ) (v : ℂ)
    rw [Circle.normSq_coe, sub_self, mul_zero] at h
    linarith
  have hsq : Complex.normSq (M.evalC v) = 1 := by
    simp only [evalC, map_div₀, map_mul, Circle.normSq_coe, one_mul]
    rw [← heq, div_self (Complex.normSq_pos.mpr hd).ne']
  have h1 : ‖M.evalC v‖ ^ 2 = 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, one_pow]
    exact hsq
  nlinarith [norm_nonneg (M.evalC v)]

/-- Action of `DiskAut` on `𝔻`. -/
noncomputable def evalDisc (M : DiskAut) (z : Complex.UnitDisc) : Complex.UnitDisc :=
  Complex.UnitDisc.mk (M.evalC z) (M.norm_evalC_lt_one z)

/-- Action of `DiskAut` on `S¹`. -/
noncomputable def evalCircle (M : DiskAut) (v : Circle) : Circle :=
  ⟨M.evalC v, mem_sphere_zero_iff_norm.mpr (M.norm_evalC_eq_one v)⟩

@[simp] lemma coe_evalDisc (M : DiskAut) (z : Complex.UnitDisc) :
    (M.evalDisc z : ℂ) = M.evalC z := rfl

@[simp] lemma coe_evalCircle (M : DiskAut) (v : Circle) :
    (M.evalCircle v : ℂ) = M.evalC v := rfl

@[simp] lemma evalC_zero (M : DiskAut) : M.evalC 0 = (M.rot : ℂ) * (M.shift : ℂ) := by
  simp [evalC]

lemma isConnector_iff_shift_ne_zero (M : DiskAut) : M.IsConnector ↔ M.shift ≠ 0 := by
  simp only [IsConnector, evalC_zero, ne_eq, mul_eq_zero, Circle.coe_ne_zero, false_or,
    Complex.UnitDisc.coe_eq_zero]

/-- Extensionality from action on `𝔻`. -/
lemma ext_of_evalDisc {M₁ M₂ : DiskAut} (h : ∀ z : Complex.UnitDisc, M₁.evalDisc z = M₂.evalDisc z) :
    M₁ = M₂ := by
  have hC : ∀ z : Complex.UnitDisc, M₁.evalC z = M₂.evalC z := fun z =>
    congrArg Subtype.val (h z)
  have hshift : M₁.shift = M₂.shift := by
    have hneg := hC (-M₁.shift)
    have hL : M₁.evalC ((-M₁.shift : Complex.UnitDisc) : ℂ) = 0 := by
      simp [evalC]
    rw [hL] at hneg
    have hd : 1 + conj (M₂.shift : ℂ) * ((-M₁.shift : Complex.UnitDisc) : ℂ) ≠ 0 :=
      denom_ne_zero_of_norm_le_one M₂.shift (le_of_lt (-M₁.shift).norm_lt_one)
    have hnum : (M₂.rot : ℂ) * (((-M₁.shift : Complex.UnitDisc) : ℂ) + (M₂.shift : ℂ)) = 0 :=
      (div_eq_zero_iff.mp hneg.symm).resolve_right hd
    have hadd : (-(M₁.shift : ℂ)) + (M₂.shift : ℂ) = 0 := by
      simpa [Complex.UnitDisc.coe_neg] using (mul_eq_zero.mp hnum).resolve_left M₂.rot.coe_ne_zero
    exact Complex.UnitDisc.coe_injective (by linear_combination -hadd)
  have hrot : M₁.rot = M₂.rot := by
    by_cases ha : M₁.shift = 0
    · have hhalf : ‖((1 / 2 : ℂ))‖ < 1 := by norm_num
      let z0 : Complex.UnitDisc := Complex.UnitDisc.mk (1 / 2 : ℂ) hhalf
      have hz := hC z0
      have ha2 : M₂.shift = 0 := hshift ▸ ha
      simp only [evalC, ha, ha2, Complex.UnitDisc.coe_zero, add_zero, map_zero, zero_mul,
        div_one] at hz
      have hz0 : (z0 : ℂ) ≠ 0 := by
        change (1 / 2 : ℂ) ≠ 0
        norm_num
      exact Circle.coe_injective (mul_right_cancel₀ hz0 hz)
    · have h0 := hC 0
      change M₁.evalC 0 = M₂.evalC 0 at h0
      simp only [evalC_zero, hshift] at h0
      have ha2 : (M₂.shift : ℂ) ≠ 0 := by
        rw [← hshift, ne_eq, Complex.UnitDisc.coe_eq_zero]
        exact ha
      exact Circle.coe_injective (mul_right_cancel₀ ha2 h0)
  exact DiskAut.ext hrot hshift

lemma mul_rot_norm_eq_one (M₂ M₁ : DiskAut) :
    ‖((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) /
      (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ))‖ = 1 := by
  have hd : 1 + conj (M₂.shift : ℂ) * ((M₁.rot : ℂ) * (M₁.shift : ℂ)) ≠ 0 := by
    apply denom_ne_zero_of_norm_le_one M₂.shift
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact le_of_lt M₁.shift.norm_lt_one
  have hd' : 1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ) ≠ 0 := by
    simpa [mul_assoc] using hd
  have hnorm : Complex.normSq ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) =
      Complex.normSq (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) := by
    have h1 : Complex.normSq ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) =
        Complex.normSq (conj (M₁.rot : ℂ) * ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ))) := by
      rw [map_mul, Complex.normSq_conj, Circle.normSq_coe, one_mul]
    rw [h1]
    have h2 : conj (M₁.rot : ℂ) * ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) =
        conj (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) := by
      have hrr : conj (M₁.rot : ℂ) * (M₁.rot : ℂ) = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
      simp only [map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc conj (M₁.rot : ℂ) * ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ))
          = conj (M₁.rot : ℂ) * (M₁.rot : ℂ) +
              conj (M₁.rot : ℂ) * (M₂.shift : ℂ) * conj (M₁.shift : ℂ) := by ring
        _ = 1 + (M₂.shift : ℂ) * conj (M₁.rot : ℂ) * conj (M₁.shift : ℂ) := by
              rw [hrr]; ring
    rw [h2, Complex.normSq_conj]
  have hsq : Complex.normSq (((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) /
      (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ))) = 1 := by
    rw [map_div₀, hnorm, div_self (Complex.normSq_pos.mpr hd').ne']
  have hsq2 : ‖((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) /
      (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ))‖ ^ 2 = 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, one_pow]
    exact hsq
  nlinarith [norm_nonneg (((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) /
      (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)))]

lemma mul_shift_norm_lt_one (M₂ M₁ : DiskAut) :
    ‖((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) /
      ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ))‖ < 1 := by
  have hpos : 0 < Complex.normSq ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) -
      Complex.normSq ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) := by
    have h1 : Complex.normSq ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) =
        Complex.normSq (1 + conj ((M₁.rot : ℂ) * (M₁.shift : ℂ)) * (M₂.shift : ℂ)) := by
      have ha : Complex.normSq ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) =
          Complex.normSq (conj (M₁.rot : ℂ) * ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ))) := by
        rw [map_mul, Complex.normSq_conj, Circle.normSq_coe, one_mul]
      rw [ha]
      have hrr : conj (M₁.rot : ℂ) * (M₁.rot : ℂ) = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
      congr 1
      simp only [map_mul]
      calc conj (M₁.rot : ℂ) * ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ))
          = conj (M₁.rot : ℂ) * (M₁.rot : ℂ) +
              conj (M₁.rot : ℂ) * conj (M₁.shift : ℂ) * (M₂.shift : ℂ) := by ring
        _ = 1 + conj (M₁.rot : ℂ) * conj (M₁.shift : ℂ) * (M₂.shift : ℂ) := by rw [hrr]
    rw [h1, add_comm ((M₁.rot : ℂ) * (M₁.shift : ℂ)) (M₂.shift : ℂ), normSq_denom_sub_num]
    have hms : Complex.normSq ((M₁.rot : ℂ) * (M₁.shift : ℂ)) = Complex.normSq (M₁.shift : ℂ) := by
      rw [map_mul, Circle.normSq_coe, one_mul]
    rw [hms]
    exact mul_pos (sub_pos.mpr M₁.shift.normSq_lt_one) (sub_pos.mpr M₂.shift.normSq_lt_one)
  have hden_pos : 0 < Complex.normSq ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) := by
    linarith [Complex.normSq_nonneg ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ))]
  have hsq : Complex.normSq (((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) /
      ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ))) < 1 := by
    rw [map_div₀, div_lt_one hden_pos]
    linarith
  have hsq2 : ‖((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) /
      ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ))‖ ^ 2 < 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, one_pow]
    exact hsq
  nlinarith [norm_nonneg (((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) /
      ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)))]

/-- Composition of disk automorphisms. -/
noncomputable def mul (M₂ M₁ : DiskAut) : DiskAut where
  rot := M₂.rot * ⟨((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) /
      (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)),
    mem_sphere_zero_iff_norm.mpr (mul_rot_norm_eq_one M₂ M₁)⟩
  shift := Complex.UnitDisc.mk
    (((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) /
      ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)))
    (mul_shift_norm_lt_one M₂ M₁)

/-- Inverse of a disk automorphism. -/
noncomputable def inv (M : DiskAut) : DiskAut :=
  ⟨M.rot⁻¹, -(M.rot • M.shift)⟩

lemma mul_evalC (M₂ M₁ : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (M₂.mul M₁).evalC z = M₂.evalC (M₁.evalC z) := by
  have hd1 : 1 + conj (M₁.shift : ℂ) * z ≠ 0 := denom_ne_zero_of_norm_le_one M₁.shift hz
  have hm1_le : ‖M₁.evalC z‖ ≤ 1 := by
    have hsq : Complex.normSq (M₁.evalC z) ≤ 1 := by
      simp only [evalC, map_div₀, map_mul, Circle.normSq_coe, one_mul]
      rw [div_le_one (Complex.normSq_pos.mpr hd1)]
      have h := normSq_denom_sub_num (M₁.shift : ℂ) z
      have hz1 : Complex.normSq z ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg z]
      have h0 : 0 ≤ (1 - Complex.normSq (M₁.shift : ℂ)) * (1 - Complex.normSq z) :=
        mul_nonneg (sub_nonneg.mpr (le_of_lt M₁.shift.normSq_lt_one)) (sub_nonneg.mpr hz1)
      linarith
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (M₁.evalC z)]
  have hd2 : 1 + conj (M₂.shift : ℂ) * (M₁.evalC z) ≠ 0 :=
    denom_ne_zero_of_norm_le_one M₂.shift hm1_le
  have hd12 : 1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ) ≠ 0 := by
    have h := denom_ne_zero_of_norm_le_one M₂.shift (z := (M₁.rot : ℂ) * (M₁.shift : ℂ)) (by
      rw [norm_mul, Circle.norm_coe, one_mul]; exact le_of_lt M₁.shift.norm_lt_one)
    simpa [mul_assoc] using h
  have hn12 : (M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ) ≠ 0 := by
    intro h
    have hnorm := mul_rot_norm_eq_one M₂ M₁
    rw [h, zero_div, norm_zero] at hnorm
    norm_num at hnorm
  have hd_mul : 1 + conj ((M₂.mul M₁).shift : ℂ) * z ≠ 0 :=
    denom_ne_zero_of_norm_le_one (M₂.mul M₁).shift hz
  have hrr : conj (M₁.rot : ℂ) * (M₁.rot : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  have hconj_n : conj ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) =
      conj (M₁.rot : ℂ) * (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) := by
    simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination (M₁.shift : ℂ) * conj (M₂.shift : ℂ) * hrr.symm
  have hconj_num : conj ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) =
      conj (M₁.rot : ℂ) * (conj (M₁.shift : ℂ) + (M₁.rot : ℂ) * conj (M₂.shift : ℂ)) := by
    simp only [map_add, map_mul]
    linear_combination conj (M₂.shift : ℂ) * hrr.symm
  have hcr : conj (M₁.rot : ℂ) ≠ 0 := by simp [Circle.coe_ne_zero]
  -- Simplify RHS into a single fraction with numerator/denominator
  have hrhs_num : (M₁.evalC z) + (M₂.shift : ℂ) =
      (((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) * z +
        ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ))) / (1 + conj (M₁.shift : ℂ) * z) := by
    simp only [evalC]
    rw [div_add' _ _ _ hd1]
    congr 1; ring
  have hrhs_den : 1 + conj (M₂.shift : ℂ) * (M₁.evalC z) =
      ((1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) +
        (conj (M₁.shift : ℂ) + (M₁.rot : ℂ) * conj (M₂.shift : ℂ)) * z) /
      (1 + conj (M₁.shift : ℂ) * z) := by
    simp only [evalC]
    rw [mul_div_assoc', one_add_div hd1]
    congr 1; ring
  have hlhs_num : ((M₂.mul M₁).rot : ℂ) * (z + ((M₂.mul M₁).shift : ℂ)) =
      (M₂.rot : ℂ) * (((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) * z +
        ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ))) /
      (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) := by
    simp only [mul, Complex.UnitDisc.coe_mk]
    change (M₂.rot : ℂ) * (((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) /
      (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ))) * _ = _
    rw [add_div' _ _ _ hn12]
    have : (((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) /
        (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ))) *
        ((z * ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) +
          ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ))) /
          ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ))) =
        (((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) * z +
          ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ))) /
        (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) := by
      field_simp [hn12, hd12]
    rw [mul_assoc, this, ← mul_div_assoc]
  have hlhs_den : 1 + conj ((M₂.mul M₁).shift : ℂ) * z =
      ((1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) +
        (conj (M₁.shift : ℂ) + (M₁.rot : ℂ) * conj (M₂.shift : ℂ)) * z) /
      (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) := by
    simp only [mul, Complex.UnitDisc.coe_mk, map_div₀, hconj_n, hconj_num]
    rw [mul_div_mul_left _ _ hcr, div_mul_eq_mul_div, one_add_div hd12]
  have hrhs_den_num : (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) +
      (conj (M₁.shift : ℂ) + (M₁.rot : ℂ) * conj (M₂.shift : ℂ)) * z ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hrhs_den
    exact hd2 hrhs_den
  calc (M₂.mul M₁).evalC z
      = ((M₂.mul M₁).rot : ℂ) * (z + ((M₂.mul M₁).shift : ℂ)) /
          (1 + conj ((M₂.mul M₁).shift : ℂ) * z) := rfl
    _ = ((M₂.rot : ℂ) * (((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) * z +
          ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)))) /
        ((1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) +
          (conj (M₁.shift : ℂ) + (M₁.rot : ℂ) * conj (M₂.shift : ℂ)) * z) := by
          rw [hlhs_num, hlhs_den, div_div_div_cancel_right₀ hd12]
    _ = M₂.evalC (M₁.evalC z) := by
          change _ = (M₂.rot : ℂ) * (M₁.evalC z + (M₂.shift : ℂ)) /
            (1 + conj (M₂.shift : ℂ) * M₁.evalC z)
          rw [hrhs_num, hrhs_den, ← mul_div_assoc, div_div_div_cancel_right₀ hd1]

lemma inv_evalC (M : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    M.inv.evalC (M.evalC z) = z := by
  have hd1 : 1 + conj (M.shift : ℂ) * z ≠ 0 := denom_ne_zero_of_norm_le_one M.shift hz
  have hcr : conj (M.rot : ℂ) = (M.rot : ℂ)⁻¹ := (Circle.coe_inv_eq_conj M.rot).symm
  have hrr : (M.rot : ℂ)⁻¹ * (M.rot : ℂ) = 1 := inv_mul_cancel₀ M.rot.coe_ne_zero
  have hms : (1 - Complex.normSq (M.shift : ℂ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr M.shift.normSq_lt_one).ne'
  have hnum : M.evalC z + (M.inv.shift : ℂ) =
      (M.rot : ℂ) * (1 - Complex.normSq (M.shift : ℂ)) * z / (1 + conj (M.shift : ℂ) * z) := by
    simp only [evalC, inv, Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_circle_smul]
    rw [div_add' _ _ _ hd1]
    congr 1
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  have hden : 1 + conj (M.inv.shift : ℂ) * M.evalC z =
      (1 - Complex.normSq (M.shift : ℂ)) / (1 + conj (M.shift : ℂ) * z) := by
    simp only [evalC, inv, Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_circle_smul,
      map_neg, map_mul, hcr]
    rw [mul_div_assoc', one_add_div hd1]
    congr 1
    rw [Complex.normSq_eq_conj_mul_self]
    linear_combination -((M.shift : ℂ) * conj (M.shift : ℂ) + conj (M.shift : ℂ) * z) * hrr
  change (M.inv.rot : ℂ) * (M.evalC z + (M.inv.shift : ℂ)) /
    (1 + conj (M.inv.shift : ℂ) * M.evalC z) = z
  rw [hnum, hden, ← mul_div_assoc, div_div_div_cancel_right₀ hd1]
  have hinv_rot : (M.inv.rot : ℂ) = (M.rot : ℂ)⁻¹ := by simp [inv]
  rw [hinv_rot]
  rw [show (M.rot : ℂ)⁻¹ * ((M.rot : ℂ) * (1 - Complex.normSq (M.shift : ℂ)) * z) =
      ((M.rot : ℂ)⁻¹ * (M.rot : ℂ)) * ((1 - Complex.normSq (M.shift : ℂ)) * z) by ring,
    hrr, one_mul, mul_div_cancel_left₀ _ hms]

noncomputable instance : Group DiskAut where
  mul := DiskAut.mul
  one := DiskAut.one
  inv := DiskAut.inv
  mul_assoc a b c := ext_of_evalDisc fun z => by
    apply Complex.UnitDisc.coe_injective
    change (a.mul b |>.mul c).evalC z = (a.mul (b.mul c)).evalC z
    rw [mul_evalC _ _ (le_of_lt z.norm_lt_one),
      mul_evalC _ _ (le_of_lt (c.norm_evalC_lt_one z)),
      mul_evalC _ _ (le_of_lt z.norm_lt_one),
      mul_evalC _ _ (le_of_lt z.norm_lt_one)]
  one_mul a := ext_of_evalDisc fun z => by
    apply Complex.UnitDisc.coe_injective
    change (one.mul a).evalC z = a.evalC z
    rw [mul_evalC _ _ (le_of_lt z.norm_lt_one)]
    simp [one, evalC]
  mul_one a := ext_of_evalDisc fun z => by
    apply Complex.UnitDisc.coe_injective
    change (a.mul one).evalC z = a.evalC z
    rw [mul_evalC _ _ (le_of_lt z.norm_lt_one)]
    simp [one, evalC]
  inv_mul_cancel a := ext_of_evalDisc fun z => by
    apply Complex.UnitDisc.coe_injective
    change (a.inv.mul a).evalC z = one.evalC z
    rw [mul_evalC _ _ (le_of_lt z.norm_lt_one), inv_evalC a (le_of_lt z.norm_lt_one)]
    simp [one, evalC]

/-- Poincaré hyperbolic distance of curvature `-1` on `𝔻`:
`d(z, w) = 2 artanh |(z - w) / (1 - conj w * z)| = log ((1 + r) / (1 - r))`. -/
noncomputable def hypDist (z w : Complex.UnitDisc) : ℝ :=
  let r := ‖((z : ℂ) - (w : ℂ)) / (1 - conj (w : ℂ) * (z : ℂ))‖
  Real.log ((1 + r) / (1 - r))

/-- Hyperbolic displacement `δ(M) = d(0, M(0))`. -/
noncomputable def displacement (M : DiskAut) : ℝ :=
  hypDist 0 (M.evalDisc 0)

end DiskAut

end MobiusLifts
