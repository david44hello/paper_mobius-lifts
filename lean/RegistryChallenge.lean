/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Finite cyclic covers of the Möbius group amalgamate freely over rotations

The definitions and the fourteen compared theorems of the formalization of the paper
https://doi.org/10.5281/zenodo.25136766, with its numbers. The proofs are open here and complete in
the library `MobiusLifts`, which has the same definitions.

**The question.** For `m ≥ 1` let `G_m` be the group of continuous circle maps `f` with
`f(v)^m = M(v^m)` for an automorphism `M` of the unit disk. All `G_m` contain the rotations. Can a
product of such maps be a rotation if neighbouring levels `m` differ and no factor is a rotation?

**The answer.** No. So the free product of all `G_m`, amalgamated over the rotations, embeds in the
real analytic diffeomorphisms of the circle (Theorem 1.1). On the line, the universal covering group
of `PSL(2, ℝ)` and the affine maps with slopes in a group of positive rational numbers generate
their free product amalgamated over the translations (Theorem 1.2).

**What is a hypothesis.** Theorems 1.1 and 1.2 and three consequences use four textbook facts on
smooth projective curves over `ℂ`, stated for function fields: `CurveTheoryHyp` in Section 5. The
equivalence with reduced words and the eight parts of Example 2.1 have no such hypothesis.
-/

@[expose] public section

open Complex Set Polynomial
open scoped ComplexConjugate

namespace MobiusLifts

/-! ## 1. Automorphisms of the unit disk -/

/-- A holomorphic automorphism of the open unit disk `𝔻`, canonically written as
`M(z) = rot * (z + shift) / (1 + conj shift * z)` with `rot ∈ S¹` and `shift ∈ 𝔻`. -/
structure DiskAut where
  /-- The rotation factor on the unit circle. -/
  rot : Circle
  /-- The point of the disk that is added in the numerator. -/
  shift : Complex.UnitDisc

namespace DiskAut

/-- Two disk automorphisms with the same `rot` and the same `shift` are equal. -/
@[ext] lemma ext {M₁ M₂ : DiskAut} (hrot : M₁.rot = M₂.rot) (hshift : M₁.shift = M₂.shift) :
    M₁ = M₂ := by
  cases M₁; cases M₂; cases hrot; cases hshift; rfl

/-- Underlying fractional linear map on `ℂ`. -/
noncomputable def evalC (M : DiskAut) (z : ℂ) : ℂ :=
  (M.rot : ℂ) * (z + (M.shift : ℂ)) / (1 + conj (M.shift : ℂ) * z)

/-- The identity automorphism. -/
noncomputable def one : DiskAut := ⟨1, 0⟩

/-- Pure rotation `z ↦ ζ * z`. -/
noncomputable def ofCircle (ζ : Circle) : DiskAut := ⟨ζ, 0⟩

/-- Dalthorp–Pickrell convention `s ↦ (s + conj b) / (1 + b * s)` for `b ∈ 𝔻`. -/
noncomputable def dpMap (b : Complex.UnitDisc) : DiskAut := ⟨1, star b⟩
/-- The denominator of a disk automorphism has no zero in the closed unit disk. -/
lemma denom_ne_zero_of_norm_le_one (a : Complex.UnitDisc) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + conj (a : ℂ) * z ≠ 0 := by
  intro h
  have h1 : ‖conj (a : ℂ) * z‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ), norm_nonneg z]
/-- The difference of the squared absolute values of denominator and numerator. -/
lemma normSq_denom_sub_num (a z : ℂ) :
    normSq (1 + conj a * z) - normSq (z + a) = (1 - normSq a) * (1 - normSq z) := by
  simp [normSq_apply]; ring
/-- The value of `1 - |M(z)|²` on the closed disk. -/
lemma one_sub_sq_norm_evalC (M : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 - ‖M.evalC z‖ ^ 2 =
    (1 - normSq M.shift) * (1 - normSq z) / normSq (1 + conj (M.shift : ℂ) * z) := by
  have h := normSq_pos.mpr (denom_ne_zero_of_norm_le_one M.shift hz)
  rw [← normSq_denom_sub_num, ← normSq_eq_norm_sq, evalC, map_div₀, map_mul, Circle.normSq_coe,
    one_mul, sub_div, div_self h.ne']
/-- A disk automorphism maps the open disk into itself. -/
lemma norm_evalC_lt_one (M : DiskAut) (z : Complex.UnitDisc) : ‖M.evalC z‖ < 1 := by
  have h := M.one_sub_sq_norm_evalC z.norm_lt_one.le
  have h1 := div_pos (mul_pos (sub_pos.mpr M.shift.normSq_lt_one) (sub_pos.mpr z.normSq_lt_one))
    (normSq_pos.mpr (denom_ne_zero_of_norm_le_one M.shift z.norm_lt_one.le))
  nlinarith [norm_nonneg (M.evalC z)]
/-- A disk automorphism maps the unit circle into itself. -/
lemma norm_evalC_eq_one (M : DiskAut) (v : Circle) : ‖M.evalC v‖ = 1 := by
  have h := M.one_sub_sq_norm_evalC v.norm_coe.le
  rw [Circle.normSq_coe, sub_self, mul_zero, zero_div] at h
  nlinarith [norm_nonneg (M.evalC v)]
/-- A disk automorphism maps the closed disk into itself. -/
lemma norm_evalC_le_one (M : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖M.evalC z‖ ≤ 1 :=
  hz.lt_or_eq.elim (fun h => (M.norm_evalC_lt_one (.mk z h)).le)
    fun h => (M.norm_evalC_eq_one ⟨z, mem_sphere_zero_iff_norm.mpr h⟩).le

/-- Action of `DiskAut` on `S¹`. -/
noncomputable def evalCircle (M : DiskAut) (v : Circle) : Circle :=
  ⟨M.evalC v, mem_sphere_zero_iff_norm.mpr (M.norm_evalC_eq_one v)⟩
/-- The value at `0` is `rot * shift`. -/
@[simp] lemma evalC_zero (M : DiskAut) : M.evalC 0 = (M.rot : ℂ) * (M.shift : ℂ) := by
  simp [evalC]
/-- Two disk automorphisms with the same values on `𝔻` are equal. -/
lemma ext_of_evalC {M₁ M₂ : DiskAut} (hC : ∀ z : Complex.UnitDisc, M₁.evalC z = M₂.evalC z) :
    M₁ = M₂ := by
  have hd (z : Complex.UnitDisc) := denom_ne_zero_of_norm_le_one M₂.shift z.norm_lt_one.le
  have h0 := (div_eq_zero_iff.mp ((hC (-M₁.shift)).symm.trans (by simp [evalC]))).resolve_right
    (hd _)
  have hshift : M₁.shift = M₂.shift := UnitDisc.coe_injective
    (neg_add_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left M₂.rot.coe_ne_zero))
  have : Nontrivial Complex.UnitDisc := ⟨.mk (1 / 2) (by norm_num), 0, by simp⟩
  obtain ⟨z, hz⟩ := exists_ne (-M₁.shift)
  have h := hC z
  rw [evalC, evalC, hshift, div_left_inj' (hd z)] at h
  refine DiskAut.ext (Circle.ext (mul_right_cancel₀ (fun h1 => hz ?_) h)) hshift
  exact UnitDisc.coe_injective (hshift ▸ eq_neg_of_add_eq_zero_left h1)
/-- On the unit circle the complex conjugate is the inverse. -/
lemma conj_coe_circle (ζ : Circle) : conj (ζ : ℂ) = (ζ : ℂ)⁻¹ := (Circle.coe_inv_eq_conj ζ).symm
/-- The denominator in the rotation factor of a composition is not zero. -/
lemma mul_denom_ne_zero (M₂ M₁ : DiskAut) :
    1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ) ≠ 0 := by
  simpa [mul_assoc] using
    denom_ne_zero_of_norm_le_one M₂.shift (M₁.rot • M₁.shift).norm_lt_one.le
/-- The numerator in the rotation factor of a composition is `M₁.rot` times a conjugate. -/
lemma mul_num_eq (M₂ M₁ : DiskAut) : (M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ) =
    M₁.rot * conj (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) := by
  simp [conj_coe_circle]; field_simp
/-- The rotation factor of a composition has absolute value `1`. -/
lemma mul_rot_norm_eq_one (M₂ M₁ : DiskAut) :
    ‖((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) /
      (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ))‖ = 1 := by
  rw [mul_num_eq, norm_div, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (mul_denom_ne_zero M₂ M₁))]
/-- The shift of a composition lies in the open disk. -/
lemma mul_shift_norm_lt_one (M₂ M₁ : DiskAut) :
    ‖((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) /
      ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ))‖ < 1 := by
  rw [mul_num_eq, norm_div, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj, ← norm_div]
  simpa [evalC, mul_assoc] using norm_evalC_lt_one ⟨1, M₂.shift⟩ (M₁.rot • M₁.shift)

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
/-- On the closed disk the product `mul` is the composition of the maps. -/
lemma mul_evalC (M₂ M₁ : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (M₂.mul M₁).evalC z = M₂.evalC (M₁.evalC z) := by
  have hd := mul_denom_ne_zero M₂ M₁
  have hn : (M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ) ≠ 0 := fun h => by
    simpa [h] using mul_rot_norm_eq_one M₂ M₁
  have h1 := denom_ne_zero_of_norm_le_one M₁.shift hz
  have h2 := denom_ne_zero_of_norm_le_one M₂.shift (M₁.norm_evalC_le_one hz)
  have h3 := denom_ne_zero_of_norm_le_one (M₂.mul M₁).shift hz
  have hr : ((M₂.mul M₁).rot : ℂ) = M₂.rot * (_ / _) := rfl
  have hs : ((M₂.mul M₁).shift : ℂ) = _ / _ := rfl
  rw [evalC, evalC, div_eq_div_iff h3 h2, hr, hs, evalC]
  rw [mul_comm (conj _)] at hd
  simp [conj_coe_circle]
  field_simp
  ring
/-- On the closed disk `inv` gives the inverse map. -/
lemma inv_evalC (M : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : M.inv.evalC (M.evalC z) = z := by
  have h1 := denom_ne_zero_of_norm_le_one M.shift hz
  rw [evalC, div_eq_iff (denom_ne_zero_of_norm_le_one M.inv.shift (M.norm_evalC_le_one hz))]
  rw [mul_comm] at h1
  simp [inv, evalC, conj_coe_circle]
  field_simp
  ring
/-- Composition is associative. -/
lemma comp_assoc (a b c : DiskAut) : (a.mul b).mul c = a.mul (b.mul c) :=
  ext_of_evalC fun z => by simp only [mul_evalC, z.norm_lt_one.le, c.norm_evalC_le_one]
/-- The identity is neutral on the left. -/
lemma one_comp (a : DiskAut) : one.mul a = a :=
  ext_of_evalC fun z => by rw [mul_evalC _ _ z.norm_lt_one.le]; simp [one, evalC]
/-- The identity is neutral on the right. -/
lemma comp_one (a : DiskAut) : a.mul one = a :=
  ext_of_evalC fun z => by rw [mul_evalC _ _ z.norm_lt_one.le]; simp [one, evalC]
/-- The inverse cancels on the left. -/
lemma inv_comp (a : DiskAut) : a.inv.mul a = one := ext_of_evalC fun z => by
  rw [mul_evalC _ _ z.norm_lt_one.le, inv_evalC a z.norm_lt_one.le]; simp [one, evalC]

/-- The disk automorphisms are a group under composition. -/
noncomputable instance : Group DiskAut where
  mul := DiskAut.mul
  one := DiskAut.one
  inv := DiskAut.inv
  mul_assoc := comp_assoc
  one_mul := one_comp
  mul_one := comp_one
  inv_mul_cancel := inv_comp
/-- On the circle the unit is the identity map. -/
lemma evalCircle_one (v : Circle) : (1 : DiskAut).evalCircle v = v :=
  Circle.ext (by change one.evalC v = v; simp [one, evalC])
/-- On the circle the product is the composition of the maps. -/
lemma evalCircle_mul (M N : DiskAut) (v : Circle) :
    (M * N).evalCircle v = M.evalCircle (N.evalCircle v) := Circle.ext (mul_evalC M N v.norm_coe.le)
/-- On the circle the inverse gives the inverse map. -/
lemma evalCircle_inv (M : DiskAut) (v : Circle) : M⁻¹.evalCircle (M.evalCircle v) = v :=
  Circle.ext (inv_evalC M v.norm_coe.le)
/-- On the circle `ofCircle ζ` is the multiplication by `ζ`. -/
lemma evalCircle_ofCircle (ζ v : Circle) : (ofCircle ζ).evalCircle v = ζ * v :=
  Circle.ext (by simp [evalCircle, evalC, ofCircle])

end DiskAut

/-! ## 2. Analytic diffeomorphisms of the line and the circle -/

/-- Orientation-preserving real-analytic diffeomorphisms of `ℝ`, `Diff^ω_+(ℝ)`. -/
structure DiffOmegaPosR where
  /-- The bijection of `ℝ`. -/
  toEquiv : Equiv.Perm ℝ
  /-- It is strictly increasing. -/
  strictMono : StrictMono toEquiv
  /-- It is real-analytic at every point. -/
  analytic : AnalyticOnNhd ℝ toEquiv Set.univ
  /-- Its inverse is real-analytic at every point. -/
  analytic_inv : AnalyticOnNhd ℝ toEquiv.symm Set.univ

namespace DiffOmegaPosR

/-- Two diffeomorphisms of `ℝ` with the same bijection are equal. -/
@[ext] lemma ext {f g : DiffOmegaPosR} (h : f.toEquiv = g.toEquiv) : f = g := by
  cases f; cases g; cases h; rfl

/-- A diffeomorphism of `ℝ` can be written as a function `ℝ → ℝ`. -/
instance : CoeFun DiffOmegaPosR (fun _ => ℝ → ℝ) := ⟨fun f => f.toEquiv⟩
/-- The inverse of a strictly increasing bijection is strictly increasing. -/
lemma strictMono_symm (f : DiffOmegaPosR) : StrictMono f.toEquiv.symm :=
  fun _ _ h => f.strictMono.lt_iff_lt.mp (by simpa using h)

/-- The diffeomorphisms of `ℝ` are a group under composition. -/
noncomputable instance : Group DiffOmegaPosR where
  mul f g :=
    { toEquiv := g.toEquiv.trans f.toEquiv
      strictMono := f.strictMono.comp g.strictMono
      analytic := f.analytic.comp g.analytic (fun _ _ => mem_univ _)
      analytic_inv := g.analytic_inv.comp f.analytic_inv (fun _ _ => mem_univ _) }
  one :=
    { toEquiv := Equiv.refl ℝ
      strictMono := strictMono_id
      analytic := analyticOnNhd_id
      analytic_inv := analyticOnNhd_id }
  inv f :=
    { toEquiv := f.toEquiv.symm
      strictMono := f.strictMono_symm
      analytic := f.analytic_inv
      analytic_inv := f.analytic }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := DiffOmegaPosR.ext (Equiv.ext fun x => f.toEquiv.symm_apply_apply x)
/-- The unit of the group is the identity map. -/
@[simp] lemma coe_one (x : ℝ) : ((1 : DiffOmegaPosR) : ℝ → ℝ) x = x := rfl
/-- The product of the group is the composition of the maps. -/
@[simp] lemma coe_mul (f g : DiffOmegaPosR) (x : ℝ) :
    ((f * g : DiffOmegaPosR) : ℝ → ℝ) x = f (g x) := rfl
/-- A diffeomorphism undoes its inverse. -/
lemma apply_inv_self (f : DiffOmegaPosR) (x : ℝ) : f (f⁻¹ x) = x := f.toEquiv.apply_symm_apply x
/-- The inverse of a map with `f(x + 1) = f(x) + 1` has the same property. -/
lemma inv_add_one {f : DiffOmegaPosR} (hf : ∀ x : ℝ, f (x + 1) = f x + 1) (x : ℝ) :
    f⁻¹ (x + 1) = f⁻¹ x + 1 :=
  f.toEquiv.injective (((apply_inv_self f _).trans (by rw [apply_inv_self])).trans (hf _).symm)
/-- A translation is strictly increasing. -/
lemma strictMono_addRight (t : ℝ) : StrictMono (Equiv.addRight t) := fun _ _ h => by simpa using h
/-- The inverse of a translation is real-analytic. -/
lemma analyticOnNhd_addRight_symm (t : ℝ) : AnalyticOnNhd ℝ (Equiv.addRight t).symm Set.univ :=
  analyticOnNhd_id.add analyticOnNhd_const

/-- Translation `x ↦ x + t` in `Diff^ω_+(ℝ)`. -/
noncomputable def translation (t : ℝ) : DiffOmegaPosR where
  toEquiv := Equiv.addRight t
  strictMono := strictMono_addRight t
  analytic := analyticOnNhd_id.add analyticOnNhd_const
  analytic_inv := analyticOnNhd_addRight_symm t
/-- The value of a translation. -/
@[simp] lemma translation_apply (t x : ℝ) : translation t x = x + t := rfl
/-- The translation by `0` is the identity. -/
lemma translation_zero : translation 0 = 1 := by ext x; simp
/-- The translation by a sum is the product of the translations. -/
lemma translation_add (t₁ t₂ : ℝ) : translation (t₁ + t₂) = translation t₁ * translation t₂ := by
  ext x; simp [add_comm t₁, add_assoc]

end DiffOmegaPosR

/-- Orientation-preserving real-analytic diffeomorphisms of `S¹`, `Diff^ω_+(S¹)`,
realized by bijections of `S¹` admitting a degree-1 lift in `Diff^ω_+(ℝ)` via
`x ↦ exp(2πix)`. -/
structure DiffOmegaPosCircle where
  /-- The bijection of the circle. -/
  toEquiv : Equiv.Perm Circle
  /-- It has a lift `F` in `Diff^ω_+(ℝ)` with `F(x + 1) = F(x) + 1`. -/
  hasLift : ∃ F : DiffOmegaPosR, (∀ x : ℝ, F (x + 1) = F x + 1) ∧
    ∀ x : ℝ, toEquiv (Real.fourierChar x) = Real.fourierChar (F x)

namespace DiffOmegaPosCircle

/-- Two diffeomorphisms of the circle with the same bijection are equal. -/
@[ext] lemma ext {f g : DiffOmegaPosCircle} (h : f.toEquiv = g.toEquiv) : f = g := by
  cases f; cases g; cases h; rfl

/-- A diffeomorphism of the circle can be written as a function `S¹ → S¹`. -/
instance : CoeFun DiffOmegaPosCircle (fun _ => Circle → Circle) := ⟨fun f => f.toEquiv⟩
/-- A composition of two circle maps with degree-1 lifts has a degree-1 lift. -/
lemma hasLift_comp (f g : DiffOmegaPosCircle) :
    ∃ F : DiffOmegaPosR, (∀ x : ℝ, F (x + 1) = F x + 1) ∧
      ∀ x : ℝ, (g.toEquiv.trans f.toEquiv) (Real.fourierChar x) = Real.fourierChar (F x) := by
  obtain ⟨F, hF, hf⟩ := f.hasLift
  obtain ⟨G, hG, hg⟩ := g.hasLift
  exact ⟨F * G, fun x => by simp [hG, hF], fun x => by simp [hg, hf]⟩
/-- The inverse of a circle map with a degree-1 lift has a degree-1 lift. -/
lemma hasLift_symm (f : DiffOmegaPosCircle) :
    ∃ F : DiffOmegaPosR, (∀ x : ℝ, F (x + 1) = F x + 1) ∧
      ∀ x : ℝ, f.toEquiv.symm (Real.fourierChar x) = Real.fourierChar (F x) := by
  obtain ⟨F, hF, hf⟩ := f.hasLift
  exact ⟨F⁻¹, F.inv_add_one hF, fun x =>
    (Equiv.symm_apply_eq _).mpr (by rw [hf, DiffOmegaPosR.apply_inv_self])⟩

/-- The diffeomorphisms of the circle are a group under composition. -/
noncomputable instance : Group DiffOmegaPosCircle where
  mul f g :=
    { toEquiv := g.toEquiv.trans f.toEquiv
      hasLift := hasLift_comp f g }
  one :=
    { toEquiv := Equiv.refl Circle
      hasLift := ⟨1, fun _ => rfl, fun _ => rfl⟩ }
  inv f :=
    { toEquiv := f.toEquiv.symm
      hasLift := hasLift_symm f }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := DiffOmegaPosCircle.ext (Equiv.ext fun x => f.toEquiv.symm_apply_apply x)
/-- The unit of the group is the identity map. -/
@[simp] lemma coe_one (v : Circle) : ((1 : DiffOmegaPosCircle) : Circle → Circle) v = v := rfl
/-- The product of the group is the composition of the maps. -/
@[simp] lemma coe_mul (f g : DiffOmegaPosCircle) (v : Circle) :
    ((f * g : DiffOmegaPosCircle) : Circle → Circle) v = f (g v) := rfl
/-- Every point of the circle is `exp(2πit)` for a real `t`. -/
lemma exists_fourierChar_eq (ρ : Circle) : ∃ t : ℝ, Real.fourierChar t = ρ :=
  ⟨Complex.arg ρ / (2 * Real.pi), by
    rw [Real.fourierChar_apply', mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
/-- A rotation has a translation as degree-1 lift. -/
lemma hasLift_mulLeft (ρ : Circle) :
    ∃ F : DiffOmegaPosR, (∀ x : ℝ, F (x + 1) = F x + 1) ∧
      ∀ x : ℝ, Equiv.mulLeft ρ (Real.fourierChar x) = Real.fourierChar (F x) := by
  obtain ⟨t, rfl⟩ := exists_fourierChar_eq ρ
  exact ⟨.translation t, fun x => by simp [add_right_comm], fun x => by
    simp [AddChar.map_add_eq_mul, mul_comm]⟩

/-- Rotation `v ↦ ρ * v` as an element of `Diff^ω_+(S¹)`. -/
noncomputable def rotation (ρ : Circle) : DiffOmegaPosCircle where
  toEquiv := Equiv.mulLeft ρ
  hasLift := hasLift_mulLeft ρ
/-- The value of a rotation. -/
@[simp] lemma rotation_apply (ρ v : Circle) : rotation ρ v = ρ * v := rfl
/-- The rotation by `1` is the identity. -/
lemma rotation_one : rotation 1 = 1 := by ext v; simp
/-- The rotation by a product is the product of the rotations. -/
lemma rotation_mul (ρ₁ ρ₂ : Circle) : rotation (ρ₁ * ρ₂) = rotation ρ₁ * rotation ρ₂ := by
  ext v; simp [mul_assoc]

/-- Inclusion homomorphism `𝕋 = S¹ →* Diff^ω_+(S¹)`. -/
noncomputable def rotationHom : Circle →* DiffOmegaPosCircle where
  toFun := rotation
  map_one' := rotation_one
  map_mul' := rotation_mul

/-- Subgroup `𝕋` of rotations in `Diff^ω_+(S¹)`. -/
noncomputable def rotationGroup : Subgroup DiffOmegaPosCircle :=
  rotationHom.range

end DiffOmegaPosCircle

/-! ## 3. The groups of lifts and their amalgam over the rotations -/

/-- Paper's equation (1.1), stated verbatim for raw continuous circle maps:
`f : S¹ → S¹` is continuous and satisfies `f(v)^m = M(v^m)` for all `v ∈ S¹`. -/
def IsContinuousLift (m : ℕ+) (M : DiskAut) (f : Circle → Circle) : Prop :=
  Continuous f ∧ ∀ v : Circle, (f v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ))
/-- The identity is a level-`m` lift. -/
lemma exists_diskAut_one (m : ℕ+) : ∃ M : DiskAut, ∀ v : Circle,
    ((1 : DiffOmegaPosCircle) v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ)) :=
  ⟨1, fun _ => (DiskAut.evalCircle_one _).symm⟩
/-- A product of two level-`m` lifts is a level-`m` lift. -/
lemma exists_diskAut_mul (m : ℕ+) {f g : DiffOmegaPosCircle}
    (hf : ∃ M : DiskAut, ∀ v : Circle, (f v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ)))
    (hg : ∃ M : DiskAut, ∀ v : Circle, (g v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ))) :
    ∃ M : DiskAut, ∀ v : Circle, ((f * g) v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ)) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M * N, fun v => by rw [DiffOmegaPosCircle.coe_mul, hM, hN, DiskAut.evalCircle_mul]⟩
/-- The inverse of a level-`m` lift is a level-`m` lift. -/
lemma exists_diskAut_inv (m : ℕ+) {f : DiffOmegaPosCircle}
    (hf : ∃ M : DiskAut, ∀ v : Circle, (f v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ))) :
    ∃ M : DiskAut, ∀ v : Circle, (f⁻¹ v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ)) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M⁻¹, fun v => ?_⟩
  have h : f (f⁻¹ v) = v := f.toEquiv.apply_symm_apply v
  rw [← M.evalCircle_inv (f⁻¹ v ^ (m : ℕ)), ← hM, h]

/-- The group `G_m ≤ Diff^ω_+(S¹)` of level-`m` lifts of `Aut(𝔻)`:
`f(v)^m = M(v^m)` for some `M ∈ Aut(𝔻)`. -/
noncomputable def liftGroup (m : ℕ+) : Subgroup DiffOmegaPosCircle where
  carrier := { f | ∃ M : DiskAut, ∀ v : Circle, (f v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ)) }
  one_mem' := exists_diskAut_one m
  mul_mem' := fun hf hg => exists_diskAut_mul m hf hg
  inv_mem' := fun hf => exists_diskAut_inv m hf
/-- Every rotation lies in `G_m`. -/
lemma rotation_mem_liftGroup (m : ℕ+) (ρ : Circle) : DiffOmegaPosCircle.rotation ρ ∈ liftGroup m :=
  ⟨DiskAut.ofCircle (ρ ^ (m : ℕ)), fun v => by simp [DiskAut.evalCircle_ofCircle, mul_pow]⟩

/-- Inclusion of rotations `𝕋 = Circle` into `G_m`. -/
noncomputable def rotationToLiftGroup (m : ℕ+) : Circle →* liftGroup m where
  toFun ρ := ⟨DiffOmegaPosCircle.rotation ρ, rotation_mem_liftGroup m ρ⟩
  map_one' := Subtype.ext DiffOmegaPosCircle.rotation_one
  map_mul' ρ₁ ρ₂ := Subtype.ext (DiffOmegaPosCircle.rotation_mul ρ₁ ρ₂)
/-- The inclusion of the rotations into `G_m` is compatible with `rotationHom`. -/
lemma subtype_comp_rotationToLiftGroup (m : ℕ+) :
    (liftGroup m).subtype.comp (rotationToLiftGroup m) = DiffOmegaPosCircle.rotationHom := rfl

/-- The full amalgamated free product `∗_{𝕋, m ≥ 1} G_m`. -/
abbrev circleAmalgam : Type :=
  Monoid.PushoutI rotationToLiftGroup

/-- The natural homomorphism `∗_{𝕋, m ≥ 1} G_m →* Diff^ω_+(S¹)` of Theorem 1.1. -/
noncomputable def circleAmalgamHom : circleAmalgam →* DiffOmegaPosCircle :=
  Monoid.PushoutI.lift (fun m => (liftGroup m).subtype) DiffOmegaPosCircle.rotationHom
    subtype_comp_rotationToLiftGroup

/-- The amalgamated free product restricted to a subset `S ⊆ ℕ+` of levels. -/
abbrev circleAmalgamSub (S : Set ℕ+) : Type :=
  Monoid.PushoutI (fun m : S => rotationToLiftGroup m.1)

/-- The natural homomorphism `∗_{𝕋, m ∈ S} G_m →* Diff^ω_+(S¹)`. -/
noncomputable def circleAmalgamSubHom (S : Set ℕ+) : circleAmalgamSub S →* DiffOmegaPosCircle :=
  Monoid.PushoutI.lift (fun m : S => (liftGroup m.1).subtype) DiffOmegaPosCircle.rotationHom
    (fun m => subtype_comp_rotationToLiftGroup m.1)

/-! ## 4. The line action -/

/-- The unit `1` of `ℚ` is positive. -/
lemma unit_one_pos : (0 : ℚ) < ((1 : ℚˣ) : ℚ) := one_pos
/-- A product of positive units of `ℚ` is positive. -/
lemma unit_mul_pos {a b : ℚˣ} (ha : (0 : ℚ) < (a : ℚ)) (hb : (0 : ℚ) < (b : ℚ)) :
    (0 : ℚ) < ((a * b : ℚˣ) : ℚ) := mul_pos ha hb
/-- The inverse of a positive unit of `ℚ` is positive. -/
lemma unit_inv_pos {a : ℚˣ} (ha : (0 : ℚ) < (a : ℚ)) : (0 : ℚ) < ((a⁻¹ : ℚˣ) : ℚ) := by simpa

/-- Multiplicative group `ℚ_{>0}` of positive rationals, realized as a subgroup of `ℚˣ`. -/
def posRatSubgroup : Subgroup ℚˣ where
  carrier := { q : ℚˣ | (0 : ℚ) < (q : ℚ) }
  one_mem' := Set.mem_ofPred.mpr unit_one_pos
  mul_mem' := fun ha hb =>
    Set.mem_ofPred.mpr (unit_mul_pos (Set.mem_ofPred.mp ha) (Set.mem_ofPred.mp hb))
  inv_mem' := fun ha => Set.mem_ofPred.mpr (unit_inv_pos (Set.mem_ofPred.mp ha))

/-- The type of positive rationals `ℚ_{>0}`. -/
abbrev PosRat : Type := posRatSubgroup
/-- A unit of `ℚ` lies in the subgroup iff it is positive. -/
lemma mem_posRatSubgroup {q : ℚˣ} : q ∈ posRatSubgroup ↔ (0 : ℚ) < (q : ℚ) := Iff.rfl
/-- An element of `ℚ_{>0}` is positive. -/
lemma posRat_pos (q : PosRat) : (0 : ℚ) < ((q : ℚˣ) : ℚ) := mem_posRatSubgroup.mp q.2

/-- Inclusion of translations `ℝ →* Diff^ω_+(ℝ)` (via `Multiplicative ℝ`). -/
noncomputable def translationHom : Multiplicative ℝ →* DiffOmegaPosR where
  toFun t := DiffOmegaPosR.translation (Multiplicative.toAdd t)
  map_one' := DiffOmegaPosR.translation_zero
  map_mul' t₁ t₂ :=
    DiffOmegaPosR.translation_add (Multiplicative.toAdd t₁) (Multiplicative.toAdd t₂)
/-- The identity of `ℝ` is a degree-1 lift of a disk automorphism. -/
lemma cover_one : (∀ x : ℝ, (1 : DiffOmegaPosR) (x + 1) = (1 : DiffOmegaPosR) x + 1) ∧
    ∃ M : DiskAut, ∀ x : ℝ,
      Real.fourierChar ((1 : DiffOmegaPosR) x) = M.evalCircle (Real.fourierChar x) :=
  ⟨fun _ => rfl, 1, fun _ => (DiskAut.evalCircle_one _).symm⟩
/-- A product of two degree-1 lifts of disk automorphisms is such a lift. -/
lemma cover_mul {f g : DiffOmegaPosR}
    (hf : (∀ x : ℝ, f (x + 1) = f x + 1) ∧
      ∃ M : DiskAut, ∀ x : ℝ, Real.fourierChar (f x) = M.evalCircle (Real.fourierChar x))
    (hg : (∀ x : ℝ, g (x + 1) = g x + 1) ∧
      ∃ M : DiskAut, ∀ x : ℝ, Real.fourierChar (g x) = M.evalCircle (Real.fourierChar x)) :
    (∀ x : ℝ, (f * g) (x + 1) = (f * g) x + 1) ∧ ∃ M : DiskAut, ∀ x : ℝ,
      Real.fourierChar ((f * g) x) = M.evalCircle (Real.fourierChar x) := by
  obtain ⟨hf1, M, hM⟩ := hf
  obtain ⟨hg1, N, hN⟩ := hg
  exact ⟨fun x => by simp [hg1, hf1], M * N, fun x => by
    rw [DiffOmegaPosR.coe_mul, hM, hN, DiskAut.evalCircle_mul]⟩
/-- The inverse of a degree-1 lift of a disk automorphism is such a lift. -/
lemma cover_inv {f : DiffOmegaPosR}
    (hf : (∀ x : ℝ, f (x + 1) = f x + 1) ∧
      ∃ M : DiskAut, ∀ x : ℝ, Real.fourierChar (f x) = M.evalCircle (Real.fourierChar x)) :
    (∀ x : ℝ, f⁻¹ (x + 1) = f⁻¹ x + 1) ∧
      ∃ M : DiskAut, ∀ x : ℝ, Real.fourierChar (f⁻¹ x) = M.evalCircle (Real.fourierChar x) := by
  obtain ⟨hf1, M, hM⟩ := hf
  refine ⟨f.inv_add_one hf1, M⁻¹, fun x => ?_⟩
  rw [← M.evalCircle_inv (Real.fourierChar (f⁻¹ x)), ← hM, DiffOmegaPosR.apply_inv_self]

/-- Universal covering group `P = PSL̃(2, ℝ) ≤ Diff^ω_+(ℝ)`: all degree-1 lifts of `G_1` to `ℝ`. -/
noncomputable def universalCoverPSL2R : Subgroup DiffOmegaPosR where
  carrier := { g | (∀ x : ℝ, g (x + 1) = g x + 1) ∧
    ∃ M : DiskAut, ∀ x : ℝ, Real.fourierChar (g x) = M.evalCircle (Real.fourierChar x) }
  one_mem' := cover_one
  mul_mem' := fun hf hg => cover_mul hf hg
  inv_mem' := fun hf => cover_inv hf
/-- The identity is affine with slope `1`. -/
lemma affine_one (Λ : Subgroup PosRat) : ∃ (lam : Λ) (t : ℝ), ∀ x : ℝ,
    (1 : DiffOmegaPosR) x = (((lam.1.1 : ℚˣ) : ℚ) : ℝ) * x + t := ⟨1, 0, fun x => by simp⟩
/-- A product of two affine maps with slopes in `Λ` is such a map. -/
lemma affine_mul (Λ : Subgroup PosRat) {f g : DiffOmegaPosR}
    (hf : ∃ (lam : Λ) (t : ℝ), ∀ x : ℝ, f x = (((lam.1.1 : ℚˣ) : ℚ) : ℝ) * x + t)
    (hg : ∃ (lam : Λ) (t : ℝ), ∀ x : ℝ, g x = (((lam.1.1 : ℚˣ) : ℚ) : ℝ) * x + t) :
    ∃ (lam : Λ) (t : ℝ), ∀ x : ℝ, (f * g) x = (((lam.1.1 : ℚˣ) : ℚ) : ℝ) * x + t := by
  obtain ⟨a, s, hf⟩ := hf
  obtain ⟨b, t, hg⟩ := hg
  exact ⟨a * b, (((a.1.1 : ℚˣ) : ℚ) : ℝ) * t + s, fun x => by simp [hf, hg]; ring⟩
/-- The inverse of an affine map with slope in `Λ` is such a map. -/
lemma affine_inv (Λ : Subgroup PosRat) {f : DiffOmegaPosR}
    (hf : ∃ (lam : Λ) (t : ℝ), ∀ x : ℝ, f x = (((lam.1.1 : ℚˣ) : ℚ) : ℝ) * x + t) :
    ∃ (lam : Λ) (t : ℝ), ∀ x : ℝ, f⁻¹ x = (((lam.1.1 : ℚˣ) : ℚ) : ℝ) * x + t := by
  obtain ⟨a, t, hf⟩ := hf
  refine ⟨a⁻¹, -(((a.1.1 : ℚˣ) : ℚ) : ℝ)⁻¹ * t, fun x => ?_⟩
  have h := hf (f⁻¹ x)
  rw [f.apply_inv_self] at h
  have hq : (((a.1.1 : ℚˣ) : ℚ) : ℝ) ≠ 0 := by simp
  simp only [InvMemClass.coe_inv, Units.val_inv_eq_inv_val, Rat.cast_inv]
  field_simp
  linarith

/-- Affine group `A_Λ = ℝ ⋊ Λ ≤ Diff^ω_+(ℝ)` for `Λ ≤ ℚ_{>0}`. -/
noncomputable def affineGroup (Λ : Subgroup PosRat) : Subgroup DiffOmegaPosR where
  carrier := { f | ∃ (lam : Λ) (t : ℝ), ∀ x : ℝ, f x = (((lam.1.1 : ℚˣ) : ℚ) : ℝ) * x + t }
  one_mem' := affine_one Λ
  mul_mem' := fun hf hg => affine_mul Λ hf hg
  inv_mem' := fun hf => affine_inv Λ hf
/-- Every translation lies in `P`. -/
lemma translationHom_mem_cover (t : Multiplicative ℝ) : translationHom t ∈ universalCoverPSL2R :=
  ⟨fun x => add_right_comm x 1 _, DiskAut.ofCircle (Real.fourierChar t.toAdd), fun x => by
    rw [DiskAut.evalCircle_ofCircle, mul_comm]; exact AddChar.map_add_eq_mul _ x _⟩

/-- Inclusion of translations into `P`. -/
noncomputable def translationToP : Multiplicative ℝ →* universalCoverPSL2R where
  toFun t := ⟨translationHom t, translationHom_mem_cover t⟩
  map_one' := Subtype.ext (map_one translationHom)
  map_mul' t₁ t₂ := Subtype.ext (map_mul translationHom t₁ t₂)
/-- Every translation lies in `A_Λ`. -/
lemma translationHom_mem_affineGroup (Λ : Subgroup PosRat) (t : Multiplicative ℝ) :
    translationHom t ∈ affineGroup Λ := ⟨1, t.toAdd, fun x => by simp [translationHom]⟩

/-- Inclusion of translations into `A_Λ`. -/
noncomputable def translationToAffine (Λ : Subgroup PosRat) :
    Multiplicative ℝ →* affineGroup Λ where
  toFun t := ⟨translationHom t, translationHom_mem_affineGroup Λ t⟩
  map_one' := Subtype.ext (map_one translationHom)
  map_mul' t₁ t₂ := Subtype.ext (map_mul translationHom t₁ t₂)

/-- The two factors of `P ∗_ℝ A_Λ`. -/
def LineFactor (Λ : Subgroup PosRat) : Bool → Type
  | false => universalCoverPSL2R
  | true => affineGroup Λ

/-- The two factors are groups. -/
noncomputable instance (Λ : Subgroup PosRat) : ∀ b : Bool, Group (LineFactor Λ b)
  | false => inferInstanceAs (Group universalCoverPSL2R)
  | true => inferInstanceAs (Group (affineGroup Λ))

/-- Amalgamating maps `ℝ →* P` and `ℝ →* A_Λ`. -/
noncomputable def lineAmalgamMap (Λ : Subgroup PosRat) :
    ∀ b : Bool, Multiplicative ℝ →* LineFactor Λ b
  | false => translationToP
  | true => translationToAffine Λ

/-- The amalgamated free product `P ∗_ℝ A_Λ`. -/
abbrev lineAmalgam (Λ : Subgroup PosRat) : Type :=
  Monoid.PushoutI (lineAmalgamMap Λ)
/-- The inclusion of the translations into `P` is compatible with `translationHom`. -/
lemma translationToP_comp : universalCoverPSL2R.subtype.comp translationToP = translationHom := rfl
/-- The inclusion of the translations into `A_Λ` is compatible with `translationHom`. -/
lemma translationToAffine_comp (Λ : Subgroup PosRat) :
    (affineGroup Λ).subtype.comp (translationToAffine Λ) = translationHom := rfl

/-- The natural homomorphism `P ∗_ℝ A_Λ →* Diff^ω_+(ℝ)` of Theorem 1.2. -/
noncomputable def lineAmalgamHom (Λ : Subgroup PosRat) : lineAmalgam Λ →* DiffOmegaPosR :=
  Monoid.PushoutI.lift
    (fun b => match b with
      | false => universalCoverPSL2R.subtype
      | true => (affineGroup Λ).subtype)
    translationHom
    (fun b => match b with
      | false => translationToP_comp
      | true => translationToAffine_comp Λ)

/-- Positive rational `2` in `ℚ_{>0}`. -/
def posRatTwo : PosRat := ⟨Units.mk0 (2 : ℚ) two_ne_zero, mem_posRatSubgroup.mpr two_pos⟩

/-- Positive rational `3` in `ℚ_{>0}`. -/
def posRatThree : PosRat := ⟨Units.mk0 (3 : ℚ) three_ne_zero, mem_posRatSubgroup.mpr three_pos⟩

/-- The Kitano–Mitsumatsu–Morita slope subgroup `Z_{(2,3)} = ⟨2, 3⟩ ≤ ℚ_{>0}`. -/
def kmmSubgroup : Subgroup PosRat :=
  Subgroup.closure {posRatTwo, posRatThree}

/-! ## 5. The curve theory that is a hypothesis -/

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

/-- The hypothesis from the literature: a curve theory `CurveTheory Ω` is given for every
algebraically closed field `Ω` that contains `ℂ`. -/
abbrev CurveTheoryHyp : Type 1 :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω], CurveTheory Ω

/-! ## 6. Example 2.1 -/

namespace Example21

/-- Formula (3.1) of Dalthorp–Pickrell (arXiv v4, Lemma 3):
`(∏_{j=1}^r m_j) / (∏_{j=1}^{r-1} gcd(m_j, m_{j+1}))`. -/
def dpFormula31 : List ℕ → ℚ
  | [] => 1
  | [m] => (m : ℚ)
  | m₁ :: m₂ :: rest =>
      ((m₁ : ℚ) / (Nat.gcd m₁ m₂ : ℚ)) * dpFormula31 (m₂ :: rest)
/-- The point `1/2` lies in the open disk. -/
lemma norm_param_b1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num

/-- Parameter `b₁ = 1/2 ∈ 𝔻` of Example 2.1. -/
noncomputable def paramB1 : Complex.UnitDisc :=
  Complex.UnitDisc.mk (1 / 2 : ℂ) norm_param_b1
/-- The point `-1/4` lies in the open disk. -/
lemma norm_param_b2 : ‖(-1 / 4 : ℂ)‖ < 1 := by norm_num

/-- Parameter `b₂ = -1/4 ∈ 𝔻` of Example 2.1. -/
noncomputable def paramB2 : Complex.UnitDisc :=
  Complex.UnitDisc.mk (-1 / 4 : ℂ) norm_param_b2
/-- The point `i/2` lies in the open disk. -/
lemma norm_param_b3 : ‖(Complex.I / 2 : ℂ)‖ < 1 := by norm_num

/-- Parameter `b₃ = i/2 ∈ 𝔻` of Example 2.1. -/
noncomputable def paramB3 : Complex.UnitDisc :=
  Complex.UnitDisc.mk (Complex.I / 2 : ℂ) norm_param_b3

/-- Projected disk automorphism `A(s) = (2s + 1)/(s + 2)` from `b₁ = 1/2`. -/
noncomputable def mapA : DiskAut := DiskAut.dpMap paramB1

/-- Projected disk automorphism `B(s) = (4s - 1)/(4 - s)` from `b₂ = -1/4`. -/
noncomputable def mapB : DiskAut := DiskAut.dpMap paramB2

/-- Projected disk automorphism `C(s) = (2s - i)/(2 + i s)` from `b₃ = i/2`. -/
noncomputable def mapC : DiskAut := DiskAut.dpMap paramB3

/-- Constant `c = 3(1 + i)/√5` of Example 2.1. -/
noncomputable def constC : ℂ :=
  3 * (1 + Complex.I) / (Real.sqrt 5 : ℂ)

/-- Output `u = (2 - i)/√5 ∈ S¹` at `x = 1`. -/
noncomputable def rootU : ℂ :=
  (2 - Complex.I) / (Real.sqrt 5 : ℂ)

/-- Output `v = (1 - 2i)/√5 ∈ S¹` at `x = 1`. -/
noncomputable def rootV : ℂ :=
  (1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ)

/-- Complex bivariate form of the `+` factor of equation (2.1):
`(x² + 2) w² + i(2x² + 1) - c x w`. -/
noncomputable def factorPlusC (x w : ℂ) : ℂ :=
  (x ^ 2 + 2) * w ^ 2 + Complex.I * (2 * x ^ 2 + 1) - constC * x * w

/-- Complex bivariate form of the `-` factor of equation (2.1):
`(x² + 2) w² + i(2x² + 1) + c x w`. -/
noncomputable def factorMinusC (x w : ℂ) : ℂ :=
  (x ^ 2 + 2) * w ^ 2 + Complex.I * (2 * x ^ 2 + 1) + constC * x * w

/-- The `+` quadratic in `ℂ(X)[W]` corresponding to `(X² + 2)W² - c X W + i(2X² + 1)`. -/
noncomputable def quadPlus : Polynomial (RatFunc ℂ) :=
  Polynomial.C (RatFunc.X ^ 2 + 2) * Polynomial.X ^ 2 -
    Polynomial.C (RatFunc.C constC * RatFunc.X) * Polynomial.X +
    Polynomial.C (RatFunc.C Complex.I * (2 * RatFunc.X ^ 2 + 1))

/-- The `-` quadratic in `ℂ(X)[W]` corresponding to `(X² + 2)W² + c X W + i(2X² + 1)`. -/
noncomputable def quadMinus : Polynomial (RatFunc ℂ) :=
  Polynomial.C (RatFunc.X ^ 2 + 2) * Polynomial.X ^ 2 +
    Polynomial.C (RatFunc.C constC * RatFunc.X) * Polynomial.X +
    Polynomial.C (RatFunc.C Complex.I * (2 * RatFunc.X ^ 2 + 1))

/-- Principal Dalthorp–Pickrell (0.1) level-`m` lift of `dpMap b`:
`φ_m(b)(v) = v · exp(-2 i arg(1 + b v^m) / m)` (well-defined on `S¹` since `‖b‖ < 1`
keeps `Re(1 + b v^m) > 0`). -/
noncomputable def dpPrincipalLift (m : ℕ+) (b : Complex.UnitDisc) (v : Circle) : Circle :=
  v * Circle.exp (-2 * Complex.arg (1 + (b : ℂ) * (v : ℂ) ^ (m : ℕ)) / (m : ℝ))

/-- The singular, intersection, and branch locus of the Example 2.1 curve in `ℂ`:
zeros of `x (x² + 2) (2x² + 1) (5x² + 4) (4x² + 5)`. -/
def branchLocus : Set ℂ :=
  { x : ℂ | x * (x ^ 2 + 2) * (2 * x ^ 2 + 1) * (5 * x ^ 2 + 4) * (4 * x ^ 2 + 5) = 0 }

end Example21

/-! ## The compared theorems -/

/-- Theorem 1.1 (Circle amalgam): the natural homomorphism `∗_{𝕋, m ≥ 1} G_m → Diff^ω_+(S¹)`
is injective, given the curve theory `CurveTheoryHyp`. -/
theorem theorem_1_1_circle_amalgam (hCurve : CurveTheoryHyp) :
    Function.Injective circleAmalgamHom := by
  sorry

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
            DiffOmegaPosCircle.rotationGroup := by
  sorry

/-- Tsuboi's Question 8.6: any two distinct levels generate their free product amalgamated
over rotations. -/
theorem corollary_tsuboi_q86 (hCurve : CurveTheoryHyp) (m₁ m₂ : ℕ+) (hne : m₁ ≠ m₂) :
    Function.Injective (circleAmalgamSubHom ({m₁, m₂} : Set ℕ+)) := by
  sorry

/-- Theorem 1.2 (Line action): for every positive rational slope subgroup `Λ ≤ ℚ_{>0}`,
the natural homomorphism `P ∗_ℝ A_Λ → Diff^ω_+(ℝ)` is injective. -/
theorem theorem_1_2_line_action (hCurve : CurveTheoryHyp) (Λ : Subgroup PosRat) :
    Function.Injective (lineAmalgamHom Λ) := by
  sorry

/-- Kitano–Mitsumatsu–Morita map (9): injectivity for `Z_{(2,3)} = ⟨2, 3⟩ ≤ ℚ_{>0}`. -/
theorem corollary_kmm_injective (hCurve : CurveTheoryHyp) :
    Function.Injective (lineAmalgamHom kmmSubgroup) := by
  sorry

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
            DiffOmegaPosCircle.rotation (ρ j.succ) * (f j : DiffOmegaPosCircle) := by
  sorry

/-- Formula (3.1) of Dalthorp–Pickrell (arXiv v4, Lemma 3) applied to levels `(2, 4, 2)`
evaluates to `4`. -/
theorem example_2_1_dp_formula_31 :
    Example21.dpFormula31 [2, 4, 2] = 4 := by
  sorry

/-- Explicit fractional-linear formulas for the three projected disk automorphisms
`A, B, C` of Example 2.1. -/
theorem example_2_1_maps (s : ℂ) :
    (s + 2 ≠ 0 → Example21.mapA.evalC s = (2 * s + 1) / (s + 2)) ∧
    (4 - s ≠ 0 → Example21.mapB.evalC s = (4 * s - 1) / (4 - s)) ∧
    (2 + Complex.I * s ≠ 0 →
      Example21.mapC.evalC s = (2 * s - Complex.I) / (2 + Complex.I * s)) := by
  sorry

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
    (Example21.factorPlusC x w = 0 ∨ Example21.factorMinusC x w = 0) := by
  sorry

/-- Both quadratic factors of Example 2.1 are distinct and irreducible over `ℂ(X)`, so each
component field has exact degree `2` over `ℂ(X)` (neither has degree `4` nor degree `1`). -/
theorem example_2_1_quadratics_distinct_irreducible :
    Example21.quadPlus ≠ Example21.quadMinus ∧
    Irreducible Example21.quadPlus ∧
    Irreducible Example21.quadMinus ∧
    Module.finrank (RatFunc ℂ) (AdjoinRoot Example21.quadPlus) = 2 ∧
    Module.finrank (RatFunc ℂ) (AdjoinRoot Example21.quadMinus) = 2 := by
  sorry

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
      (Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + 4) = 1 := by
  sorry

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
    (Example21.dpPrincipalLift 2 Example21.paramB3 1 : ℂ) = Example21.rootU := by
  sorry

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
      w 1 ≠ Example21.rootU ∧ w 1 ≠ -Example21.rootV) := by
  sorry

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
      wMinus 0 = -Example21.rootU ∧ wMinus 1 = Example21.rootV := by
  sorry

end MobiusLifts
