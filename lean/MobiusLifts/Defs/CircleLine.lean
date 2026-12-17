/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

@[expose] public section

open Complex Set

namespace MobiusLifts

/-- Orientation-preserving real-analytic diffeomorphisms of `ℝ`, `Diff^ω_+(ℝ)`. -/
@[ext]
structure DiffOmegaPosR where
  toEquiv : Equiv.Perm ℝ
  strictMono : StrictMono toEquiv
  analytic : AnalyticOnNhd ℝ toEquiv Set.univ
  analytic_inv : AnalyticOnNhd ℝ toEquiv.symm Set.univ

namespace DiffOmegaPosR

instance : CoeFun DiffOmegaPosR (fun _ => ℝ → ℝ) := ⟨fun f => f.toEquiv⟩

lemma strictMono_symm (f : DiffOmegaPosR) : StrictMono f.toEquiv.symm := by
  intro x y hxy
  by_contra h
  have hle : f.toEquiv.symm y ≤ f.toEquiv.symm x := le_of_not_gt h
  have h2 : f.toEquiv (f.toEquiv.symm y) ≤ f.toEquiv (f.toEquiv.symm x) :=
    f.strictMono.monotone hle
  simp only [Equiv.apply_symm_apply] at h2
  linarith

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
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel f := by ext x; exact f.toEquiv.symm_apply_apply x

@[simp] lemma coe_one (x : ℝ) : ((1 : DiffOmegaPosR) : ℝ → ℝ) x = x := rfl
@[simp] lemma coe_mul (f g : DiffOmegaPosR) (x : ℝ) : ((f * g : DiffOmegaPosR) : ℝ → ℝ) x = f (g x) := rfl
@[simp] lemma coe_inv (f : DiffOmegaPosR) (x : ℝ) : ((f⁻¹ : DiffOmegaPosR) : ℝ → ℝ) x = f.toEquiv.symm x := rfl

/-- Translation `x ↦ x + t` in `Diff^ω_+(ℝ)`. -/
noncomputable def translation (t : ℝ) : DiffOmegaPosR where
  toEquiv := Equiv.addRight t
  strictMono := fun _ _ h => by change _ + t < _ + t; linarith
  analytic := analyticOnNhd_id.add analyticOnNhd_const
  analytic_inv := by
    change AnalyticOnNhd ℝ (fun x : ℝ => x - t) Set.univ
    exact analyticOnNhd_id.sub analyticOnNhd_const

@[simp] lemma translation_apply (t x : ℝ) : translation t x = x + t := rfl

/-- Positive dilation `x ↦ q * x` in `Diff^ω_+(ℝ)` for `q > 0`. -/
noncomputable def scaling {q : ℝ} (hq : 0 < q) : DiffOmegaPosR where
  toEquiv :=
    { toFun := fun x => q * x
      invFun := fun x => q⁻¹ * x
      left_inv := fun x => by field_simp [hq.ne']
      right_inv := fun x => by field_simp [hq.ne'] }
  strictMono := fun _ _ h => mul_lt_mul_of_pos_left h hq
  analytic := analyticOnNhd_const.mul analyticOnNhd_id
  analytic_inv := analyticOnNhd_const.mul analyticOnNhd_id

@[simp] lemma scaling_apply {q : ℝ} (hq : 0 < q) (x : ℝ) : scaling hq x = q * x := rfl

end DiffOmegaPosR

/-- Orientation-preserving real-analytic diffeomorphisms of `S¹`, `Diff^ω_+(S¹)`,
realized by bijections of `S¹` admitting a degree-1 lift in `Diff^ω_+(ℝ)` via
`x ↦ exp(2πix)`. -/
@[ext]
structure DiffOmegaPosCircle where
  toEquiv : Equiv.Perm Circle
  hasLift : ∃ F : DiffOmegaPosR, (∀ x : ℝ, F (x + 1) = F x + 1) ∧
    ∀ x : ℝ, toEquiv (Real.fourierChar x) = Real.fourierChar (F x)

namespace DiffOmegaPosCircle

instance : CoeFun DiffOmegaPosCircle (fun _ => Circle → Circle) := ⟨fun f => f.toEquiv⟩

noncomputable instance : Group DiffOmegaPosCircle where
  mul f g :=
    { toEquiv := g.toEquiv.trans f.toEquiv
      hasLift := by
        rcases f.hasLift with ⟨Ff, hFf_per, hFf⟩
        rcases g.hasLift with ⟨Fg, hFg_per, hFg⟩
        refine ⟨Ff * Fg, ?_, ?_⟩
        · intro x
          simp only [DiffOmegaPosR.coe_mul, hFg_per, hFf_per]
        · intro x
          change f (g (Real.fourierChar x)) = Real.fourierChar (Ff (Fg x))
          rw [hFg, hFf] }
  one :=
    { toEquiv := Equiv.refl Circle
      hasLift := ⟨1, fun _ => rfl, fun _ => rfl⟩ }
  inv f :=
    { toEquiv := f.toEquiv.symm
      hasLift := by
        rcases f.hasLift with ⟨Ff, hFf_per, hFf⟩
        refine ⟨Ff⁻¹, ?_, ?_⟩
        · intro x
          apply Ff.toEquiv.injective
          change Ff (Ff⁻¹ (x + 1)) = Ff (Ff⁻¹ x + 1)
          rw [hFf_per]
          have h1 : Ff (Ff⁻¹ (x + 1)) = x + 1 := Ff.toEquiv.apply_symm_apply (x + 1)
          have h2 : Ff (Ff⁻¹ x) = x := Ff.toEquiv.apply_symm_apply x
          rw [h1, h2]
        · intro x
          apply f.toEquiv.injective
          change f (f.toEquiv.symm (Real.fourierChar x)) = f (Real.fourierChar (Ff⁻¹ x))
          rw [f.toEquiv.apply_symm_apply, hFf]
          have h2 : Ff (Ff⁻¹ x) = x := Ff.toEquiv.apply_symm_apply x
          rw [h2] }
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel f := DiffOmegaPosCircle.ext (Equiv.ext fun x => f.toEquiv.symm_apply_apply x)

@[simp] lemma coe_one (v : Circle) : ((1 : DiffOmegaPosCircle) : Circle → Circle) v = v := rfl
@[simp] lemma coe_mul (f g : DiffOmegaPosCircle) (v : Circle) :
    ((f * g : DiffOmegaPosCircle) : Circle → Circle) v = f (g v) := rfl
@[simp] lemma coe_inv (f : DiffOmegaPosCircle) (v : Circle) :
    ((f⁻¹ : DiffOmegaPosCircle) : Circle → Circle) v = f.toEquiv.symm v := rfl

lemma exists_fourierChar_eq (ρ : Circle) : ∃ t : ℝ, Real.fourierChar t = ρ := by
  refine ⟨Complex.arg (ρ : ℂ) / (2 * Real.pi), ?_⟩
  apply Circle.coe_injective
  rw [Real.fourierChar_apply]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul : (2 * Real.pi * (Complex.arg (ρ : ℂ) / (2 * Real.pi)) : ℝ) = Complex.arg (ρ : ℂ) := by
    field_simp [hpi]
  rw [hmul]
  have h := Complex.norm_mul_exp_arg_mul_I (ρ : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  exact h

/-- Rotation `v ↦ ρ * v` as an element of `Diff^ω_+(S¹)`. -/
noncomputable def rotation (ρ : Circle) : DiffOmegaPosCircle where
  toEquiv := Equiv.mulLeft ρ
  hasLift := by
    rcases exists_fourierChar_eq ρ with ⟨t, ht⟩
    refine ⟨DiffOmegaPosR.translation t, fun x => by simp [add_right_comm], fun x => ?_⟩
    change ρ * Real.fourierChar x = Real.fourierChar (x + t)
    rw [AddChar.map_add_eq_mul, ht, mul_comm]

@[simp] lemma rotation_apply (ρ v : Circle) : rotation ρ v = ρ * v := rfl

/-- Inclusion homomorphism `𝕋 = S¹ →* Diff^ω_+(S¹)`. -/
noncomputable def rotationHom : Circle →* DiffOmegaPosCircle where
  toFun := rotation
  map_one' := by ext v; simp
  map_mul' ρ₁ ρ₂ := by ext v; simp [mul_assoc]

/-- Subgroup `𝕋` of rotations in `Diff^ω_+(S¹)`. -/
noncomputable def rotationGroup : Subgroup DiffOmegaPosCircle :=
  rotationHom.range

end DiffOmegaPosCircle

/-- Paper's equation (1.1), stated verbatim for raw continuous circle maps:
`f : S¹ → S¹` is continuous and satisfies `f(v)^m = M(v^m)` for all `v ∈ S¹`. -/
def IsContinuousLift (m : ℕ+) (M : DiskAut) (f : Circle → Circle) : Prop :=
  Continuous f ∧ ∀ v : Circle, (f v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ))

/-- The group `G_m ≤ Diff^ω_+(S¹)` of level-`m` lifts of `Aut(𝔻)`:
`f(v)^m = M(v^m)` for some `M ∈ Aut(𝔻)`. -/
noncomputable def liftGroup (m : ℕ+) : Subgroup DiffOmegaPosCircle where
  carrier := { f | ∃ M : DiskAut, ∀ v : Circle, (f v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ)) }
  one_mem' := ⟨1, fun v => by
    apply Circle.coe_injective
    change ((v ^ (m : ℕ) : Circle) : ℂ) = DiskAut.one.evalC (v ^ (m : ℕ))
    simp [DiskAut.evalC, DiskAut.one]⟩
  mul_mem' := by
    rintro f g ⟨Mf, hMf⟩ ⟨Mg, hMg⟩
    refine ⟨Mf * Mg, fun v => ?_⟩
    rw [DiffOmegaPosCircle.coe_mul, hMf, hMg]
    apply Circle.coe_injective
    exact (DiskAut.mul_evalC Mf Mg (le_of_eq (v ^ (m : ℕ)).norm_coe)).symm
  inv_mem' := by
    rintro f ⟨Mf, hMf⟩
    refine ⟨Mf⁻¹, fun v => ?_⟩
    have h1 := hMf (f⁻¹ v)
    have h2 : f (f⁻¹ v) = v := f.toEquiv.apply_symm_apply v
    rw [h2] at h1
    rw [h1]
    apply Circle.coe_injective
    exact (DiskAut.inv_evalC Mf (le_of_eq ((f⁻¹ v) ^ (m : ℕ)).norm_coe)).symm

/-- Inclusion of rotations `𝕋 = Circle` into `G_m`. -/
noncomputable def rotationToLiftGroup (m : ℕ+) : Circle →* liftGroup m where
  toFun ρ := ⟨DiffOmegaPosCircle.rotation ρ, ⟨DiskAut.ofCircle (ρ ^ (m : ℕ)), fun v => by
    apply Circle.coe_injective
    simp [DiskAut.evalCircle, DiskAut.evalC, DiskAut.ofCircle, mul_pow]⟩⟩
  map_one' := by
    apply Subtype.ext
    ext v
    simp
  map_mul' ρ₁ ρ₂ := by
    apply Subtype.ext
    ext v
    simp [mul_assoc]

/-- The full amalgamated free product `∗_{𝕋, m ≥ 1} G_m`. -/
abbrev circleAmalgam : Type :=
  Monoid.PushoutI rotationToLiftGroup

/-- The natural homomorphism `∗_{𝕋, m ≥ 1} G_m →* Diff^ω_+(S¹)` of Theorem 1.1. -/
noncomputable def circleAmalgamHom : circleAmalgam →* DiffOmegaPosCircle :=
  Monoid.PushoutI.lift (fun m => (liftGroup m).subtype) DiffOmegaPosCircle.rotationHom (fun m => by
    ext ρ v
    rfl)

/-- The amalgamated free product restricted to a subset `S ⊆ ℕ+` of levels. -/
abbrev circleAmalgamSub (S : Set ℕ+) : Type :=
  Monoid.PushoutI (fun m : S => rotationToLiftGroup m.1)

/-- The natural homomorphism `∗_{𝕋, m ∈ S} G_m →* Diff^ω_+(S¹)`. -/
noncomputable def circleAmalgamSubHom (S : Set ℕ+) : circleAmalgamSub S →* DiffOmegaPosCircle :=
  Monoid.PushoutI.lift (fun m : S => (liftGroup m.1).subtype) DiffOmegaPosCircle.rotationHom (fun _ => by
    ext ρ v
    rfl)

/-- Multiplicative group `ℝ_{>0}` of positive reals, realized as a subgroup of `ℝˣ`. -/
def posRealSubgroup : Subgroup ℝˣ where
  carrier := { q : ℝˣ | (0 : ℝ) < (q : ℝ) }
  one_mem' := Set.mem_ofPred.mpr (by simp)
  mul_mem' := fun ha hb => Set.mem_ofPred.mpr (by
    rw [Units.val_mul]
    exact mul_pos (Set.mem_ofPred.mp ha) (Set.mem_ofPred.mp hb))
  inv_mem' := fun ha => Set.mem_ofPred.mpr (by
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr (Set.mem_ofPred.mp ha))

/-- The type of positive reals `ℝ_{>0}`. -/
abbrev PosReal : Type := posRealSubgroup

lemma mem_posRealSubgroup {q : ℝˣ} : q ∈ posRealSubgroup ↔ (0 : ℝ) < (q : ℝ) :=
  Iff.rfl

lemma posReal_pos (q : PosReal) : (0 : ℝ) < ((q : ℝˣ) : ℝ) :=
  mem_posRealSubgroup.mp q.2

/-- Affine group `A_Λ = ℝ ⋊ Λ ≤ Diff^ω_+(ℝ)` for any positive real slope subgroup `Λ ≤ ℝ_{>0}`. -/
noncomputable def realAffineGroup (Λ : Subgroup PosReal) : Subgroup DiffOmegaPosR where
  carrier := { f | ∃ (lam : Λ) (t : ℝ), ∀ x : ℝ, f x = ((lam.1.1 : ℝˣ) : ℝ) * x + t }
  one_mem' := ⟨1, 0, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨lam1, t1, hf⟩ ⟨lam2, t2, hg⟩
    refine ⟨lam1 * lam2, ((lam1.1.1 : ℝˣ) : ℝ) * t2 + t1, fun x => ?_⟩
    rw [DiffOmegaPosR.coe_mul, hf, hg]
    have hmul : (((lam1 * lam2).1.1 : ℝˣ) : ℝ) =
        ((lam1.1.1 : ℝˣ) : ℝ) * ((lam2.1.1 : ℝˣ) : ℝ) := rfl
    rw [hmul]
    ring
  inv_mem' := by
    rintro f ⟨lam, t, hf⟩
    refine ⟨lam⁻¹, -((lam.1.1 : ℝˣ) : ℝ)⁻¹ * t, fun x => ?_⟩
    have hpos : (0 : ℝ) < ((lam.1.1 : ℝˣ) : ℝ) := posReal_pos lam.1
    have h1 := hf (f⁻¹ x)
    have h2 : f (f⁻¹ x) = x := f.toEquiv.apply_symm_apply x
    rw [h2] at h1
    have hinv : (((lam⁻¹).1.1 : ℝˣ) : ℝ) = ((lam.1.1 : ℝˣ) : ℝ)⁻¹ := Units.val_inv_eq_inv_val _
    rw [hinv]
    field_simp [hpos.ne']
    linarith

/-- Multiplicative group `ℚ_{>0}` of positive rationals, realized as a subgroup of `ℚˣ`. -/
def posRatSubgroup : Subgroup ℚˣ where
  carrier := { q : ℚˣ | (0 : ℚ) < (q : ℚ) }
  one_mem' := Set.mem_ofPred.mpr (by simp)
  mul_mem' := fun ha hb => Set.mem_ofPred.mpr (by
    rw [Units.val_mul]
    exact mul_pos (Set.mem_ofPred.mp ha) (Set.mem_ofPred.mp hb))
  inv_mem' := fun ha => Set.mem_ofPred.mpr (by
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr (Set.mem_ofPred.mp ha))

/-- The type of positive rationals `ℚ_{>0}`. -/
abbrev PosRat : Type := posRatSubgroup

lemma mem_posRatSubgroup {q : ℚˣ} : q ∈ posRatSubgroup ↔ (0 : ℚ) < (q : ℚ) :=
  Iff.rfl

lemma posRat_pos (q : PosRat) : (0 : ℚ) < ((q : ℚˣ) : ℚ) :=
  mem_posRatSubgroup.mp q.2

/-- Inclusion of translations `ℝ →* Diff^ω_+(ℝ)` (via `Multiplicative ℝ`). -/
noncomputable def translationHom : Multiplicative ℝ →* DiffOmegaPosR where
  toFun t := DiffOmegaPosR.translation (Multiplicative.toAdd t)
  map_one' := by ext x; simp
  map_mul' t₁ t₂ := by
    ext x
    change x + (Multiplicative.toAdd t₁ + Multiplicative.toAdd t₂) =
      x + Multiplicative.toAdd t₂ + Multiplicative.toAdd t₁
    ring

/-- Subgroup of translations `ℝ ≤ Diff^ω_+(ℝ)`. -/
noncomputable def translationGroup : Subgroup DiffOmegaPosR :=
  translationHom.range

/-- Universal covering group `P = PSL̃(2, ℝ) ≤ Diff^ω_+(ℝ)`: all degree-1 lifts of `G_1` to `ℝ`. -/
noncomputable def universalCoverPSL2R : Subgroup DiffOmegaPosR where
  carrier := { g | (∀ x : ℝ, g (x + 1) = g x + 1) ∧
    ∃ M : DiskAut, ∀ x : ℝ, Real.fourierChar (g x) = M.evalCircle (Real.fourierChar x) }
  one_mem' := ⟨fun _ => rfl, ⟨1, fun x => by
    apply Circle.coe_injective
    change (Real.fourierChar x : ℂ) = DiskAut.one.evalC (Real.fourierChar x)
    simp [DiskAut.evalC, DiskAut.one]⟩⟩
  mul_mem' := by
    rintro f g ⟨hf_per, Mf, hMf⟩ ⟨hg_per, Mg, hMg⟩
    refine ⟨fun x => by simp [DiffOmegaPosR.coe_mul, hg_per, hf_per], ⟨Mf * Mg, fun x => ?_⟩⟩
    rw [DiffOmegaPosR.coe_mul, hMf, hMg]
    apply Circle.coe_injective
    exact (DiskAut.mul_evalC Mf Mg (le_of_eq (Real.fourierChar x).norm_coe)).symm
  inv_mem' := by
    rintro f ⟨hf_per, Mf, hMf⟩
    refine ⟨?_, ⟨Mf⁻¹, fun x => ?_⟩⟩
    · intro x
      apply f.toEquiv.injective
      change f (f⁻¹ (x + 1)) = f (f⁻¹ x + 1)
      rw [hf_per]
      have h1 : f (f⁻¹ (x + 1)) = x + 1 := f.toEquiv.apply_symm_apply (x + 1)
      have h2 : f (f⁻¹ x) = x := f.toEquiv.apply_symm_apply x
      rw [h1, h2]
    · have h1 := hMf (f⁻¹ x)
      have h2 : f (f⁻¹ x) = x := f.toEquiv.apply_symm_apply x
      rw [h2] at h1
      rw [h1]
      apply Circle.coe_injective
      exact (DiskAut.inv_evalC Mf (le_of_eq (Real.fourierChar (f⁻¹ x)).norm_coe)).symm

/-- Affine group `A_Λ = ℝ ⋊ Λ ≤ Diff^ω_+(ℝ)` for `Λ ≤ ℚ_{>0}`. -/
noncomputable def affineGroup (Λ : Subgroup PosRat) : Subgroup DiffOmegaPosR where
  carrier := { f | ∃ (lam : Λ) (t : ℝ), ∀ x : ℝ, f x = (((lam.1.1 : ℚˣ) : ℚ) : ℝ) * x + t }
  one_mem' := ⟨1, 0, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨lam1, t1, hf⟩ ⟨lam2, t2, hg⟩
    refine ⟨lam1 * lam2, (((lam1.1.1 : ℚˣ) : ℚ) : ℝ) * t2 + t1, fun x => ?_⟩
    rw [DiffOmegaPosR.coe_mul, hf, hg]
    have hmul : ((((lam1 * lam2).1.1 : ℚˣ) : ℚ) : ℝ) =
        (((lam1.1.1 : ℚˣ) : ℚ) : ℝ) * (((lam2.1.1 : ℚˣ) : ℚ) : ℝ) := by
      push_cast; rfl
    rw [hmul]
    ring
  inv_mem' := by
    rintro f ⟨lam, t, hf⟩
    refine ⟨lam⁻¹, -(((lam.1.1 : ℚˣ) : ℚ) : ℝ)⁻¹ * t, fun x => ?_⟩
    have hqpos : (0 : ℚ) < ((lam.1.1 : ℚˣ) : ℚ) := posRat_pos lam.1
    have hpos : (0 : ℝ) < (((lam.1.1 : ℚˣ) : ℚ) : ℝ) := by exact_mod_cast hqpos
    have h1 := hf (f⁻¹ x)
    have h2 : f (f⁻¹ x) = x := f.toEquiv.apply_symm_apply x
    rw [h2] at h1
    have hinv : ((((lam⁻¹).1.1 : ℚˣ) : ℚ) : ℝ) = (((lam.1.1 : ℚˣ) : ℚ) : ℝ)⁻¹ := by
      push_cast; rfl
    rw [hinv]
    have hne : (((lam.1.1 : ℚˣ) : ℚ) : ℝ) ≠ 0 := hpos.ne'
    field_simp [hne]
    linarith

/-- Inclusion of translations into `P`. -/
noncomputable def translationToP : Multiplicative ℝ →* universalCoverPSL2R where
  toFun t := ⟨translationHom t, ⟨fun x => by
    change x + 1 + Multiplicative.toAdd t = x + Multiplicative.toAdd t + 1; ring,
    ⟨DiskAut.ofCircle (Real.fourierChar (Multiplicative.toAdd t)), fun x => by
      apply Circle.coe_injective
      change (Real.fourierChar (x + Multiplicative.toAdd t) : ℂ) = _
      rw [AddChar.map_add_eq_mul, Circle.coe_mul]
      simp [DiskAut.evalCircle, DiskAut.evalC, DiskAut.ofCircle, mul_comm]⟩⟩⟩
  map_one' := by
    apply Subtype.ext
    ext x
    simp
  map_mul' t₁ t₂ := by
    apply Subtype.ext
    ext x
    change x + (Multiplicative.toAdd t₁ + Multiplicative.toAdd t₂) =
      x + Multiplicative.toAdd t₂ + Multiplicative.toAdd t₁
    ring

/-- Inclusion of translations into `A_Λ`. -/
noncomputable def translationToAffine (Λ : Subgroup PosRat) : Multiplicative ℝ →* affineGroup Λ where
  toFun t := ⟨translationHom t, ⟨1, Multiplicative.toAdd t, fun x => by
    change x + Multiplicative.toAdd t = (((1 : ℚˣ) : ℚ) : ℝ) * x + Multiplicative.toAdd t
    simp⟩⟩
  map_one' := by
    apply Subtype.ext
    ext x
    simp
  map_mul' t₁ t₂ := by
    apply Subtype.ext
    ext x
    change x + (Multiplicative.toAdd t₁ + Multiplicative.toAdd t₂) =
      x + Multiplicative.toAdd t₂ + Multiplicative.toAdd t₁
    ring

/-- The two factors of `P ∗_ℝ A_Λ`. -/
def LineFactor (Λ : Subgroup PosRat) : Bool → Type
  | false => universalCoverPSL2R
  | true => affineGroup Λ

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

/-- The natural homomorphism `P ∗_ℝ A_Λ →* Diff^ω_+(ℝ)` of Theorem 1.2. -/
noncomputable def lineAmalgamHom (Λ : Subgroup PosRat) : lineAmalgam Λ →* DiffOmegaPosR :=
  Monoid.PushoutI.lift
    (fun b => match b with
      | false => universalCoverPSL2R.subtype
      | true => (affineGroup Λ).subtype)
    translationHom
    (fun b => by
      cases b <;> (ext t x; rfl))

/-- Positive rational `2` in `ℚ_{>0}`. -/
def posRatTwo : PosRat := ⟨Units.mk0 (2 : ℚ) (by norm_num), mem_posRatSubgroup.mpr (by norm_num)⟩

/-- Positive rational `3` in `ℚ_{>0}`. -/
def posRatThree : PosRat := ⟨Units.mk0 (3 : ℚ) (by norm_num), mem_posRatSubgroup.mpr (by norm_num)⟩

/-- The Kitano–Mitsumatsu–Morita slope subgroup `Z_{(2,3)} = ⟨2, 3⟩ ≤ ℚ_{>0}`. -/
def kmmSubgroup : Subgroup PosRat :=
  Subgroup.closure {posRatTwo, posRatThree}

end MobiusLifts
