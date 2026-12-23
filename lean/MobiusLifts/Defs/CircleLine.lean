/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Core
public import MobiusLifts.Defs.DiskAut

@[expose] public section

open Complex Set

namespace MobiusLifts

namespace DiffOmegaPosR

@[simp] lemma coe_inv (f : DiffOmegaPosR) (x : ℝ) :
    ((f⁻¹ : DiffOmegaPosR) : ℝ → ℝ) x = f.toEquiv.symm x := rfl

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

namespace DiffOmegaPosCircle

@[simp] lemma coe_inv (f : DiffOmegaPosCircle) (v : Circle) :
    ((f⁻¹ : DiffOmegaPosCircle) : Circle → Circle) v = f.toEquiv.symm v := rfl

end DiffOmegaPosCircle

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

/-- Subgroup of translations `ℝ ≤ Diff^ω_+(ℝ)`. -/
noncomputable def translationGroup : Subgroup DiffOmegaPosR :=
  translationHom.range

end MobiusLifts
