/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Core

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace MobiusLifts

namespace DiskAut

/-- A disk automorphism is a rotation iff `M(0) = 0`, equivalently `M.shift = 0`. -/
def IsRotation (M : DiskAut) : Prop := M.shift = 0

/-- A connector is a disk automorphism moving `0` (`M(0) ≠ 0`, equivalently `M.shift ≠ 0`). -/
def IsConnector (M : DiskAut) : Prop := M.evalC 0 ≠ 0

/-- Reflection across `S¹`: `b* = 1 / conj b`. -/
noncomputable def reflect (b : ℂ) : ℂ := (conj b)⁻¹

/-- Action of `DiskAut` on `𝔻`. -/
noncomputable def evalDisc (M : DiskAut) (z : Complex.UnitDisc) : Complex.UnitDisc :=
  Complex.UnitDisc.mk (M.evalC z) (M.norm_evalC_lt_one z)

@[simp] lemma coe_evalDisc (M : DiskAut) (z : Complex.UnitDisc) :
    (M.evalDisc z : ℂ) = M.evalC z := rfl

@[simp] lemma coe_evalCircle (M : DiskAut) (v : Circle) :
    (M.evalCircle v : ℂ) = M.evalC v := rfl

lemma isConnector_iff_shift_ne_zero (M : DiskAut) : M.IsConnector ↔ M.shift ≠ 0 := by
  simp only [IsConnector, evalC_zero, ne_eq, mul_eq_zero, Circle.coe_ne_zero, false_or,
    Complex.UnitDisc.coe_eq_zero]

/-- Extensionality from action on `𝔻`. -/
lemma ext_of_evalDisc {M₁ M₂ : DiskAut}
    (h : ∀ z : Complex.UnitDisc, M₁.evalDisc z = M₂.evalDisc z) : M₁ = M₂ :=
  ext_of_evalC fun z => congrArg Subtype.val (h z)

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
