/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import MobiusLifts.Defs.PathDefs
public import MobiusLifts.Proofs.DiskEngines
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Section 4 (Lemma 4.1), Section 5.4 (One-Gap Example), and Section 6 (Shortest Arc)

Proves unconditionally from Lean's three standard foundations:
1. `prop_5_4_one_gap_example_proved`: for `z² = M(y²)` over `Q ∋ y` with `z ∉ Q`, any
   nontrivial `Q`-automorphism of `Q(z)` sends `z ↦ -z`.
2. `prop_6_shortest_arc_bounds_proved`: in a cycle of `n ≥ 2` gaps joined by connectors
   generating `F`, a shortest consecutive generating arc has length `1 ≤ m ≤ n - 1`.
3. `lemma_4_1_end_action_proved`: cyclic Kummer tower `Q = K_0 ≤ ... ≤ K_{r+1} = E`,
   last proper step via splitting-field Galoisness + Cauchy's theorem yielding a prime-order
   `σ₀ ∈ Aut_Q(E)`, last scalar junction `i`, optimal power `σ = σ₀^k` with
   `|sin(θ/2)| ≥ √3 / 2`, and realization of the fold chain tuple `vFold` in `Ω`.
-/

@[expose] public section

namespace MobiusLifts

open Complex Polynomial
open scoped ComplexConjugate

noncomputable section

/-- A field extension is torsion-free. Stated for two plain fields, because the instance search for
intermediate fields of intermediate fields is long. -/
lemma isTorsionFree_of_field (K E : Type*) [Field K] [Field E] [Algebra K E] :
    Module.IsTorsionFree K E := inferInstance

/-! ### Algebraic helpers for `DiskAut.evalField` and roots of unity -/

/-- `M.evalField` commutes with any `ℂ`-algebra homomorphism. -/
lemma DiskAut.map_evalField {Ω₁ Ω₂ : Type*} [Field Ω₁] [Field Ω₂]
    [Algebra ℂ Ω₁] [Algebra ℂ Ω₂] (φ : Ω₁ →ₐ[ℂ] Ω₂) (M : DiskAut) (z : Ω₁) :
    φ (M.evalField z) = M.evalField (φ z) := by
  unfold DiskAut.evalField
  simp only [map_div₀, map_mul, map_add, map_one, AlgHom.commutes]

/-- `M.evalField z ∈ K` whenever `z ∈ K` for any intermediate field `K` over `ℂ`. -/
lemma DiskAut.evalField_mem {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (K : IntermediateField ℂ Ω) (M : DiskAut) {z : Ω} (hz : z ∈ K) :
    M.evalField z ∈ K := by
  unfold DiskAut.evalField
  exact K.div_mem (K.mul_mem (K.algebraMap_mem _) (K.add_mem hz (K.algebraMap_mem _)))
    (K.add_mem K.one_mem (K.mul_mem (K.algebraMap_mem _) hz))

/-- Algebraic inversion `M⁻¹.evalField (M.evalField z) = z` whenever the denominator is nonzero. -/
lemma DiskAut.inv_evalField_evalField {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (M : DiskAut) {z : Ω}
    (hden : (1 : Ω) + algebraMap ℂ Ω (conj (M.shift : ℂ)) * z ≠ 0) :
    (1 : Ω) + algebraMap ℂ Ω (conj ((M⁻¹).shift : ℂ)) * M.evalField z ≠ 0 ∧
    M⁻¹.evalField (M.evalField z) = z := by
  have hcr : conj (M.rot : ℂ) = (M.rot : ℂ)⁻¹ := (Circle.coe_inv_eq_conj M.rot).symm
  have hrrC : (M.rot : ℂ)⁻¹ * (M.rot : ℂ) = 1 := inv_mul_cancel₀ M.rot.coe_ne_zero
  have hrr : algebraMap ℂ Ω (M.rot : ℂ)⁻¹ * algebraMap ℂ Ω (M.rot : ℂ) = 1 := by
    rw [← map_mul, hrrC, map_one]
  have hmsC : (1 - Complex.normSq (M.shift : ℂ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr M.shift.normSq_lt_one).ne'
  have hms : algebraMap ℂ Ω (1 - Complex.normSq (M.shift : ℂ) : ℂ) ≠ 0 :=
    (map_ne_zero (algebraMap ℂ Ω)).mpr hmsC
  have hnsq : algebraMap ℂ Ω (conj (M.shift : ℂ)) * algebraMap ℂ Ω (M.shift : ℂ) =
      algebraMap ℂ Ω (Complex.normSq (M.shift : ℂ) : ℂ) := by
    rw [← map_mul, ← Complex.normSq_eq_conj_mul_self]
  have hinv_shift : ((M⁻¹).shift : ℂ) = -((M.rot : ℂ) * (M.shift : ℂ)) := by
    change ((-(M.rot • M.shift) : Complex.UnitDisc) : ℂ) = _
    simp [Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_circle_smul]
  have hinv_rot : ((M⁻¹).rot : ℂ) = (M.rot : ℂ)⁻¹ := by
    change ((M.rot⁻¹ : Circle) : ℂ) = _; simp
  have hden2 : (1 : Ω) + algebraMap ℂ Ω (conj ((M⁻¹).shift : ℂ)) * M.evalField z =
      algebraMap ℂ Ω (1 - Complex.normSq (M.shift : ℂ) : ℂ) /
        (1 + algebraMap ℂ Ω (conj (M.shift : ℂ)) * z) := by
    unfold DiskAut.evalField
    rw [hinv_shift, map_neg, map_mul, hcr, map_neg, map_mul, mul_div_assoc', one_add_div hden]
    congr 1
    rw [map_sub, map_one, ← hnsq]
    linear_combination
      -(algebraMap ℂ Ω (M.shift : ℂ) * algebraMap ℂ Ω (conj (M.shift : ℂ)) +
        algebraMap ℂ Ω (conj (M.shift : ℂ)) * z) * hrr
  have hden2_ne : (1 : Ω) + algebraMap ℂ Ω (conj ((M⁻¹).shift : ℂ)) * M.evalField z ≠ 0 := by
    rw [hden2]; exact div_ne_zero hms hden
  refine ⟨hden2_ne, ?_⟩
  have hnum2 : M.evalField z + algebraMap ℂ Ω ((M⁻¹).shift : ℂ) =
      algebraMap ℂ Ω (M.rot : ℂ) * algebraMap ℂ Ω (1 - Complex.normSq (M.shift : ℂ) : ℂ) * z /
        (1 + algebraMap ℂ Ω (conj (M.shift : ℂ)) * z) := by
    unfold DiskAut.evalField
    rw [hinv_shift, map_neg, map_mul, div_add' _ _ _ hden]
    congr 1
    rw [map_sub, map_one, ← hnsq]
    ring
  change algebraMap ℂ Ω ((M⁻¹).rot : ℂ) * (M.evalField z + algebraMap ℂ Ω ((M⁻¹).shift : ℂ)) /
      (1 + algebraMap ℂ Ω (conj ((M⁻¹).shift : ℂ)) * M.evalField z) = z
  rw [hinv_rot, hnum2, hden2, ← mul_div_assoc, div_div_div_cancel_right₀ hden]
  calc algebraMap ℂ Ω (M.rot : ℂ)⁻¹ *
        (algebraMap ℂ Ω (M.rot : ℂ) * algebraMap ℂ Ω (1 - Complex.normSq (M.shift : ℂ) : ℂ) * z) /
        algebraMap ℂ Ω (1 - Complex.normSq (M.shift : ℂ) : ℂ)
      = (algebraMap ℂ Ω (M.rot : ℂ)⁻¹ * algebraMap ℂ Ω (M.rot : ℂ)) *
          (algebraMap ℂ Ω (1 - Complex.normSq (M.shift : ℂ) : ℂ) * z) /
          algebraMap ℂ Ω (1 - Complex.normSq (M.shift : ℂ) : ℂ) := by ring
    _ = z := by rw [hrr, one_mul, mul_div_cancel_left₀ _ hms]

/-- Algebraic composition `(M₂ * M₁).evalField z = M₂.evalField (M₁.evalField z)`
whenever all denominators are nonzero. -/
lemma DiskAut.mul_evalField {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (M₂ M₁ : DiskAut) {z : Ω}
    (hd1 : (1 : Ω) + algebraMap ℂ Ω (conj (M₁.shift : ℂ)) * z ≠ 0)
    (_hd2 : (1 : Ω) + algebraMap ℂ Ω (conj (M₂.shift : ℂ)) * M₁.evalField z ≠ 0) :
    (M₂ * M₁).evalField z = M₂.evalField (M₁.evalField z) := by
  have hd12C : 1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ) ≠ 0 := by
    have h := DiskAut.denom_ne_zero_of_norm_le_one M₂.shift (z := (M₁.rot : ℂ) * (M₁.shift : ℂ)) (by
      rw [norm_mul, Circle.norm_coe, one_mul]; exact le_of_lt M₁.shift.norm_lt_one)
    simpa [mul_assoc] using h
  have hn12C : (M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ) ≠ 0 := by
    intro h
    have hnorm := DiskAut.mul_rot_norm_eq_one M₂ M₁
    rw [h, zero_div, norm_zero] at hnorm
    norm_num at hnorm
  have hrrC : conj (M₁.rot : ℂ) * (M₁.rot : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  have hconj_n : conj ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) =
      conj (M₁.rot : ℂ) * (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) := by
    simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination (M₁.shift : ℂ) * conj (M₂.shift : ℂ) * hrrC.symm
  have hconj_num : conj ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) =
      conj (M₁.rot : ℂ) * (conj (M₁.shift : ℂ) + (M₁.rot : ℂ) * conj (M₂.shift : ℂ)) := by
    simp only [map_add, map_mul]
    linear_combination conj (M₂.shift : ℂ) * hrrC.symm
  have hcrC : conj (M₁.rot : ℂ) ≠ 0 := by simp [Circle.coe_ne_zero]
  have hd12 : algebraMap ℂ Ω (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap ℂ Ω)).mpr hd12C
  have hn12 : algebraMap ℂ Ω ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap ℂ Ω)).mpr hn12C
  have hcr : algebraMap ℂ Ω (conj (M₁.rot : ℂ)) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap ℂ Ω)).mpr hcrC
  -- Use the same numerator/denominator simplification as DiskAut.mul_evalC:
  set a1 : Ω := algebraMap ℂ Ω (M₁.shift : ℂ)
  set a1b : Ω := algebraMap ℂ Ω (conj (M₁.shift : ℂ))
  set r1 : Ω := algebraMap ℂ Ω (M₁.rot : ℂ)
  set a2 : Ω := algebraMap ℂ Ω (M₂.shift : ℂ)
  set a2b : Ω := algebraMap ℂ Ω (conj (M₂.shift : ℂ))
  set r2 : Ω := algebraMap ℂ Ω (M₂.rot : ℂ)
  have hN12 : algebraMap ℂ Ω ((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) =
      r1 + a2 * a1b := by simp [r1, a2, a1b]
  have hD12 : algebraMap ℂ Ω (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)) =
      1 + a2b * r1 * a1 := by simp [a2b, r1, a1]
  have hP12 : algebraMap ℂ Ω ((M₁.rot : ℂ) * (M₁.shift : ℂ) + (M₂.shift : ℂ)) =
      r1 * a1 + a2 := by simp [r1, a1, a2]
  have hQ12 : algebraMap ℂ Ω (conj (M₁.shift : ℂ) + (M₁.rot : ℂ) * conj (M₂.shift : ℂ)) =
      a1b + r1 * a2b := by simp [a1b, r1, a2b]
  have hrhs_num : M₁.evalField z + a2 = ((r1 + a2 * a1b) * z + (r1 * a1 + a2)) / (1 + a1b * z) := by
    unfold DiskAut.evalField
    change r1 * (z + a1) / (1 + a1b * z) + a2 = _
    rw [div_add' _ _ _ hd1]
    congr 1; ring
  have hrhs_den : 1 + a2b * M₁.evalField z =
      ((1 + a2b * r1 * a1) + (a1b + r1 * a2b) * z) / (1 + a1b * z) := by
    unfold DiskAut.evalField
    change 1 + a2b * (r1 * (z + a1) / (1 + a1b * z)) = _
    rw [mul_div_assoc', one_add_div hd1]
    congr 1; ring
  have hmul_rot : algebraMap ℂ Ω (((M₂ * M₁).rot : Circle) : ℂ) =
      r2 * ((r1 + a2 * a1b) / (1 + a2b * r1 * a1)) := by
    change algebraMap ℂ Ω ((M₂.rot : ℂ) *
      (((M₁.rot : ℂ) + (M₂.shift : ℂ) * conj (M₁.shift : ℂ)) /
        (1 + conj (M₂.shift : ℂ) * (M₁.rot : ℂ) * (M₁.shift : ℂ)))) = _
    simp only [map_mul, map_div₀, hN12, hD12, r2]
  have hmul_shift : algebraMap ℂ Ω (((M₂ * M₁).shift : Complex.UnitDisc) : ℂ) =
      (r1 * a1 + a2) / (r1 + a2 * a1b) := by
    change algebraMap ℂ Ω ((M₂.mul M₁).shift : ℂ) = _
    simp only [DiskAut.mul, Complex.UnitDisc.coe_mk, map_div₀, hP12, hN12]
  have hmul_shift_conj : algebraMap ℂ Ω (conj (((M₂ * M₁).shift : Complex.UnitDisc) : ℂ)) =
      (a1b + r1 * a2b) / (1 + a2b * r1 * a1) := by
    change algebraMap ℂ Ω (conj ((M₂.mul M₁).shift : ℂ)) = _
    simp only [DiskAut.mul, Complex.UnitDisc.coe_mk, map_div₀, hconj_n, hconj_num, map_mul,
      hD12, hQ12]
    rw [mul_div_mul_left _ _ hcr]
  have hn12' : r1 + a2 * a1b ≠ 0 := hN12 ▸ hn12
  have hd12' : 1 + a2b * r1 * a1 ≠ 0 := hD12 ▸ hd12
  have hlhs_num : algebraMap ℂ Ω (((M₂ * M₁).rot : Circle) : ℂ) *
        (z + algebraMap ℂ Ω (((M₂ * M₁).shift : Complex.UnitDisc) : ℂ)) =
      r2 * ((r1 + a2 * a1b) * z + (r1 * a1 + a2)) / (1 + a2b * r1 * a1) := by
    rw [hmul_rot, hmul_shift, add_div' _ _ _ hn12']
    have hmid : ((r1 + a2 * a1b) / (1 + a2b * r1 * a1)) *
        ((z * (r1 + a2 * a1b) + (r1 * a1 + a2)) / (r1 + a2 * a1b)) =
        ((r1 + a2 * a1b) * z + (r1 * a1 + a2)) / (1 + a2b * r1 * a1) := by
      field_simp [hn12', hd12']
    rw [mul_assoc, hmid, ← mul_div_assoc]
  have hlhs_den : 1 + algebraMap ℂ Ω (conj (((M₂ * M₁).shift : Complex.UnitDisc) : ℂ)) * z =
      ((1 + a2b * r1 * a1) + (a1b + r1 * a2b) * z) / (1 + a2b * r1 * a1) := by
    rw [hmul_shift_conj, div_mul_eq_mul_div, one_add_div hd12']
  calc (M₂ * M₁).evalField z
      = algebraMap ℂ Ω (((M₂ * M₁).rot : Circle) : ℂ) *
          (z + algebraMap ℂ Ω (((M₂ * M₁).shift : Complex.UnitDisc) : ℂ)) /
        (1 + algebraMap ℂ Ω (conj (((M₂ * M₁).shift : Complex.UnitDisc) : ℂ)) * z) := rfl
    _ = (r2 * ((r1 + a2 * a1b) * z + (r1 * a1 + a2))) /
        ((1 + a2b * r1 * a1) + (a1b + r1 * a2b) * z) := by
        rw [hlhs_num, hlhs_den, div_div_div_cancel_right₀ hd12']
    _ = M₂.evalField (M₁.evalField z) := by
        change _ = r2 * (M₁.evalField z + a2) / (1 + a2b * M₁.evalField z)
        rw [hrhs_num, hrhs_den, ← mul_div_assoc, div_div_div_cancel_right₀ hd1]

/-- Any `n`-th root of unity in a `ℂ`-field comes from `Circle`. -/
lemma eq_algebraMap_root_of_unity {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {u : Ω} {n : ℕ} (hn : 0 < n) (hu : u ^ n = 1) :
    ∃ ζ : Circle, ζ ^ n = 1 ∧ u = algebraMap ℂ Ω (ζ : ℂ) := by
  classical
  let roots : Finset Ω :=
    (Finset.univ : Finset (Fin n)).image
      (fun k => algebraMap ℂ Ω ((Circle.exp (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) : Circle) : ℂ))
  have hinj : Function.Injective
      (fun k : Fin n => algebraMap ℂ Ω ((Circle.exp (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) : Circle) : ℂ)) := by
    intro k₁ k₂ h
    have hC := (algebraMap ℂ Ω).injective h
    simp only [Circle.coe_exp] at hC
    rw [Complex.exp_eq_exp_iff_exists_int] at hC
    rcases hC with ⟨m, hm⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hR : 2 * Real.pi * (k₁.1 : ℝ) / (n : ℝ) =
        2 * Real.pi * (k₂.1 : ℝ) / (n : ℝ) + m * (2 * Real.pi) := by
      have hmul : ((2 * Real.pi * (k₁.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (k₂.1 : ℝ) / (n : ℝ) + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        simpa [add_mul, mul_assoc] using hm
      exact Complex.ofReal_injective (mul_right_cancel₀ hI hmul)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff : (k₁.1 : ℝ) - (k₂.1 : ℝ) = (m : ℝ) * (n : ℝ) := by
      have h1 : (2 * Real.pi) * (((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
        have : 2 * Real.pi * (k₁.1 : ℝ) / (n : ℝ) - 2 * Real.pi * (k₂.1 : ℝ) / (n : ℝ) =
            (2 * Real.pi) * (((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ)) := by ring
        linarith
      have h2 : ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ) = (m : ℝ) :=
        mul_left_cancel₀ h2pi h1
      exact (div_eq_iff hnR).mp h2
    have hdiffZ : (k₁.1 : ℤ) - (k₂.1 : ℤ) = m * (n : ℤ) := by exact_mod_cast hdiff
    have hm0 : m = 0 := by nlinarith [k₁.2, k₂.2]
    rw [hm0, zero_mul] at hdiffZ
    exact Fin.ext (by omega)
  have hcard : roots.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let P : Polynomial Ω := Polynomial.X ^ n - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial Ω => p.eval 0) h0
    simp [P, zero_pow (by omega : n ≠ 0)] at this
  have hP_deg : P.natDegree = n := by
    dsimp only [P]
    have hlt : (1 : Polynomial Ω).natDegree < (Polynomial.X ^ n : Polynomial Ω).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hroots_sub : roots ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← map_pow, Circle.coe_exp, ← Complex.exp_nat_mul]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (n : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
      have hR : (n : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) = (k.1 : ℝ) * (2 * Real.pi) := by
        field_simp [hnR]
      calc (n : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
          = (((n : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
        _ = (((k.1 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hR]
        _ = (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hmul, Complex.exp_nat_mul_two_pi_mul_I, map_one, sub_self]
  have htoFinset_le : P.roots.toFinset.card ≤ n := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = n := hP_deg
  have heq_sets : roots = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hroots_sub (by omega)
  have hu_mem : u ∈ roots := by
    rw [heq_sets, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [P, hu]
  rcases Finset.mem_image.mp hu_mem with ⟨k, _, hk⟩
  refine ⟨Circle.exp (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)), ?_, hk.symm⟩
  apply Circle.coe_injective
  rw [Circle.coe_pow, Circle.coe_one, Circle.coe_exp, ← Complex.exp_nat_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
    have hR : (n : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) = (k.1 : ℝ) * (2 * Real.pi) := by
      field_simp [hnR]
    calc (n : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
        = (((n : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
      _ = (((k.1 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hR]
      _ = (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [hmul, Complex.exp_nat_mul_two_pi_mul_I]

/-- Transcendence propagates along every step of a `ChainWord.IsChainTuple`. -/
lemma ChainWord.IsChainTuple.transcendental_all {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {w : ChainWord} {v : Fin (w.len + 1) → Ω} (hv : w.IsChainTuple v) :
    ∀ j : Fin (w.len + 1), Transcendental ℂ (v j) := by
  intro j
  rcases j with ⟨k, hk⟩
  induction k with
  | zero => exact hv.1
  | succ k ih =>
    have hk_lt : k < w.len := by omega
    have hprev : Transcendental ℂ (v ⟨k, by omega⟩) := ih (by omega)
    have hstep := hv.2 ⟨k, hk_lt⟩
    -- If v (k+1) were algebraic, then v (k+1)^m is algebraic, hence M⁻¹(v (k+1)^m) = v k ^ m
    -- is algebraic, hence v k is algebraic, contradicting hprev!
    intro halg
    apply hprev
    have hm : 0 < (w.levels ⟨k, hk_lt⟩ : ℕ) := (w.levels ⟨k, hk_lt⟩).pos
    have hpow_alg : IsAlgebraic ℂ ((v ⟨k + 1, hk⟩) ^ (w.levels ⟨k, hk_lt⟩ : ℕ)) :=
      halg.pow (w.levels ⟨k, hk_lt⟩ : ℕ)
    have hinv := DiskAut.inv_evalField_evalField (w.maps ⟨k, hk_lt⟩) hstep.1
    have hvkm : (v ⟨k, by omega⟩) ^ (w.levels ⟨k, hk_lt⟩ : ℕ) =
        (w.maps ⟨k, hk_lt⟩)⁻¹.evalField ((v ⟨k + 1, hk⟩) ^ (w.levels ⟨k, hk_lt⟩ : ℕ)) := by
      have h2 : (v ⟨k + 1, hk⟩) ^ (w.levels ⟨k, hk_lt⟩ : ℕ) =
          (w.maps ⟨k, hk_lt⟩).evalField ((v ⟨k, by omega⟩) ^ (w.levels ⟨k, hk_lt⟩ : ℕ)) := hstep.2
      rw [h2]
      exact hinv.2.symm
    have hvk_pow_alg : IsAlgebraic ℂ ((v ⟨k, by omega⟩) ^ (w.levels ⟨k, hk_lt⟩ : ℕ)) := by
      rw [hvkm]
      unfold DiskAut.evalField
      rw [div_eq_mul_inv]
      exact ((isAlgebraic_algebraMap _).mul (hpow_alg.add (isAlgebraic_algebraMap _))).mul
        ((isAlgebraic_one (R := ℂ)).add ((isAlgebraic_algebraMap _).mul hpow_alg)).inv
    rcases hvk_pow_alg with ⟨p, hp0, hp⟩
    refine ⟨p.comp (Polynomial.X ^ (w.levels ⟨k, hk_lt⟩ : ℕ)), ?_, ?_⟩
    · intro hcomp0
      rcases Polynomial.comp_eq_zero_iff.mp hcomp0 with rfl | ⟨_, hC⟩
      · exact hp0 rfl
      · have hd := congrArg Polynomial.natDegree hC
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hd
        omega
    · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
      exact hp

/-! ### Section 5.4: One-gap example -/

/-- Proved `prop_5_4_one_gap_example`. -/
theorem prop_5_4_one_gap_example_proved
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (Q : IntermediateField ℂ Ω) (M : DiskAut) (y z : Ω)
    (hy : y ∈ Q) (_hz_not : z ∉ Q) (hz2 : z ^ 2 = M.evalField (y ^ 2))
    (_hden : 1 + algebraMap ℂ Ω (conj (M.shift : ℂ)) * y ^ 2 ≠ 0) :
    ∀ σ : IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {z}) ≃ₐ[ℂ]
          IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {z}),
      (∀ q : IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {z}), (q : Ω) ∈ Q → σ q = q) →
      (σ ⟨z, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩ : Ω) ≠ z →
      (σ ⟨z, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩ : Ω) = -z := by
  intro σ hfix hne
  let E := IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {z})
  let zE : E := ⟨z, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩
  have hz2_mem : (zE ^ 2 : Ω) ∈ Q := by
    change z ^ 2 ∈ Q
    rw [hz2]
    exact DiskAut.evalField_mem Q M (pow_mem hy 2)
  have hfix2 : σ (zE ^ 2) = zE ^ 2 := hfix (zE ^ 2) hz2_mem
  have hsq : ((σ zE : E) : Ω) ^ 2 = z ^ 2 := by
    have := congrArg (fun x : E => (x : Ω)) hfix2
    simpa [map_pow] using this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact absurd heq hne
  · exact hneg

/-! ### Section 6: Shortest generating arc bounds -/

/-- Proved `prop_6_shortest_arc_bounds`. -/
theorem prop_6_shortest_arc_bounds_proved
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (n : ℕ) (hn : 2 ≤ n)
    (F : IntermediateField ℂ Ω)
    (ell r : Fin n → F)
    (J : Fin n → DiskAut)
    (hconn : ∀ k : Fin n, (ell ⟨(k.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by norm_num) hn)⟩ : Ω) =
      (J k).evalField (r k : Ω))
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (fun k : Fin n => (ell k : Ω)) ∪ Set.range (fun k : Fin n => (r k : Ω))) = F) :
    ∃ (start m : ℕ), 1 ≤ m ∧ m ≤ n - 1 ∧
      IntermediateField.adjoin ℂ
        ({ x : Ω | ∃ j : Fin m,
          x = (ell ⟨(start + j.1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by norm_num) hn)⟩ : Ω) ∨
          x = (r ⟨(start + j.1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by norm_num) hn)⟩ : Ω) }) = F ∧
      ∀ (start' m' : ℕ), 1 ≤ m' → m' < m →
        IntermediateField.adjoin ℂ
          ({ x : Ω | ∃ j : Fin m',
            x = (ell ⟨(start' + j.1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by norm_num) hn)⟩ : Ω) ∨
            x = (r ⟨(start' + j.1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by norm_num) hn)⟩ : Ω) }) ≠ F := by
  have hn_pos : 0 < n := by omega
  let arcField : ℕ → ℕ → IntermediateField ℂ Ω := fun start m =>
    IntermediateField.adjoin ℂ
      ({ x : Ω | ∃ j : Fin m,
        x = (ell ⟨(start + j.1) % n, Nat.mod_lt _ hn_pos⟩ : Ω) ∨
        x = (r ⟨(start + j.1) % n, Nat.mod_lt _ hn_pos⟩ : Ω) })
  -- Step 1: arc of length n - 1 starting at 0 already generates F!
  have hfull : arcField 0 (n - 1) = F := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨j, rfl | rfl⟩
      · exact (ell _).2
      · exact (r _).2
    · rw [← hgen, IntermediateField.adjoin_le_iff]
      rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · by_cases hk : k.1 < n - 1
        · apply IntermediateField.subset_adjoin
          refine ⟨⟨k.1, hk⟩, Or.inl ?_⟩
          congr 2; ext; simp [Nat.mod_eq_of_lt k.2]
        · have hk_val : k.1 = n - 1 := by omega
          have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext hk_val
          rw [hk_eq]
          dsimp only
          have hprev := hconn ⟨n - 2, by omega⟩
          have hmod : (n - 2 + 1) % n = n - 1 := by
            rw [show n - 2 + 1 = n - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          have hidx : (⟨(n - 2 + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext hmod
          rw [hidx] at hprev
          rw [hprev]
          apply DiskAut.evalField_mem
          apply IntermediateField.subset_adjoin
          refine ⟨⟨n - 2, by omega⟩, Or.inr ?_⟩
          congr 2; ext; simp [Nat.mod_eq_of_lt (by omega : n - 2 < n)]
      · by_cases hk : k.1 < n - 1
        · apply IntermediateField.subset_adjoin
          refine ⟨⟨k.1, hk⟩, Or.inr ?_⟩
          congr 2; ext; simp [Nat.mod_eq_of_lt k.2]
        · have hk_val : k.1 = n - 1 := by omega
          have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext hk_val
          rw [hk_eq]
          dsimp only
          have hnext := hconn ⟨n - 1, by omega⟩
          have hmod : (n - 1 + 1) % n = 0 := by
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          have hidx : (⟨(n - 1 + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨0, hn_pos⟩ :=
            Fin.ext hmod
          rw [hidx] at hnext
          by_cases hden : (1 : Ω) + algebraMap ℂ Ω (conj ((J ⟨n - 1, by omega⟩).shift : ℂ)) *
              (r ⟨n - 1, by omega⟩ : Ω) = 0
          · -- Pole case: r(n-1) = -1 / conj(shift) ∈ ℂ ≤ arcField!
            have hsc_ne : algebraMap ℂ Ω (conj ((J ⟨n - 1, by omega⟩).shift : ℂ)) ≠ 0 := by
              intro h0
              rw [h0, zero_mul, add_zero] at hden
              exact one_ne_zero hden
            have hr_eq : (r ⟨n - 1, by omega⟩ : Ω) =
                algebraMap ℂ Ω (-(conj ((J ⟨n - 1, by omega⟩).shift : ℂ))⁻¹) := by
              apply mul_left_cancel₀ hsc_ne
              rw [map_neg, map_inv₀, mul_neg, mul_inv_cancel₀ hsc_ne]
              linear_combination hden
            rw [hr_eq]
            exact IntermediateField.algebraMap_mem _ _
          · have hinv := (DiskAut.inv_evalField_evalField (J ⟨n - 1, by omega⟩) hden).2
            rw [← hnext] at hinv
            rw [← hinv]
            apply DiskAut.evalField_mem
            apply IntermediateField.subset_adjoin
            refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
            congr 2
  -- Step 2: Take the least m ≥ 1 such that some start gives arcField start m = F:
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ start : ℕ, arcField start m = F :=
    ⟨n - 1, by omega, 0, hfull⟩
  let m := Nat.find hex
  have hm_spec : 1 ≤ m ∧ ∃ start : ℕ, arcField start m = F := Nat.find_spec hex
  have hm_le : m ≤ n - 1 := Nat.find_min' hex ⟨by omega, 0, hfull⟩
  rcases hm_spec.2 with ⟨start, hstart⟩
  refine ⟨start, m, hm_spec.1, hm_le, hstart, fun start' m' hm'1 hm'lt heq => ?_⟩
  exact Nat.find_min hex hm'lt ⟨hm'1, start', heq⟩

/-! ### Section 4: Lemma 4.1 (End action via Kummer tower + Galois/Cauchy + fold realization) -/

/-- For a proper radical extension `E = K(α)` with `α^d ∈ K`, `d ≥ 1`, and `ℂ ≤ K`,
there exists a `ℂ`-automorphism `σ₀` of `E` fixing `K` of prime order `p`. -/
private lemma exists_prime_order_aut_of_radical_extension
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (K E : IntermediateField ℂ Ω) (hKE : K ≤ E) (hprop : K ≠ E)
    (α : E) (d : ℕ) (hd : 0 < d)
    (hpow : (α : Ω) ^ d ∈ K)
    (hgen : ∀ x : Ω, x ∈ E ↔ x ∈ IntermediateField.adjoin ℂ ((K : Set Ω) ∪ {(α : Ω)})) :
    ∃ (p : ℕ) (σ₀ : E ≃ₐ[ℂ] E),
      Nat.Prime p ∧ (∀ q : E, (q : Ω) ∈ K → σ₀ q = q) ∧
      σ₀ ≠ 1 ∧ σ₀ ^ p = 1 := by
  -- View K as an IntermediateField ℂ E:
  let KE : IntermediateField ℂ E :=
    { carrier := { x : E | (x : Ω) ∈ K }
      mul_mem' := fun ha hb => K.mul_mem ha hb
      one_mem' := K.one_mem
      add_mem' := fun ha hb => K.add_mem ha hb
      zero_mem' := K.zero_mem
      inv_mem' := fun _ ha => K.inv_mem ha
      algebraMap_mem' := fun c => K.algebraMap_mem c }
  have hα_not_KE : α ∉ KE := by
    intro hmem
    apply hprop
    apply le_antisymm hKE
    intro x hx
    have hmem' := (hgen x).mp hx
    have hle : IntermediateField.adjoin ℂ ((K : Set Ω) ∪ {(α : Ω)}) ≤ K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y (hy | rfl)
      · exact hy
      · exact hmem
    exact hle hmem'
  have hα_ne0 : α ≠ 0 := fun h0 => hα_not_KE (by rw [h0]; exact KE.zero_mem)
  let c : KE := ⟨α ^ d, by
    change ((α ^ d : E) : Ω) ∈ K
    rw [SubmonoidClass.coe_pow]
    exact hpow⟩
  let P : Polynomial KE := Polynomial.X ^ d - Polynomial.C c
  -- Show P splits in E and E is a splitting field of P over KE:
  have hP_map : P.map (algebraMap KE E) = Polynomial.X ^ d - Polynomial.C (α ^ d) := by
    dsimp only [P]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hP_map_ne : P.map (algebraMap KE E) ≠ 0 := by
    rw [hP_map]
    intro h0
    have := congrArg (fun f : Polynomial E => f.eval 0) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, zero_pow (by omega : d ≠ 0), zero_sub, neg_eq_zero] at this
    exact pow_ne_zero d hα_ne0 this
  have hP_map_deg : (P.map (algebraMap KE E)).natDegree = d := by
    rw [hP_map]
    have hlt : (Polynomial.C (α ^ d)).natDegree < (Polynomial.X ^ d : Polynomial E).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  -- Construct d distinct roots ζ^k * α in E:
  let rootFn : Fin d → E := fun k =>
    algebraMap ℂ E ((Circle.exp (2 * Real.pi * (k.1 : ℝ) / (d : ℝ)) : Circle) : ℂ) * α
  have hroot_inj : Function.Injective rootFn := by
    intro k₁ k₂ h
    have hmul : algebraMap ℂ E ((Circle.exp (2 * Real.pi * (k₁.1 : ℝ) / (d : ℝ)) : Circle) : ℂ) =
        algebraMap ℂ E ((Circle.exp (2 * Real.pi * (k₂.1 : ℝ) / (d : ℝ)) : Circle) : ℂ) :=
      mul_right_cancel₀ hα_ne0 h
    have hC := (algebraMap ℂ E).injective hmul
    simp only [Circle.coe_exp] at hC
    rw [Complex.exp_eq_exp_iff_exists_int] at hC
    rcases hC with ⟨m, hm⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hR : 2 * Real.pi * (k₁.1 : ℝ) / (d : ℝ) =
        2 * Real.pi * (k₂.1 : ℝ) / (d : ℝ) + m * (2 * Real.pi) := by
      have h1 : ((2 * Real.pi * (k₁.1 : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (k₂.1 : ℝ) / (d : ℝ) + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        simpa [add_mul, mul_assoc] using hm
      exact Complex.ofReal_injective (mul_right_cancel₀ hI h1)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff : (k₁.1 : ℝ) - (k₂.1 : ℝ) = (m : ℝ) * (d : ℝ) := by
      have h1 : (2 * Real.pi) * (((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (d : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
        have : 2 * Real.pi * (k₁.1 : ℝ) / (d : ℝ) - 2 * Real.pi * (k₂.1 : ℝ) / (d : ℝ) =
            (2 * Real.pi) * (((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (d : ℝ)) := by ring
        linarith
      have h2 : ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (d : ℝ) = (m : ℝ) :=
        mul_left_cancel₀ h2pi h1
      exact (div_eq_iff hdR).mp h2
    have hdiffZ : (k₁.1 : ℤ) - (k₂.1 : ℤ) = m * (d : ℤ) := by exact_mod_cast hdiff
    have hm0 : m = 0 := by nlinarith [k₁.2, k₂.2]
    rw [hm0, zero_mul] at hdiffZ
    exact Fin.ext (by omega)
  have hroot_mem : ∀ k : Fin d, rootFn k ∈ (P.map (algebraMap KE E)).roots := by
    intro k
    rw [Polynomial.mem_roots hP_map_ne, Polynomial.IsRoot.def, hP_map]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      rootFn, mul_pow]
    have h1 : (algebraMap ℂ E ((Circle.exp (2 * Real.pi * (k.1 : ℝ) / (d : ℝ)) : Circle) : ℂ)) ^ d = 1 := by
      rw [← map_pow, Circle.coe_exp, ← Complex.exp_nat_mul]
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : (d : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
          (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
        have hR : (d : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (d : ℝ)) = (k.1 : ℝ) * (2 * Real.pi) := by
          field_simp [hdR]
        calc (d : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)
            = (((d : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
          _ = (((k.1 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hR]
          _ = (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hmul, Complex.exp_nat_mul_two_pi_mul_I, map_one]
    rw [h1, one_mul, sub_self]
  have hsplits : (P.map (algebraMap KE E)).Splits := by
    classical
    rw [Polynomial.splits_iff_card_roots]
    have hle : (P.map (algebraMap KE E)).roots.card ≤ d := by
      simpa [hP_map_deg] using Polynomial.card_roots' (P.map (algebraMap KE E))
    have hge : d ≤ (P.map (algebraMap KE E)).roots.card := by
      have hsub : (Finset.univ.image rootFn) ⊆ (P.map (algebraMap KE E)).roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact Multiset.mem_toFinset.mpr (hroot_mem k)
      calc d = (Finset.univ.image rootFn).card := by
              rw [Finset.card_image_of_injective _ hroot_inj, Finset.card_fin]
        _ ≤ (P.map (algebraMap KE E)).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (P.map (algebraMap KE E)).roots.card := Multiset.toFinset_card_le _
    omega
  have hadjoin_top : Algebra.adjoin KE (P.rootSet E) = ⊤ := by
    have : Module.IsTorsionFree KE E := isTorsionFree_of_field KE E
    rw [eq_top_iff]
    intro x _
    have hα_root : α ∈ P.rootSet E := by
      rw [Polynomial.mem_rootSet_of_ne (by
        intro h0; apply hP_map_ne; rw [h0, Polynomial.map_zero])]
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP_map]
    -- Show α is integral over KE, so Algebra.adjoin KE {α} is a field containing KE and α,
    -- hence contains all of E!
    have hα_int : IsIntegral KE α := by
      refine ⟨P, ?_, ?_⟩
      · dsimp only [P]
        have hlt : (Polynomial.C c).degree < (Polynomial.X ^ d : Polynomial KE).degree := by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hd)
        exact (Polynomial.monic_X_pow d).sub_of_left hlt
      · simp [Polynomial.eval₂_eq_eval_map, hP_map]
    have hsub_adjoin : Algebra.adjoin KE ({α} : Set E) ≤ Algebra.adjoin KE (P.rootSet E) :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_root)
    apply hsub_adjoin
    have hIF_eq : (IntermediateField.adjoin KE ({α} : Set E)).toSubalgebra =
        Algebra.adjoin KE ({α} : Set E) :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic
    rw [← hIF_eq]
    change x ∈ IntermediateField.adjoin KE ({α} : Set E)
    -- Use hgen on x.val ∈ Ω:
    let T : IntermediateField ℂ Ω :=
      { carrier := { z : Ω | ∃ y : E, (y : Ω) = z ∧ y ∈ IntermediateField.adjoin KE ({α} : Set E) }
        mul_mem' := by rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩; exact ⟨a * b, rfl, mul_mem ha hb⟩
        one_mem' := ⟨1, rfl, one_mem _⟩
        add_mem' := by rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩; exact ⟨a + b, rfl, add_mem ha hb⟩
        zero_mem' := ⟨0, rfl, zero_mem _⟩
        inv_mem' := by rintro _ ⟨a, rfl, ha⟩; exact ⟨a⁻¹, rfl, inv_mem ha⟩
        algebraMap_mem' := fun z => ⟨algebraMap ℂ E z, rfl, by
          have : algebraMap ℂ E z = algebraMap KE E (algebraMap ℂ KE z) := rfl
          rw [this]; exact IntermediateField.algebraMap_mem _ _⟩ }
    have hE_le_T : E ≤ T := by
      intro z hz
      have hz' := (hgen z).mp hz
      have hle : IntermediateField.adjoin ℂ ((K : Set Ω) ∪ {(α : Ω)}) ≤ T := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y (hyK | hyα)
        · let yKE : KE := ⟨⟨y, hKE hyK⟩, hyK⟩
          exact ⟨⟨y, hKE hyK⟩, rfl, IntermediateField.algebraMap_mem _ yKE⟩
        · rw [Set.mem_singleton_iff.mp hyα]
          exact ⟨α, rfl, IntermediateField.subset_adjoin KE {α} rfl⟩
      exact hle hz'
    rcases hE_le_T x.2 with ⟨y, hy_eq, hy_mem⟩
    have hxy : x = y := Subtype.ext hy_eq.symm
    rwa [hxy]
  have hSF : Polynomial.IsSplittingField KE E P := ⟨hsplits, hadjoin_top⟩
  have hFD : FiniteDimensional KE E := Polynomial.IsSplittingField.finiteDimensional E P
  have hNorm : Normal KE E := Normal.of_isSplittingField P
  have hChar0 : CharZero KE := charZero_of_injective_algebraMap (algebraMap ℂ KE).injective
  have hGal : IsGalois KE E := IsGalois.mk
  have hfin_gt : 1 < Module.finrank KE E := by
    by_contra hle
    have hpos : 0 < Module.finrank KE E := Module.finrank_pos
    have h1 : Module.finrank KE E = 1 := by omega
    -- If finrank KE E = 1, then every element of E is a KE-multiple of 1, hence in KE!
    have hspan : Submodule.span KE ({(1 : E)} : Set E) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0), h1]
    have hmem : α ∈ Submodule.span KE ({(1 : E)} : Set E) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨k, hk⟩
    apply hα_not_KE
    have : α = (k : E) := by simpa [Algebra.smul_def] using hk.symm
    rw [this]
    exact k.2
  have hcard_eq : Nat.card (E ≃ₐ[KE] E) = Module.finrank KE E := IsGalois.card_aut_eq_finrank KE E
  have hcard_gt : 1 < Nat.card (E ≃ₐ[KE] E) := by omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card (E ≃ₐ[KE] E) ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σK, hσK_ord⟩ := exists_prime_orderOf_dvd_card' p hdvd
  -- Forget KE-linearity down to ℂ-linearity:
  let σ₀ : E ≃ₐ[ℂ] E :=
    { toFun := σK
      invFun := σK.symm
      left_inv := σK.left_inv
      right_inv := σK.right_inv
      map_mul' := σK.map_mul'
      map_add' := σK.map_add'
      commutes' := fun c => σK.commutes (algebraMap ℂ KE c) }
  have hσ₀_pow : ∀ (k : ℕ) (x : E), (σ₀ ^ k) x = (σK ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change σ₀ ((σ₀ ^ k) x) = σK ((σK ^ k) x)
      rw [ih x]; rfl
  refine ⟨p, σ₀, hp, ?_, ?_, ?_⟩
  · intro q hq
    exact σK.commutes ⟨q, hq⟩
  · intro h1
    have hσK1 : σK = 1 := AlgEquiv.ext fun x => congrArg (fun f : E ≃ₐ[ℂ] E => f x) h1
    rw [hσK1, orderOf_one] at hσK_ord
    exact hp.ne_one hσK_ord.symm
  · apply AlgEquiv.ext
    intro x
    rw [hσ₀_pow p x, ← hσK_ord, pow_orderOf_eq_one]
    rfl

/-- Tower of intermediate fields `Q(u_0, ..., u_{k-1})` inside `Ω`. -/
private def towerField {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (Q : IntermediateField ℂ Ω) {m : ℕ} (u : Fin m → Ω) : ℕ → IntermediateField ℂ Ω
  | 0 => Q
  | k + 1 =>
    if hk : k < m then
      IntermediateField.adjoin ℂ ((towerField Q u k : Set Ω) ∪ {u ⟨k, hk⟩})
    else towerField Q u k

private lemma towerField_mono {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (Q : IntermediateField ℂ Ω) {m : ℕ} (u : Fin m → Ω) (k : ℕ) :
    towerField Q u k ≤ towerField Q u (k + 1) := by
  change towerField Q u k ≤ if hk : k < m then
    IntermediateField.adjoin ℂ ((towerField Q u k : Set Ω) ∪ {u ⟨k, hk⟩}) else towerField Q u k
  split_ifs with hk
  · intro x hx
    exact IntermediateField.subset_adjoin ℂ _ (Or.inl hx)
  · exact le_rfl

private lemma towerField_mono_le {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (Q : IntermediateField ℂ Ω) {m : ℕ} (u : Fin m → Ω) {a b : ℕ} (hab : a ≤ b) :
    towerField Q u a ≤ towerField Q u b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (towerField_mono Q u _)

private lemma towerField_mem_succ {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (Q : IntermediateField ℂ Ω) {m : ℕ} (u : Fin m → Ω) (j : Fin m) :
    u j ∈ towerField Q u (j.1 + 1) := by
  change u j ∈ if hk : j.1 < m then
    IntermediateField.adjoin ℂ ((towerField Q u j.1 : Set Ω) ∪ {u ⟨j.1, hk⟩}) else towerField Q u j.1
  simp only [j.2, ↓reduceDIte]
  exact IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)

/-- Proved `lemma_4_1_end_action` (Section 4, Lemma 4.1). -/
theorem lemma_4_1_end_action_proved
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (a : ℕ+) (w : ChainWord) (_hwa : w.Above a)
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
            (vFold (Fin.last _)) ^ (a : ℕ) = (σ z : Ω))) := by
  let u : Fin (w.len + 1) → Ω := fun j => (v j) ^ (w.junctionGcd a j)
  let uE : Fin (w.len + 1) → E := fun j => ⟨u j, huE j⟩
  have hv_trans : ∀ j : Fin (w.len + 1), Transcendental ℂ (v j) := hv.transcendental_all
  have hv_ne0 : ∀ j : Fin (w.len + 1), v j ≠ 0 := fun j h0 =>
    hv_trans j (by rw [h0]; exact isAlgebraic_zero)
  have hu_ne0 : ∀ j : Fin (w.len + 1), u j ≠ 0 := fun j => pow_ne_zero _ (hv_ne0 j)
  have hg_pos : ∀ j : Fin (w.len + 1), 0 < w.junctionGcd a j := fun j =>
    Nat.gcd_pos_of_pos_left _ (w.extLevel a j.castSucc).pos
  have hg0_dvd : w.junctionGcd a 0 ∣ (a : ℕ) := by
    unfold ChainWord.junctionGcd ChainWord.extLevel; simp [Nat.gcd_dvd_left]
  have hgr_dvd : w.junctionGcd a (Fin.last w.len) ∣ (a : ℕ) := by
    unfold ChainWord.junctionGcd ChainWord.extLevel
    have h2 : ¬ (w.len + 1 ≤ w.len) := by omega
    simp [h2, Nat.gcd_dvd_right]
  have hgl_dvd : ∀ j : Fin w.len, w.junctionGcd a j.castSucc ∣ (w.levels j : ℕ) := by
    intro j
    unfold ChainWord.junctionGcd ChainWord.extLevel
    have h1 : ¬ (j.1 + 1 = 0) := by omega
    have h2 : j.1 + 1 ≤ w.len := by omega
    simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
    exact Nat.gcd_dvd_right _ _
  have hgrj_dvd : ∀ j : Fin w.len, w.junctionGcd a j.succ ∣ (w.levels j : ℕ) := by
    intro j
    unfold ChainWord.junctionGcd ChainWord.extLevel
    have h1 : ¬ (j.1 + 1 = 0) := by omega
    have h2 : j.1 + 1 ≤ w.len := by omega
    simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
    exact Nat.gcd_dvd_left _ _
  let K : ℕ → IntermediateField ℂ Ω := towerField Q u
  have hK_le_E : ∀ k, K k ≤ E := by
    intro k
    induction k with
    | zero => exact hQE
    | succ k ih =>
      change towerField Q u (k + 1) ≤ E
      unfold towerField
      split_ifs with hk
      · rw [IntermediateField.adjoin_le_iff]
        rintro x (hx | rfl)
        · exact ih hx
        · exact huE ⟨k, hk⟩
      · exact ih
  have hK_top : K (w.len + 1) = E := by
    apply le_antisymm (hK_le_E _)
    intro x hx
    have hx' := (hzGen x).mp hx
    have hle : IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {(z : Ω)}) ≤ K (w.len + 1) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y (hyQ' | hyz)
      · exact towerField_mono_le Q u (Nat.zero_le _) hyQ'
      · rw [Set.mem_singleton_iff.mp hyz, hz_eq]
        have hpow_z : (v (Fin.last w.len)) ^ (a : ℕ) =
            (u (Fin.last w.len)) ^ ((a : ℕ) / w.junctionGcd a (Fin.last w.len)) := by
          dsimp only [u]
          rw [← pow_mul, Nat.mul_div_cancel' hgr_dvd]
        rw [hpow_z]
        exact pow_mem (towerField_mem_succ Q u (Fin.last w.len)) _
    exact hle hx'
  have hex_k : ∃ k : ℕ, k < w.len + 1 ∧ K k ≠ E ∧ K (k + 1) = E := by
    have hstep : ∀ n : ℕ, n ≤ w.len + 1 → K n = E → K 0 ≠ E →
        ∃ k : ℕ, k < n ∧ K k ≠ E ∧ K (k + 1) = E := by
      intro n
      induction n with
      | zero => intro _ h0 hne; exact absurd h0 hne
      | succ n ih =>
        intro hn hEq h0ne
        by_cases hprev : K n = E
        · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hprev h0ne
          exact ⟨k, by omega, h1, h2⟩
        · exact ⟨n, by omega, hprev, hEq⟩
    exact hstep (w.len + 1) le_rfl hK_top hprop
  obtain ⟨k, hk_lt, hKk_ne, hKk1_eq⟩ := hex_k
  let kFin : Fin (w.len + 1) := ⟨k, hk_lt⟩
  have hrad : ∃ d : ℕ, 0 < d ∧ (u kFin) ^ d ∈ K k := by
    cases k with
    | zero =>
      refine ⟨(a : ℕ) / w.junctionGcd a 0, Nat.div_pos (Nat.le_of_dvd a.pos hg0_dvd) (hg_pos 0), ?_⟩
      change ((v 0) ^ (w.junctionGcd a 0)) ^ ((a : ℕ) / w.junctionGcd a 0) ∈ Q
      rw [← pow_mul, Nat.mul_div_cancel' hg0_dvd]
      exact hyQ
    | succ j =>
      have hj_lt : j < w.len := by omega
      let jFin : Fin w.len := ⟨j, hj_lt⟩
      refine ⟨(w.levels jFin : ℕ) / w.junctionGcd a jFin.succ,
        Nat.div_pos (Nat.le_of_dvd (w.levels jFin).pos (hgrj_dvd jFin)) (hg_pos jFin.succ), ?_⟩
      have hk_eq : kFin = jFin.succ := Fin.ext rfl
      have hpow_eq : (u kFin) ^ ((w.levels jFin : ℕ) / w.junctionGcd a jFin.succ) =
          (w.maps jFin).evalField ((u jFin.castSucc) ^ ((w.levels jFin : ℕ) / w.junctionGcd a jFin.castSucc)) := by
        rw [hk_eq]
        dsimp only [u]
        rw [← pow_mul, Nat.mul_div_cancel' (hgrj_dvd jFin),
          ← pow_mul, Nat.mul_div_cancel' (hgl_dvd jFin)]
        exact (hv.2 jFin).2
      rw [hpow_eq]
      exact DiskAut.evalField_mem (K (j + 1)) (w.maps jFin)
        (pow_mem (towerField_mem_succ Q u jFin.castSucc) _)
  rcases hrad with ⟨d, hd_pos, hrad_mem⟩
  have hKk1_gen : ∀ x : Ω, x ∈ E ↔ x ∈ IntermediateField.adjoin ℂ ((K k : Set Ω) ∪ {(uE kFin : Ω)}) := by
    intro x
    change x ∈ E ↔ x ∈ IntermediateField.adjoin ℂ ((K k : Set Ω) ∪ {u kFin})
    rw [← hKk1_eq]
    change x ∈ towerField Q u (k + 1) ↔ _
    unfold towerField
    simp only [hk_lt, ↓reduceDIte]
    rfl
  obtain ⟨p, σ₀, hp, hσ₀_fixK, hσ₀_ne1, hσ₀_pow⟩ :=
    exists_prime_order_aut_of_radical_extension (K k) E (hK_le_E k) hKk_ne (uE kFin) d hd_pos
      hrad_mem hKk1_gen
  have hσ₀_fixQ : ∀ q : E, (q : Ω) ∈ Q → σ₀ q = q := fun q hq =>
    hσ₀_fixK q (towerField_mono_le Q u (Nat.zero_le k) hq)
  -- Helper: any ℂ-automorphism of E fixing Q and fixing z must be 1:
  have aut_eq_one_of_fix_z : ∀ τ : E ≃ₐ[ℂ] E, (∀ q : E, (q : Ω) ∈ Q → τ q = q) → τ z = z → τ = 1 := by
    intro τ hτQ hτz
    let Fix : IntermediateField ℂ Ω :=
      { carrier := { x : Ω | ∃ y : E, (y : Ω) = x ∧ τ y = y }
        mul_mem' := by rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩; exact ⟨a * b, rfl, by rw [map_mul, ha, hb]⟩
        one_mem' := ⟨1, rfl, map_one τ⟩
        add_mem' := by rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩; exact ⟨a + b, rfl, by rw [map_add, ha, hb]⟩
        zero_mem' := ⟨0, rfl, map_zero τ⟩
        inv_mem' := by rintro _ ⟨a, rfl, ha⟩; exact ⟨a⁻¹, rfl, by rw [map_inv₀, ha]⟩
        algebraMap_mem' := fun c => ⟨algebraMap ℂ E c, rfl, τ.commutes c⟩ }
    have hE_le_Fix : E ≤ Fix := by
      intro x hx
      have hx' := (hzGen x).mp hx
      have hle : IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {(z : Ω)}) ≤ Fix := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y (hyQ' | hyz)
        · exact ⟨⟨y, hQE hyQ'⟩, rfl, hτQ ⟨y, hQE hyQ'⟩ hyQ'⟩
        · rw [Set.mem_singleton_iff.mp hyz]
          exact ⟨z, rfl, hτz⟩
      exact hle hx'
    ext y
    rcases hE_le_Fix y.2 with ⟨y', hy'_eq, hy'_fix⟩
    have hyy' : y = y' := Subtype.ext hy'_eq.symm
    rw [hyy']
    exact congrArg (fun t : E => (t : Ω)) hy'_fix
  have hσ₀_z : σ₀ z ≠ z := fun h => hσ₀_ne1 (aut_eq_one_of_fix_z σ₀ hσ₀_fixQ h)
  -- Helper: if σ₀((u j)^m) = (u j)^m (m > 0), then j is scalar with a p-th root of unity in Circle!
  let IsScalar (j : Fin (w.len + 1)) : Prop :=
    ∃ η : Circle, η ^ p = 1 ∧ ((σ₀ (uE j) : E) : Ω) = algebraMap ℂ Ω (η : ℂ) * u j
  have scalar_of_pow_fixed : ∀ (j : Fin (w.len + 1)) (m : ℕ), 0 < m →
      ((σ₀ (uE j) : E) : Ω) ^ m = (u j) ^ m → IsScalar j := by
    intro j m hm hfix_m
    have hratio_pow : (((σ₀ (uE j) : E) : Ω) / u j) ^ m = 1 := by
      rw [div_pow, hfix_m, div_self (pow_ne_zero m (hu_ne0 j))]
    obtain ⟨η, _, hη_eq⟩ := eq_algebraMap_root_of_unity hm hratio_pow
    have hact : ((σ₀ (uE j) : E) : Ω) = algebraMap ℂ Ω (η : ℂ) * u j :=
      (div_eq_iff (hu_ne0 j)).mp hη_eq
    -- Show η^p = 1 using σ₀^p = 1:
    have hiter : ∀ t : ℕ, (((σ₀ ^ t) (uE j) : E) : Ω) = algebraMap ℂ Ω ((η : ℂ) ^ t) * u j := by
      intro t
      induction t with
      | zero => simp [uE]
      | succ t ih =>
        have hstep : (σ₀ ^ (t + 1)) (uE j) = σ₀ ((σ₀ ^ t) (uE j)) := by
          rw [pow_succ']; rfl
        have hmul_E : (σ₀ ^ t) (uE j) = algebraMap ℂ E ((η : ℂ) ^ t) * uE j := Subtype.ext ih
        rw [hstep, hmul_E, map_mul, σ₀.commutes]
        change algebraMap ℂ Ω ((η : ℂ) ^ t) * ((σ₀ (uE j) : E) : Ω) = _
        rw [hact, pow_succ, map_mul]
        ring
    have hp_eq := hiter p
    rw [hσ₀_pow] at hp_eq
    have h1 : (1 : Ω) * u j = algebraMap ℂ Ω ((η : ℂ) ^ p) * u j := by
      simpa [uE] using hp_eq
    have hηpΩ : algebraMap ℂ Ω ((η : ℂ) ^ p) = algebraMap ℂ Ω 1 := by
      rw [map_one]
      exact (mul_right_cancel₀ (hu_ne0 j) h1).symm
    have hηpC : (η : ℂ) ^ p = 1 := (algebraMap ℂ Ω).injective hηpΩ
    have hηp : η ^ p = 1 := Circle.coe_injective (by simpa [Circle.coe_pow] using hηpC)
    exact ⟨η, hηp, hact⟩
  -- Junction 0 is always scalar:
  have h0_scalar : IsScalar 0 := by
    apply scalar_of_pow_fixed 0 ((a : ℕ) / w.junctionGcd a 0)
      (Nat.div_pos (Nat.le_of_dvd a.pos hg0_dvd) (hg_pos 0))
    have hpow0 : ((uE 0 : E) ^ ((a : ℕ) / w.junctionGcd a 0) : Ω) ∈ Q := by
      change ((v 0) ^ (w.junctionGcd a 0)) ^ ((a : ℕ) / w.junctionGcd a 0) ∈ Q
      rw [← pow_mul, Nat.mul_div_cancel' hg0_dvd]
      exact hyQ
    have hfix0 := hσ₀_fixQ ((uE 0) ^ ((a : ℕ) / w.junctionGcd a 0)) hpow0
    have := congrArg (fun x : E => (x : Ω)) hfix0
    simpa [map_pow] using this
  -- Split on whether the final junction Fin.last w.len is scalar:
  classical
  by_cases hlast : IsScalar (Fin.last w.len)
  · -- Case 1: Rotation end action!
    rcases hlast with ⟨η, hηp, hηact⟩
    let expR : ℕ := (a : ℕ) / w.junctionGcd a (Fin.last w.len)
    let lam : Circle := η ^ expR
    have hσz_eq : (σ₀ z : Ω) = algebraMap ℂ Ω (lam : ℂ) * (z : Ω) := by
      have hz_pow : z = (uE (Fin.last w.len)) ^ expR := by
        apply Subtype.ext
        rw [hz_eq]
        change (v (Fin.last w.len)) ^ (a : ℕ) = ((v (Fin.last w.len)) ^ (w.junctionGcd a (Fin.last w.len))) ^ expR
        rw [← pow_mul, Nat.mul_div_cancel' hgr_dvd]
      rw [hz_pow]
      change ((σ₀ ((uE (Fin.last w.len)) ^ expR) : E) : Ω) = _
      rw [map_pow]
      change ((σ₀ (uE (Fin.last w.len)) : E) : Ω) ^ expR = _
      rw [hηact, mul_pow, ← map_pow]
      simp only [lam, Circle.coe_pow]
      rfl
    have hlam_ne1 : lam ≠ 1 := by
      intro h1
      apply hσ₀_z
      apply Subtype.ext
      rw [hσz_eq, h1, Circle.coe_one, map_one, one_mul]
    have hlam_pow : lam ^ p = 1 := by
      dsimp only [lam]; rw [← pow_mul, mul_comm, pow_mul, hηp, one_pow]
    exact ⟨σ₀, hσ₀_fixQ, hσ₀_z, Or.inl ⟨lam, p, hp.pos, hlam_ne1, hlam_pow, hσz_eq⟩⟩
  · -- Case 2: Find the last scalar junction i < w.len (so i.castSucc is scalar and i.succ is not):
    have hex_i : ∃ i : Fin w.len, IsScalar i.castSucc ∧ ¬ IsScalar i.succ := by
      have hstep : ∀ n : ℕ, (hn : n ≤ w.len) → ¬ IsScalar ⟨n, by omega⟩ →
          ∃ i : Fin w.len, IsScalar i.castSucc ∧ ¬ IsScalar i.succ := by
        intro n
        induction n with
        | zero => intro _ h0; exact absurd h0_scalar h0
        | succ n ih =>
          intro hn hnot
          by_cases hprev : IsScalar ⟨n, by omega⟩
          · exact ⟨⟨n, by omega⟩, hprev, hnot⟩
          · exact ih (by omega) hprev
      exact hstep w.len le_rfl hlast
    obtain ⟨i, hi_scal, hi_next_not⟩ := hex_i
    rcases hi_scal with ⟨η, hηp, hηact⟩
    let eL : ℕ := (w.levels i : ℕ) / w.junctionGcd a i.castSucc
    let eR : ℕ := (w.levels i : ℕ) / w.junctionGcd a i.succ
    let lam₀ : Circle := η ^ eL
    have hlam₀_pow : lam₀ ^ p = 1 := by
      dsimp only [lam₀]; rw [← pow_mul, mul_comm, pow_mul, hηp, one_pow]
    have hlam₀_ne1 : lam₀ ≠ 1 := by
      intro h1
      apply hi_next_not
      apply scalar_of_pow_fixed i.succ eR
        (Nat.div_pos (Nat.le_of_dvd (w.levels i).pos (hgrj_dvd i)) (hg_pos i.succ))
      -- Show σ₀((u i.succ)^eR) = (u i.succ)^eR using (u i.succ)^eR = M_i((u i.castSucc)^eL):
      have hrel : ((uE i.succ) ^ eR : Ω) = (w.maps i).evalField ((uE i.castSucc) ^ eL : Ω) := by
        change ((v i.succ) ^ (w.junctionGcd a i.succ)) ^ eR =
          (w.maps i).evalField (((v i.castSucc) ^ (w.junctionGcd a i.castSucc)) ^ eL)
        rw [← pow_mul, Nat.mul_div_cancel' (hgrj_dvd i), ← pow_mul, Nat.mul_div_cancel' (hgl_dvd i)]
        exact (hv.2 i).2
      have hfixL : ((σ₀ ((uE i.castSucc) ^ eL) : E) : Ω) = ((uE i.castSucc) ^ eL : Ω) := by
        rw [map_pow]
        change ((σ₀ (uE i.castSucc) : E) : Ω) ^ eL = _
        rw [hηact, mul_pow, ← map_pow]
        have hlam1 : ((η : ℂ) ^ eL) = 1 := by
          rw [← Circle.coe_pow]; change (lam₀ : ℂ) = 1; rw [h1, Circle.coe_one]
        rw [hlam1, map_one, one_mul]
      -- Lift DiskAut.evalField to E via E.val:
      have hmap : ((σ₀ ((uE i.succ) ^ eR) : E) : Ω) =
          (w.maps i).evalField ((σ₀ ((uE i.castSucc) ^ eL) : E) : Ω) := by
        have hErel : (uE i.succ) ^ eR =
            (algebraMap ℂ E ((w.maps i).rot : ℂ) *
              ((uE i.castSucc) ^ eL + algebraMap ℂ E ((w.maps i).shift : ℂ))) /
            (1 + algebraMap ℂ E (conj ((w.maps i).shift : ℂ)) * (uE i.castSucc) ^ eL) := by
          apply Subtype.ext; exact hrel
        have hσ := congrArg (fun x : E => ((σ₀ x : E) : Ω)) hErel
        simpa [DiskAut.evalField, map_div₀, map_mul, map_add, map_one, σ₀.commutes] using hσ
      rw [map_pow] at hmap
      change ((σ₀ (uE i.succ) : E) : Ω) ^ eR = _ at hmap
      rw [hmap, hfixL, ← hrel]
    -- Choose optimal power k (1 ≤ k < p) so |sin(θ/2)| ≥ √3 / 2:
    obtain ⟨kPow, hkPow1, hkPowlt, θ, hlam_exp, hsin_ge⟩ :=
      DiskAut.exists_pow_sin_half_ge_sqrt3_div_2 hp hlam₀_pow hlam₀_ne1
    let lam : Circle := lam₀ ^ kPow
    let σ : E ≃ₐ[ℂ] E := σ₀ ^ kPow
    have hlam_pow : lam ^ p = 1 := by
      dsimp only [lam]; rw [← pow_mul, mul_comm, pow_mul, hlam₀_pow, one_pow]
    have : Fact p.Prime := ⟨hp⟩
    have hlam_ne1 : lam ≠ 1 := by
      intro h1
      have hord : orderOf lam₀ = p := orderOf_eq_prime hlam₀_pow hlam₀_ne1
      have hdvd : p ∣ kPow := hord ▸ orderOf_dvd_of_pow_eq_one h1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hσ_fixQ : ∀ q : E, (q : Ω) ∈ Q → σ q = q := by
      intro q hq
      have hiter : ∀ t : ℕ, (σ₀ ^ t) q = q := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [pow_succ']; exact (congrArg σ₀ ih).trans (hσ₀_fixQ q hq)
      exact hiter kPow
    have hσ_ne1 : σ ≠ 1 := by
      intro h1
      have hord : orderOf σ₀ = p := orderOf_eq_prime hσ₀_pow hσ₀_ne1
      have hdvd : p ∣ kPow := hord ▸ orderOf_dvd_of_pow_eq_one h1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hσ_z : σ z ≠ z := fun h => hσ_ne1 (aut_eq_one_of_fix_z σ hσ_fixQ h)
    have hσ_u_i : ((σ (uE i.castSucc) : E) : Ω) ^ eL =
        algebraMap ℂ Ω (lam : ℂ) * ((v i.castSucc) ^ (w.levels i : ℕ)) := by
      have hiter : ∀ t : ℕ, (((σ₀ ^ t) (uE i.castSucc) : E) : Ω) =
          algebraMap ℂ Ω ((η : ℂ) ^ t) * u i.castSucc := by
        intro t
        induction t with
        | zero => simp [uE]
        | succ t ih =>
          have hstep : (σ₀ ^ (t + 1)) (uE i.castSucc) = σ₀ ((σ₀ ^ t) (uE i.castSucc)) := by
            rw [pow_succ']; rfl
          have hmul_E : (σ₀ ^ t) (uE i.castSucc) = algebraMap ℂ E ((η : ℂ) ^ t) * uE i.castSucc :=
            Subtype.ext ih
          rw [hstep, hmul_E, map_mul, σ₀.commutes]
          change algebraMap ℂ Ω ((η : ℂ) ^ t) * ((σ₀ (uE i.castSucc) : E) : Ω) = _
          rw [hηact, pow_succ, map_mul]; ring
      rw [hiter kPow, mul_pow, ← map_pow, ← pow_mul, mul_comm kPow eL, pow_mul]
      have hl : (η : ℂ) ^ eL = (lam₀ : ℂ) := by simp [lam₀, Circle.coe_pow]
      have hl2 : (lam₀ : ℂ) ^ kPow = (lam : ℂ) := by simp [lam, Circle.coe_pow]
      rw [hl, hl2]
      congr 1
      dsimp only [u, eL]
      rw [← pow_mul, Nat.mul_div_cancel' (hgl_dvd i)]
    -- Extend σ : E ≃ₐ[ℂ] E to an embedding τ : E_full →ₐ[ℂ] Ω via IsAlgClosed.lift!
    -- E_full = adjoin E (Set.range v) is algebraic over E because (v j)^(g_j) = u j ∈ E!
    let Efull : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ ((E : Set Ω) ∪ Set.range v)
    have hE_le_full : E ≤ Efull := fun x hx =>
      IntermediateField.subset_adjoin ℂ _ (Or.inl hx)
    -- View E as an IntermediateField ℂ Efull:
    let EF : IntermediateField ℂ Efull :=
      { carrier := { x : Efull | (x : Ω) ∈ E }
        mul_mem' := fun ha hb => E.mul_mem ha hb
        one_mem' := E.one_mem
        add_mem' := fun ha hb => E.add_mem ha hb
        zero_mem' := E.zero_mem
        inv_mem' := fun _ ha => E.inv_mem ha
        algebraMap_mem' := fun c => E.algebraMap_mem c }
    -- Show Efull is algebraic over EF: every v j is integral over EF (since (v j)^g_j = u j ∈ E),
    -- so {x : Efull | IsAlgebraic EF x} is a subfield containing EF and all v j, hence all of Efull!
    have hEF_alg : Algebra.IsAlgebraic EF Efull := by
      -- Build the intermediate field of EF-algebraic elements of Efull:
      let AlgSub : IntermediateField ℂ Ω :=
        { carrier := { x : Ω | ∃ y : Efull, (y : Ω) = x ∧ IsAlgebraic EF y }
          mul_mem' := by
            rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
            exact ⟨a * b, rfl, ha.mul hb⟩
          one_mem' := ⟨1, rfl, isAlgebraic_one⟩
          add_mem' := by
            rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
            exact ⟨a + b, rfl, ha.add hb⟩
          zero_mem' := ⟨0, rfl, isAlgebraic_zero⟩
          inv_mem' := by
            rintro _ ⟨a, rfl, ha⟩
            exact ⟨a⁻¹, rfl, ha.inv⟩
          algebraMap_mem' := fun c =>
            ⟨algebraMap ℂ Efull c, rfl, isAlgebraic_algebraMap (algebraMap ℂ EF c)⟩ }
      have hEfull_le : Efull ≤ AlgSub := by
        rw [IntermediateField.adjoin_le_iff]
        rintro x (hxE | ⟨j, rfl⟩)
        · let xEF : EF := ⟨⟨x, hE_le_full hxE⟩, hxE⟩
          exact ⟨⟨x, hE_le_full hxE⟩, rfl, isAlgebraic_algebraMap xEF⟩
        · let vj : Efull := ⟨v j, IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨j, rfl⟩)⟩
          refine ⟨vj, rfl, ?_⟩
          let ujEF : EF := ⟨⟨u j, hE_le_full (huE j)⟩, huE j⟩
          refine ⟨Polynomial.X ^ (w.junctionGcd a j) - Polynomial.C ujEF, ?_, ?_⟩
          · intro h0
            have hdeg := congrArg Polynomial.natDegree h0
            have hlt : (Polynomial.C ujEF).natDegree <
                (Polynomial.X ^ (w.junctionGcd a j) : Polynomial EF).natDegree := by
              rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hg_pos j
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow,
              Polynomial.natDegree_zero] at hdeg
            have := hg_pos j; omega
          · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
            apply Subtype.ext
            change (v j) ^ (w.junctionGcd a j) - u j = 0
            exact sub_self _
      exact ⟨fun y => by
        rcases hEfull_le y.2 with ⟨y', hy'_eq, hy'_alg⟩
        have hyy' : y = y' := Subtype.ext hy'_eq.symm
        rwa [hyy']⟩
    -- Extend σ (viewed as EF →+* Ω) to τ : Efull →+* Ω using IsAlgClosed.lift!
    let σRing : EF →+* Ω :=
      { toFun := fun x => (σ ⟨(x.1 : Ω), x.2⟩ : Ω)
        map_one' := by change (σ 1 : Ω) = 1; rw [map_one]; rfl
        map_mul' := fun x y => by
          change (σ (⟨(x.1 : Ω), x.2⟩ * ⟨(y.1 : Ω), y.2⟩) : Ω) = _
          rw [map_mul]; rfl
        map_zero' := by change (σ 0 : Ω) = 0; rw [map_zero]; rfl
        map_add' := fun x y => by
          change (σ (⟨(x.1 : Ω), x.2⟩ + ⟨(y.1 : Ω), y.2⟩) : Ω) = _
          rw [map_add]; rfl }
    let _ : Algebra EF Ω := σRing.toAlgebra
    have : Module.IsTorsionFree EF Efull := isTorsionFree_of_field EF Efull
    have := isTorsionFree_of_field EF Ω
    let τAlg : Efull →ₐ[EF] Ω := IsAlgClosed.lift (R := EF) (S := Efull) (M := Ω)
    have hτ_on_E : ∀ (x : Efull) (hx : (x : Ω) ∈ E), τAlg x = (σ ⟨(x : Ω), hx⟩ : Ω) := by
      intro x hx
      have := τAlg.commutes ⟨x, hx⟩
      exact this
    have hτ_on_C : ∀ c : ℂ, τAlg (algebraMap ℂ Efull c) = algebraMap ℂ Ω c := by
      intro c
      have h1 := hτ_on_E (algebraMap ℂ Efull c) (E.algebraMap_mem c)
      rw [h1]
      have h2 : (⟨(algebraMap ℂ Efull c : Ω), E.algebraMap_mem c⟩ : E) = algebraMap ℂ E c := rfl
      rw [h2, σ.commutes]
      rfl
    let τC : Efull →ₐ[ℂ] Ω :=
      { toRingHom := τAlg.toRingHom
        commutes' := hτ_on_C }
    -- Construct the fold word and its chain tuple vFold in Ω!
    let D : DiskAut := w.maps i * DiskAut.ofCircle lam * (w.maps i)⁻¹
    have hD : D.IsConnector := DiskAut.isConnector_conj_rot (w.maps i) (w.all_connectors i) lam hlam_ne1
    let wF : ChainWord := w.foldFromGap i D hD
    let vF_elem : Fin (w.len + 1) → Efull := fun j =>
      ⟨v j, IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨j, rfl⟩)⟩
    let half : ℕ := w.len - 1 - i.1
    have hwF_len : wF.len = 2 * half + 1 := rfl
    let vFold : Fin (wF.len + 1) → Ω := fun t =>
      if ht : t.1 ≤ half then
        v ⟨w.len - t.1, by omega⟩
      else
        τC (vF_elem ⟨i.1 + 1 + (t.1 - (half + 1)), by omega⟩)
    -- Helper: any transcendental element in Ω has nonzero Möbius denominator!
    have den_ne0_of_trans : ∀ (M : DiskAut) {x : Ω}, Transcendental ℂ x →
        (1 : Ω) + algebraMap ℂ Ω (conj (M.shift : ℂ)) * x ≠ 0 := by
      intro M x hx h0
      by_cases hs : (M.shift : ℂ) = 0
      · rw [hs, map_zero, map_zero, zero_mul, add_zero] at h0
        exact one_ne_zero h0
      · apply hx
        refine ⟨Polynomial.C (conj (M.shift : ℂ)) * Polynomial.X + 1, ?_, ?_⟩
        · intro hp0
          have := congrArg (fun f : Polynomial ℂ => f.eval 0) hp0
          simp at this
        · simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one]
          linear_combination h0
    have hpow_trans : ∀ {x : Ω} {m : ℕ}, 0 < m → Transcendental ℂ x → Transcendental ℂ (x ^ m) := by
      intro x m hm hx halg
      apply hx
      rcases halg with ⟨p, hp0, hp⟩
      refine ⟨p.comp (Polynomial.X ^ m), ?_, ?_⟩
      · intro hc
        rcases Polynomial.comp_eq_zero_iff.mp hc with rfl | ⟨_, hC⟩
        · exact hp0 rfl
        · have hd := congrArg Polynomial.natDegree hC
          rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hd; omega
      · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]; exact hp
    have hvFold_tuple : wF.IsChainTuple vFold := by
      constructor
      · -- vFold 0 = v (Fin.last w.len), which is transcendental:
        have h0 : vFold 0 = v (Fin.last w.len) := by
          dsimp only [vFold]
          have hle : (0 : ℕ) ≤ half := Nat.zero_le _
          simp only [Fin.val_zero, hle, ↓reduceDIte, Nat.sub_zero]
          rfl
        rw [h0]
        exact hv_trans (Fin.last w.len)
      · intro j
        by_cases hj1 : j.1 < half
        · -- First half: retracing backwards along M_s⁻¹ (s = w.len - 1 - j.1):
          let s : Fin w.len := ⟨w.len - 1 - j.1, by omega⟩
          have hj_idx : w.foldIdx i j.1 j.2 = s := by
            unfold ChainWord.foldIdx; simp [hj1, s, half]
          have hlev : wF.levels j = w.levels s := by
            change w.levels (w.foldIdx i j.1 j.2) = w.levels s; rw [hj_idx]
          have hmap : wF.maps j = (w.maps s)⁻¹ := by
            change (if j.1 < w.len - 1 - i.1 then (w.maps (w.foldIdx i j.1 j.2))⁻¹ else _) = _
            have hj1' : j.1 < w.len - 1 - i.1 := hj1
            simp only [hj1', ↓reduceIte, hj_idx]
          have hvL : vFold j.castSucc = v s.succ := by
            dsimp only [vFold]
            have hle : j.1 ≤ half := le_of_lt hj1
            simp only [Fin.val_castSucc, hle, ↓reduceDIte]
            congr 1; apply Fin.ext; simp [s]; omega
          have hvR : vFold j.succ = v s.castSucc := by
            dsimp only [vFold]
            have hle : j.1 + 1 ≤ half := by omega
            simp only [Fin.val_succ, hle, ↓reduceDIte]
            congr 1; apply Fin.ext; simp [s]; omega
          rw [hlev, hmap, hvL, hvR]
          have hstep := hv.2 s
          have hinv := DiskAut.inv_evalField_evalField (w.maps s) hstep.1
          rw [hstep.2]
          exact ⟨hinv.1, hinv.2.symm⟩
        · by_cases hj2 : j.1 = half
          · -- Middle step: central fold map D = L * ofCircle lam * L⁻¹ at level m_i!
            have hj_idx : w.foldIdx i j.1 j.2 = i := by
              unfold ChainWord.foldIdx
              have heq2 : j.1 = w.len - 1 - i.1 := hj2
              simp [heq2]
            have hlev : wF.levels j = w.levels i := by
              change w.levels (w.foldIdx i j.1 j.2) = w.levels i; rw [hj_idx]
            have hmap : wF.maps j = D := by
              change (if j.1 < w.len - 1 - i.1 then _ else if j.1 = w.len - 1 - i.1 then D else _) = D
              have heq2 : j.1 = w.len - 1 - i.1 := hj2
              simp [heq2]
            have hvL : vFold j.castSucc = v i.succ := by
              dsimp only [vFold]
              have hle : j.1 ≤ half := le_of_eq hj2
              simp only [Fin.val_castSucc, hle, ↓reduceDIte]
              congr 1; apply Fin.ext; simp; omega
            have hvR : vFold j.succ = τC (vF_elem i.succ) := by
              dsimp only [vFold]
              have hnot : ¬ (j.1 + 1 ≤ half) := by omega
              simp only [Fin.val_succ, hnot, ↓reduceDIte]
              congr 2; apply Fin.ext; simp; omega
            rw [hlev, hmap, hvL, hvR]
            have htrans_i1 : Transcendental ℂ ((v i.succ) ^ (w.levels i : ℕ)) :=
              hpow_trans (w.levels i).pos (hv_trans i.succ)
            have htrans_i0 : Transcendental ℂ ((v i.castSucc) ^ (w.levels i : ℕ)) :=
              hpow_trans (w.levels i).pos (hv_trans i.castSucc)
            refine ⟨den_ne0_of_trans D htrans_i1, ?_⟩
            -- Compute (τC (v i.succ))^m = τC((v i.succ)^m) = L(τC((v i.castSucc)^m))
            -- = L(lam * (v i.castSucc)^m) = D((v i.succ)^m)!
            have hτ_vi0 : τC ((vF_elem i.castSucc) ^ (w.levels i : ℕ)) =
                algebraMap ℂ Ω (lam : ℂ) * (v i.castSucc) ^ (w.levels i : ℕ) := by
              have hpow_u : (vF_elem i.castSucc) ^ (w.levels i : ℕ) =
                  ⟨(uE i.castSucc : Ω) ^ eL, hE_le_full (pow_mem (huE i.castSucc) eL)⟩ := by
                apply Subtype.ext
                change (v i.castSucc) ^ (w.levels i : ℕ) = ((v i.castSucc) ^ (w.junctionGcd a i.castSucc)) ^ eL
                rw [← pow_mul, Nat.mul_div_cancel' (hgl_dvd i)]
              rw [hpow_u]
              have h1 := hτ_on_E ⟨(uE i.castSucc : Ω) ^ eL, hE_le_full (pow_mem (huE i.castSucc) eL)⟩
                (pow_mem (huE i.castSucc) eL)
              change τAlg _ = _
              rw [h1]
              have h2 : (⟨(uE i.castSucc : Ω) ^ eL, pow_mem (huE i.castSucc) eL⟩ : E) =
                  (uE i.castSucc) ^ eL := by
                apply Subtype.ext; rfl
              rw [h2, map_pow]
              exact hσ_u_i
            have hstep_i := hv.2 i
            have hvi1_eq : (vF_elem i.succ) ^ (w.levels i : ℕ) =
                (w.maps i).evalField ((vF_elem i.castSucc) ^ (w.levels i : ℕ)) := by
              apply Subtype.ext
              change (v i.succ) ^ (w.levels i : ℕ) =
                (algebraMap ℂ Ω ((w.maps i).rot : ℂ) *
                  ((v i.castSucc) ^ (w.levels i : ℕ) + algebraMap ℂ Ω ((w.maps i).shift : ℂ))) /
                (1 + algebraMap ℂ Ω (conj ((w.maps i).shift : ℂ)) * (v i.castSucc) ^ (w.levels i : ℕ))
              exact hstep_i.2
            have hlhs : (τC (vF_elem i.succ)) ^ (w.levels i : ℕ) =
                (w.maps i).evalField (algebraMap ℂ Ω (lam : ℂ) * (v i.castSucc) ^ (w.levels i : ℕ)) := by
              rw [← map_pow, hvi1_eq, DiskAut.map_evalField τC, hτ_vi0]
            rw [hlhs]
            -- Now evaluate D = (w.maps i * ofCircle lam) * (w.maps i)⁻¹ at (v i.succ)^m:
            have hinv_i := DiskAut.inv_evalField_evalField (w.maps i) hstep_i.1
            have hd_inv : (1 : Ω) + algebraMap ℂ Ω (conj (((w.maps i)⁻¹).shift : ℂ)) *
                (v i.succ) ^ (w.levels i : ℕ) ≠ 0 := by
              rw [hstep_i.2]; exact hinv_i.1
            have hrot_eval : ∀ x : Ω, (DiskAut.ofCircle lam).evalField x =
                algebraMap ℂ Ω (lam : ℂ) * x := by
              intro x; simp [DiskAut.ofCircle, DiskAut.evalField]
            have hd_rot : (1 : Ω) + algebraMap ℂ Ω (conj ((DiskAut.ofCircle lam).shift : ℂ)) *
                ((w.maps i)⁻¹).evalField ((v i.succ) ^ (w.levels i : ℕ)) ≠ 0 := by
              simp [DiskAut.ofCircle]
            have htrans_lam : Transcendental ℂ
                (algebraMap ℂ Ω (lam : ℂ) * (v i.castSucc) ^ (w.levels i : ℕ)) := by
              intro halg
              apply htrans_i0
              have hinv_lam : (algebraMap ℂ Ω (lam : ℂ))⁻¹ *
                  (algebraMap ℂ Ω (lam : ℂ) * (v i.castSucc) ^ (w.levels i : ℕ)) =
                  (v i.castSucc) ^ (w.levels i : ℕ) :=
                inv_mul_cancel_left₀ ((_root_.map_ne_zero (algebraMap ℂ Ω)).mpr lam.coe_ne_zero) _
              rw [← hinv_lam]
              exact (isAlgebraic_algebraMap (lam : ℂ)⁻¹).mul halg |> fun h => by
                simpa [map_inv₀] using h
            have hd_L : (1 : Ω) + algebraMap ℂ Ω (conj ((w.maps i).shift : ℂ)) *
                (DiskAut.ofCircle lam).evalField (((w.maps i)⁻¹).evalField ((v i.succ) ^ (w.levels i : ℕ))) ≠ 0 := by
              rw [hstep_i.2, hinv_i.2, hrot_eval]
              exact den_ne0_of_trans (w.maps i) htrans_lam
            have hd_Lrot : (1 : Ω) + algebraMap ℂ Ω (conj ((w.maps i * DiskAut.ofCircle lam).shift : ℂ)) *
                ((w.maps i)⁻¹).evalField ((v i.succ) ^ (w.levels i : ℕ)) ≠ 0 := by
              rw [hstep_i.2, hinv_i.2]
              exact den_ne0_of_trans _ htrans_i0
            dsimp only [D]
            rw [DiskAut.mul_evalField (w.maps i * DiskAut.ofCircle lam) (w.maps i)⁻¹ hd_inv hd_Lrot,
              DiskAut.mul_evalField (w.maps i) (DiskAut.ofCircle lam) hd_rot hd_L,
              hstep_i.2, hinv_i.2, hrot_eval]
          · -- Second half: τC applied to w.maps s (s = i.1 + (j.1 - half)):
            let s : Fin w.len := ⟨i.1 + (j.1 - half), by omega⟩
            have hj_idx : w.foldIdx i j.1 j.2 = s := by
              unfold ChainWord.foldIdx
              have hnot1 : ¬ (j.1 < w.len - 1 - i.1) := hj1
              have hnot2 : ¬ (j.1 = w.len - 1 - i.1) := hj2
              simp [hnot1, hnot2, s, half]
            have hlev : wF.levels j = w.levels s := by
              change w.levels (w.foldIdx i j.1 j.2) = w.levels s; rw [hj_idx]
            have hmap : wF.maps j = w.maps s := by
              change (if j.1 < w.len - 1 - i.1 then _ else if j.1 = w.len - 1 - i.1 then _ else w.maps (w.foldIdx i j.1 j.2)) = _
              have hnot1 : ¬ (j.1 < w.len - 1 - i.1) := hj1
              have hnot2 : ¬ (j.1 = w.len - 1 - i.1) := hj2
              simp [hnot1, hnot2, hj_idx]
            have hvL : vFold j.castSucc = τC (vF_elem s.castSucc) := by
              dsimp only [vFold]
              have hnot : ¬ (j.1 ≤ half) := by omega
              simp only [Fin.val_castSucc, hnot, ↓reduceDIte]
              congr 2; apply Fin.ext; simp [s]; omega
            have hvR : vFold j.succ = τC (vF_elem s.succ) := by
              dsimp only [vFold]
              have hnot : ¬ (j.1 + 1 ≤ half) := by omega
              simp only [Fin.val_succ, hnot, ↓reduceDIte]
              congr 2; apply Fin.ext; simp [s]; omega
            rw [hlev, hmap, hvL, hvR]
            have hstep_s := hv.2 s
            have hden_Efull : (1 : Efull) + algebraMap ℂ Efull (conj ((w.maps s).shift : ℂ)) *
                (vF_elem s.castSucc) ^ (w.levels s : ℕ) ≠ 0 := by
              intro h0
              exact hstep_s.1 (congrArg (fun x : Efull => (x : Ω)) h0)
            have hden_τ : (1 : Ω) + algebraMap ℂ Ω (conj ((w.maps s).shift : ℂ)) *
                (τC (vF_elem s.castSucc)) ^ (w.levels s : ℕ) ≠ 0 := by
              have h1 := (_root_.map_ne_zero τC).mpr hden_Efull
              simpa [map_add, map_one, map_mul, map_pow, τC.commutes] using h1
            refine ⟨hden_τ, ?_⟩
            have hrel_Efull : (vF_elem s.succ) ^ (w.levels s : ℕ) =
                (w.maps s).evalField ((vF_elem s.castSucc) ^ (w.levels s : ℕ)) := by
              apply Subtype.ext
              change (v s.succ) ^ (w.levels s : ℕ) = (w.maps s).evalField ((v s.castSucc) ^ (w.levels s : ℕ))
              exact hstep_s.2
            rw [← map_pow, hrel_Efull, DiskAut.map_evalField τC, map_pow]
    -- Check the two endpoints (vFold 0)^a = z and (vFold last)^a = σ z:
    have hvFold_0 : (vFold 0) ^ (a : ℕ) = (z : Ω) := by
      have h0 : vFold 0 = v (Fin.last w.len) := by
        dsimp only [vFold]
        have hle : (0 : ℕ) ≤ half := Nat.zero_le _
        simp only [Fin.val_zero, hle, ↓reduceDIte, Nat.sub_zero]; rfl
      rw [h0, hz_eq]
    have hvFold_last : (vFold (Fin.last wF.len)) ^ (a : ℕ) = (σ z : Ω) := by
      have hlastF : vFold (Fin.last wF.len) = τC (vF_elem (Fin.last w.len)) := by
        dsimp only [vFold]
        have hnot : ¬ (wF.len ≤ half) := by rw [hwF_len]; omega
        simp only [Fin.val_last, hnot, ↓reduceDIte]
        congr 2; apply Fin.ext; simp [hwF_len, half]; omega
      rw [hlastF, ← map_pow]
      have hz_efull : (vF_elem (Fin.last w.len)) ^ (a : ℕ) = ⟨(z : Ω), hE_le_full z.2⟩ := by
        apply Subtype.ext; change (v (Fin.last w.len)) ^ (a : ℕ) = (z : Ω); exact hz_eq.symm
      rw [hz_efull]
      exact hτ_on_E ⟨(z : Ω), hE_le_full z.2⟩ z.2
    refine ⟨σ, hσ_fixQ, hσ_z, Or.inr ⟨i, p, θ, lam, hp, hlam_ne1, hlam_pow, ?_, hsin_ge,
      hD, vFold, hvFold_tuple, hvFold_0, hvFold_last⟩⟩
    change ((lam₀ ^ kPow : Circle) : ℂ) = Complex.exp (θ * Complex.I)
    rw [hlam_exp, Circle.coe_exp]

/-! ### Section 5.5: Fold displacement palindromicity and strict lexicographic growth -/

/-- Helper: `List.Lex (· < ·)` from an index `m` where two lists agree on `< m` and `<` at `m`. -/
private lemma list_lex_of_prefix_eq_lt {α : Type*} [LT α] (l₁ l₂ : List α) (m : ℕ)
    (hm1 : m < l₁.length) (hm2 : m < l₂.length)
    (hpref : ∀ k (hk : k < m), l₁[k]'(lt_trans hk hm1) = l₂[k]'(lt_trans hk hm2))
    (hlt : l₁[m]'hm1 < l₂[m]'hm2) :
    List.Lex (· < ·) l₁ l₂ := by
  induction m generalizing l₁ l₂ with
  | zero =>
    cases l₁ with
    | nil => simp at hm1
    | cons a as =>
      cases l₂ with
      | nil => simp at hm2
      | cons b bs =>
        exact List.Lex.rel hlt
  | succ m ih =>
    cases l₁ with
    | nil => simp at hm1
    | cons a as =>
      cases l₂ with
      | nil => simp at hm2
      | cons b bs =>
        have hab : a = b := hpref 0 (Nat.zero_lt_succ m)
        rw [hab]
        apply List.Lex.cons
        exact ih as bs (Nat.lt_of_succ_lt_succ hm1) (Nat.lt_of_succ_lt_succ hm2)
          (fun k hk => hpref (k + 1) (Nat.succ_lt_succ hk)) hlt

/-- Proved `prop_5_5_fold_palindromic_and_lex_growth` (Section 5.5). -/
theorem prop_5_5_fold_palindromic_and_lex_growth_proved :
    (∀ w : ChainWord, w.IsFold → w.dispList.reverse = w.dispList) ∧
    (∀ (w : ChainWord) (i : Fin w.len) (D : DiskAut) (hD : D.IsConnector),
      (w.maps i)⁻¹.displacement < D.displacement →
      List.Lex (· < ·) w.dispList.reverse (w.foldFromGap i D hD).dispList) := by
  constructor
  · intro w ⟨t, hlen, hsym⟩
    apply List.ext_getElem
    · simp [ChainWord.dispList]
    · intro k hk1 hk2
      simp only [ChainWord.dispList, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn] at hk1 hk2 ⊢
      by_cases hlt : k < t
      · have hsym' := hsym ⟨t - 1 - k, by omega⟩
        have h1 : (⟨w.len - 1 - k, by omega⟩ : Fin w.len) = ⟨t + 1 + (t - 1 - k), by omega⟩ :=
          Fin.ext (by simp; omega)
        have h2 : (⟨k, hk2⟩ : Fin w.len) = ⟨t - 1 - (t - 1 - k), by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [h1, h2, hsym'.2, DiskAut.displacement_inv]
      · by_cases heq : k = t
        · congr 2; apply Fin.ext; simp; omega
        · have hsym' := hsym ⟨k - (t + 1), by omega⟩
          have h1 : (⟨w.len - 1 - k, by omega⟩ : Fin w.len) = ⟨t - 1 - (k - (t + 1)), by omega⟩ :=
            Fin.ext (by simp; omega)
          have h2 : (⟨k, hk2⟩ : Fin w.len) = ⟨t + 1 + (k - (t + 1)), by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h1, h2, hsym'.2, DiskAut.displacement_inv]
  · intro w i D hD hlt
    let m : ℕ := w.len - 1 - i.1
    have hm1 : m < w.dispList.reverse.length := by
      simp [ChainWord.dispList, m]; omega
    have hm2 : m < (w.foldFromGap i D hD).dispList.length := by
      simp [ChainWord.dispList, ChainWord.foldFromGap, m]; omega
    have hm2' : m < (w.foldFromGap i D hD).len := by
      simp [ChainWord.foldFromGap, m]; omega
    apply list_lex_of_prefix_eq_lt _ _ m hm1 hm2
    · intro k hk
      simp only [ChainWord.dispList, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
      have hmap : (w.foldFromGap i D hD).maps ⟨k, lt_trans hk hm2'⟩ =
          (w.maps ⟨w.len - 1 - k, by omega⟩)⁻¹ := by
        change (if k < w.len - 1 - i.1 then (w.maps (w.foldIdx i k _))⁻¹ else _) = _
        have hk' : k < w.len - 1 - i.1 := hk
        simp only [hk', ↓reduceIte]
        congr 2
        unfold ChainWord.foldIdx
        simp only [hk', ↓reduceDIte]
      rw [hmap, DiskAut.displacement_inv]
    · simp only [ChainWord.dispList, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
      have hmap : (w.foldFromGap i D hD).maps ⟨m, hm2'⟩ = D := by
        change (if m < w.len - 1 - i.1 then _ else if m = w.len - 1 - i.1 then D else _) = D
        simp [m]
      have hidx : (⟨w.len - 1 - m, by omega⟩ : Fin w.len) = i := Fin.ext (by dsimp [m]; omega)
      rw [hmap, hidx, ← DiskAut.displacement_inv]
      exact hlt

end

end MobiusLifts

