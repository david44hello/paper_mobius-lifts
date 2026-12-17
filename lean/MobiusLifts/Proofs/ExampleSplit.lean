/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Example 2.1: Degree Splitting for Levels (2, 4, 2)

This module formalizes the algebraic counterexample to the projection-degree formula
(3.1) of Dalthorp--Pickrell (arXiv:1408.5402v4, Lemma 3) for the three-letter word
with levels `(2, 4, 2)` and parameters `(1/2, -1/4, i/2)`.

We prove unconditionally (using only Lean's three standard foundations):
1. The three projected Möbius maps `A`, `B`, `C` match the `s ↦ (s + conj b) / (1 + b * s)`
   convention for `b = 1/2, -1/4, i/2`, and Dalthorp--Pickrell's formula (3.1) predicts `4`.
2. The composition identity `B(A(x^2)^2) = x^2 * (5x^2 + 4) / (4x^2 + 5)` and the
   elimination identity `5 * ((x^2 + 2) * w^2 + i * (2x^2 + 1))^2 = 18i * x^2 * w^2`.
3. Over `ℂ(X) = RatFunc ℂ`, the quartic in `W` factors into two distinct, non-associate
   irreducible quadratics `P₊(W)` and `P₋(W)` (each of degree `2`, not `4`).
4. Any element `w` in a field extension of `ℂ(X)` satisfying `P₊(w) = 0` or `P₋(w) = 0`
   generates an extension of exact degree `2` over `ℂ(X)`.
5. At `x = 1`, the four outputs `u, -v, -u, v` on `S¹` split cleanly into the two root pairs
   `{u, -v}` of `P₊` and `{-u, v}` of `P₋`, with `u = (2 - i)/√5` and `v = (1 - 2i)/√5`.
-/

@[expose] public section

namespace MobiusLifts.ExampleSplit

open Complex Polynomial

noncomputable section

/-- The Dalthorp--Pickrell convention `s ↦ (s + conj b) / (1 + b * s)`. -/
def dpMobius (b s : ℂ) : ℂ :=
  (s + starRingEnd ℂ b) / (1 + b * s)

/-- First projected Möbius map `A(s) = (2s + 1) / (s + 2)` (parameter `b₁ = 1/2`). -/
def mapA (s : ℂ) : ℂ :=
  (2 * s + 1) / (s + 2)

/-- Second projected Möbius map `B(s) = (4s - 1) / (4 - s)` (parameter `b₂ = -1/4`). -/
def mapB (s : ℂ) : ℂ :=
  (4 * s - 1) / (4 - s)

/-- Third projected Möbius map `C(s) = (2s - i) / (2 + i s)` (parameter `b₃ = i/2`). -/
def mapC (s : ℂ) : ℂ :=
  (2 * s - I) / (2 + I * s)

/-- The Dalthorp--Pickrell formula (3.1) for a list of levels `[m₁, ..., mᵣ]`:
`(∏ mⱼ) / (∏ gcd(mⱼ, mⱼ₊₁))`. -/
def dpDegreeFormula : List ℕ → ℕ
  | [] => 1
  | [m] => m
  | m :: n :: rest => (m * dpDegreeFormula (n :: rest)) / Nat.gcd m n

/-- For levels `(2, 4, 2)`, formula (3.1) yields `2 * 4 * 2 / (gcd(2,4) * gcd(4,2)) = 4`. -/
theorem dpDegreeFormula_2_4_2 : dpDegreeFormula [2, 4, 2] = 4 := by
  decide

theorem mapA_eq_dpMobius (s : ℂ) : mapA s = dpMobius (1 / 2 : ℂ) s := by
  unfold mapA dpMobius
  have hconj : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp [map_ofNat]
  rw [hconj]
  by_cases h : s + 2 = 0
  · have h1 : (1 : ℂ) + (1 / 2 : ℂ) * s = 0 := by linear_combination (1 / 2 : ℂ) * h
    rw [h, h1, div_zero, div_zero]
  · have h1 : (1 : ℂ) + (1 / 2 : ℂ) * s ≠ 0 := by
      intro hc; apply h; linear_combination (2 : ℂ) * hc
    rw [div_eq_div_iff h h1]
    ring

theorem mapB_eq_dpMobius (s : ℂ) : mapB s = dpMobius (-1 / 4 : ℂ) s := by
  unfold mapB dpMobius
  have hconj : starRingEnd ℂ (-1 / 4 : ℂ) = (-1 / 4 : ℂ) := by
    simp [map_ofNat]
  rw [hconj]
  by_cases h : 4 - s = 0
  · have h1 : (1 : ℂ) + (-1 / 4 : ℂ) * s = 0 := by linear_combination (1 / 4 : ℂ) * h
    rw [h, h1, div_zero, div_zero]
  · have h1 : (1 : ℂ) + (-1 / 4 : ℂ) * s ≠ 0 := by
      intro hc; apply h; linear_combination (4 : ℂ) * hc
    rw [div_eq_div_iff h h1]
    ring

theorem mapC_eq_dpMobius (s : ℂ) : mapC s = dpMobius (I / 2 : ℂ) s := by
  unfold mapC dpMobius
  have hconj : starRingEnd ℂ (I / 2 : ℂ) = -(I / 2 : ℂ) := by
    simp [map_ofNat, neg_div]
  rw [hconj]
  by_cases h : 2 + I * s = 0
  · have h1 : (1 : ℂ) + (I / 2 : ℂ) * s = 0 := by linear_combination (1 / 2 : ℂ) * h
    rw [h, h1, div_zero, div_zero]
  · have h1 : (1 : ℂ) + (I / 2 : ℂ) * s ≠ 0 := by
      intro hc; apply h; linear_combination (2 : ℂ) * hc
    rw [div_eq_div_iff h h1]
    ring

/-- The constant `c = 3(1 + i) / √5`. -/
def cConst : ℂ :=
  3 * (1 + I) / ((Real.sqrt 5 : ℝ) : ℂ)

/-- `c² = 18i / 5`. -/
theorem cConst_sq : cConst ^ 2 = 18 * I / 5 := by
  unfold cConst
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have h5ne : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h] at h5
    norm_num at h5
  rw [div_pow, h5]
  ring_nf
  rw [I_sq]
  ring

theorem cConst_ne_zero : cConst ≠ 0 := by
  intro h
  have hsq := cConst_sq
  rw [h, zero_pow (by norm_num)] at hsq
  have h18 : (18 * I / 5 : ℂ) ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero (by norm_num) I_ne_zero
    · norm_num
  exact h18 hsq.symm

/-- Composition identity `B(A(x²)²) = x² (5x² + 4) / (4x² + 5)` away from poles. -/
theorem mapB_mapA_sq (x : ℂ) (hx1 : x ^ 2 + 2 ≠ 0) (hx2 : 4 * x ^ 2 + 5 ≠ 0) :
    mapB (mapA (x ^ 2) ^ 2) = x ^ 2 * (5 * x ^ 2 + 4) / (4 * x ^ 2 + 5) := by
  unfold mapA mapB
  have hden : 4 - ((2 * x ^ 2 + 1) / (x ^ 2 + 2)) ^ 2 =
      3 * (4 * x ^ 2 + 5) / (x ^ 2 + 2) ^ 2 := by
    field_simp [hx1]
    ring
  have hnum : 4 * ((2 * x ^ 2 + 1) / (x ^ 2 + 2)) ^ 2 - 1 =
      3 * x ^ 2 * (5 * x ^ 2 + 4) / (x ^ 2 + 2) ^ 2 := by
    field_simp [hx1]
    ring
  rw [hnum, hden]
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have hx1_sq : (x ^ 2 + 2) ^ 2 ≠ 0 := pow_ne_zero 2 hx1
  have hden_ne : 3 * (4 * x ^ 2 + 5) / (x ^ 2 + 2) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero h3 hx2) hx1_sq
  rw [div_eq_div_iff hden_ne hx2]
  field_simp [hx1_sq]

/-- Solving `w² = C(t)` for `t`: `t = (2w² + i) / (2 - iw²)`. -/
theorem solve_t_of_mapC (t w : ℂ) (ht : 2 + I * t ≠ 0) (hw : 2 - I * w ^ 2 ≠ 0)
    (heq : w ^ 2 = mapC t) :
    t = (2 * w ^ 2 + I) / (2 - I * w ^ 2) := by
  unfold mapC at heq
  have h1 : w ^ 2 * (2 + I * t) = 2 * t - I := by
    calc w ^ 2 * (2 + I * t)
        = (2 * t - I) / (2 + I * t) * (2 + I * t) := by rw [heq]
      _ = 2 * t - I := div_mul_cancel₀ _ ht
  have h2 : t * (2 - I * w ^ 2) = 2 * w ^ 2 + I := by
    linear_combination -h1
  exact eq_div_of_mul_eq hw h2

/-- Pointwise algebraic elimination: `t² = x² (5x² + 4) / (4x² + 5)` and `w² = C(t)`
imply `5 ((x² + 2) w² + i (2x² + 1))² = 18i x² w²`. -/
theorem elimination_identity_pointwise (x t w : ℂ)
    (hx2 : 4 * x ^ 2 + 5 ≠ 0) (ht : 2 + I * t ≠ 0) (hw : 2 - I * w ^ 2 ≠ 0)
    (htsq : t ^ 2 = x ^ 2 * (5 * x ^ 2 + 4) / (4 * x ^ 2 + 5))
    (hwsq : w ^ 2 = mapC t) :
    5 * ((x ^ 2 + 2) * w ^ 2 + I * (2 * x ^ 2 + 1)) ^ 2 = 18 * I * x ^ 2 * w ^ 2 := by
  have ht_eq := solve_t_of_mapC t w ht hw hwsq
  rw [ht_eq, div_pow] at htsq
  have hwsq_ne : (2 - I * w ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hcross : (2 * w ^ 2 + I) ^ 2 * (4 * x ^ 2 + 5) =
      x ^ 2 * (5 * x ^ 2 + 4) * (2 - I * w ^ 2) ^ 2 := by
    exact (div_eq_div_iff hwsq_ne hx2).mp htsq
  have hdiff : 5 * ((x ^ 2 + 2) * w ^ 2 + I * (2 * x ^ 2 + 1)) ^ 2 - 18 * I * x ^ 2 * w ^ 2 =
      (2 * w ^ 2 + I) ^ 2 * (4 * x ^ 2 + 5) -
      x ^ 2 * (5 * x ^ 2 + 4) * (2 - I * w ^ 2) ^ 2 := by
    ring_nf
    rw [I_sq]
    ring
  linear_combination hdiff + hcross

/-- Pointwise splitting into the two quadratic factors `(x²+2)w² + i(2x²+1) = ± c x w`. -/
theorem elimination_factors_pointwise (x w : ℂ) :
    5 * ((x ^ 2 + 2) * w ^ 2 + I * (2 * x ^ 2 + 1)) ^ 2 - 18 * I * x ^ 2 * w ^ 2 =
      5 * (((x ^ 2 + 2) * w ^ 2 - cConst * x * w + I * (2 * x ^ 2 + 1)) *
           ((x ^ 2 + 2) * w ^ 2 + cConst * x * w + I * (2 * x ^ 2 + 1))) := by
  have h5c : 5 * cConst ^ 2 = 18 * I := by
    rw [cConst_sq]
    ring
  calc 5 * ((x ^ 2 + 2) * w ^ 2 + I * (2 * x ^ 2 + 1)) ^ 2 - 18 * I * x ^ 2 * w ^ 2
      = 5 * ((x ^ 2 + 2) * w ^ 2 + I * (2 * x ^ 2 + 1)) ^ 2 - 5 * cConst ^ 2 * x ^ 2 * w ^ 2 := by
        rw [← h5c]
    _ = 5 * (((x ^ 2 + 2) * w ^ 2 - cConst * x * w + I * (2 * x ^ 2 + 1)) *
             ((x ^ 2 + 2) * w ^ 2 + cConst * x * w + I * (2 * x ^ 2 + 1))) := by
        ring

/-- Every solution of the elimination equation satisfies one of the two quadratic equations (2.1). -/
theorem quadratic_dichotomy (x w : ℂ)
    (h : 5 * ((x ^ 2 + 2) * w ^ 2 + I * (2 * x ^ 2 + 1)) ^ 2 = 18 * I * x ^ 2 * w ^ 2) :
    (x ^ 2 + 2) * w ^ 2 + I * (2 * x ^ 2 + 1) = cConst * x * w ∨
    (x ^ 2 + 2) * w ^ 2 + I * (2 * x ^ 2 + 1) = -cConst * x * w := by
  have h0 : 5 * (((x ^ 2 + 2) * w ^ 2 - cConst * x * w + I * (2 * x ^ 2 + 1)) *
      ((x ^ 2 + 2) * w ^ 2 + cConst * x * w + I * (2 * x ^ 2 + 1))) = 0 := by
    rw [← elimination_factors_pointwise, h, sub_self]
  have hmul : ((x ^ 2 + 2) * w ^ 2 - cConst * x * w + I * (2 * x ^ 2 + 1)) *
      ((x ^ 2 + 2) * w ^ 2 + cConst * x * w + I * (2 * x ^ 2 + 1)) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hmul with h1 | h2
  · left; linear_combination h1
  · right; linear_combination h2

/-! ### Polynomial factorization and irreducibility over `ℂ(X) = RatFunc ℂ` -/

/-- Constant embedding `ℂ → ℂ(X)`. -/
def cRF (z : ℂ) : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C z)

/-- The coordinate `x` in the rational function field `ℂ(X)`. -/
def xRF : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X

/-- The leading coefficient `x² + 2` in `ℂ(X)`. -/
def coeffA : RatFunc ℂ := xRF ^ 2 + 2

/-- The constant coefficient `i (2x² + 1)` in `ℂ(X)`. -/
def coeffC : RatFunc ℂ := cRF I * (2 * xRF ^ 2 + 1)

/-- The linear coefficient `c x` in `ℂ(X)`. -/
def coeffB : RatFunc ℂ := cRF cConst * xRF

/-- The plus-branch quadratic `(x² + 2) W² - c x W + i (2x² + 1)` over `ℂ(X)`. -/
def polyPlus : Polynomial (RatFunc ℂ) :=
  Polynomial.C coeffA * Polynomial.X ^ 2 -
    Polynomial.C coeffB * Polynomial.X + Polynomial.C coeffC

/-- The minus-branch quadratic `(x² + 2) W² + c x W + i (2x² + 1)` over `ℂ(X)`. -/
def polyMinus : Polynomial (RatFunc ℂ) :=
  Polynomial.C coeffA * Polynomial.X ^ 2 +
    Polynomial.C coeffB * Polynomial.X + Polynomial.C coeffC

/-- The quartic elimination polynomial `5 ((x²+2) W² + i(2x²+1))² - 18i x² W²` over `ℂ(X)`. -/
def polyQuartic : Polynomial (RatFunc ℂ) :=
  Polynomial.C (5 : RatFunc ℂ) *
      (Polynomial.C coeffA * Polynomial.X ^ 2 + Polynomial.C coeffC) ^ 2 -
    Polynomial.C (cRF (18 * I) * xRF ^ 2) * Polynomial.X ^ 2

private lemma algebraMap_poly_eq_zero_iff (p : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p = 0 ↔ p = 0 := by
  constructor
  · intro h
    exact (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)) (by simpa using h)
  · rintro rfl; simp

theorem coeffA_ne_zero : coeffA ≠ 0 := by
  unfold coeffA xRF
  have h : algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X ^ 2 + 2 =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ 2 + Polynomial.C 2) := by
    simp [map_add, map_pow, map_ofNat]
  rw [h, ne_eq, algebraMap_poly_eq_zero_iff]
  intro hc
  have h0 := congrArg (fun p => p.eval 0) hc
  simp at h0

theorem coeffB_ne_zero : coeffB ≠ 0 := by
  unfold coeffB cRF xRF
  rw [← map_mul, ne_eq, algebraMap_poly_eq_zero_iff]
  intro hc
  have h1 := congrArg (fun p => p.eval 1) hc
  simp [cConst_ne_zero] at h1

/-- Exact polynomial factorization `polyQuartic = 5 * polyPlus * polyMinus` in `ℂ(X)[W]`. -/
theorem polyQuartic_eq_mul :
    polyQuartic = Polynomial.C (5 : RatFunc ℂ) * polyPlus * polyMinus := by
  unfold polyQuartic polyPlus polyMinus coeffB
  have h5c : (5 : RatFunc ℂ) * (cRF cConst) ^ 2 = cRF (18 * I) := by
    unfold cRF
    have h5 : (5 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C 5) := by
      simp [map_ofNat]
    rw [h5, ← map_pow, ← map_mul, ← map_pow, ← map_mul]
    congr 2
    rw [cConst_sq]
    ring
  calc Polynomial.C (5 : RatFunc ℂ) *
          (Polynomial.C coeffA * Polynomial.X ^ 2 + Polynomial.C coeffC) ^ 2 -
        Polynomial.C (cRF (18 * I) * xRF ^ 2) * Polynomial.X ^ 2
      = Polynomial.C (5 : RatFunc ℂ) *
          (Polynomial.C coeffA * Polynomial.X ^ 2 + Polynomial.C coeffC) ^ 2 -
        Polynomial.C ((5 : RatFunc ℂ) * (cRF cConst) ^ 2 * xRF ^ 2) * Polynomial.X ^ 2 := by
          rw [h5c]
    _ = Polynomial.C (5 : RatFunc ℂ) *
          (Polynomial.C coeffA * Polynomial.X ^ 2 -
            Polynomial.C (cRF cConst * xRF) * Polynomial.X + Polynomial.C coeffC) *
          (Polynomial.C coeffA * Polynomial.X ^ 2 +
            Polynomial.C (cRF cConst * xRF) * Polynomial.X + Polynomial.C coeffC) := by
          simp only [map_mul, map_pow]
          ring

/-- Helper: degree of `a W² + b W + d` is `2` when `a ≠ 0`. -/
private lemma natDegree_quadratic {K : Type*} [Field K] (a b d : K) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C d).natDegree = 2 := by
  have h1 : (Polynomial.C a * Polynomial.X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul_X_pow 2 a ha]
  have hlt : (Polynomial.C b * Polynomial.X + Polynomial.C d).natDegree < 2 := by
    calc (Polynomial.C b * Polynomial.X + Polynomial.C d).natDegree
        ≤ max (Polynomial.C b * Polynomial.X).natDegree (Polynomial.C d).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max 1 0 := by
          apply max_le_max
          · by_cases hb : b = 0
            · simp [hb]
            · simp [Polynomial.natDegree_C_mul_X b hb]
          · simp
      _ < 2 := by norm_num
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
  exact h1

theorem polyPlus_natDegree : polyPlus.natDegree = 2 := by
  have heq : polyPlus =
      Polynomial.C coeffA * Polynomial.X ^ 2 + Polynomial.C (-coeffB) * Polynomial.X +
        Polynomial.C coeffC := by
    unfold polyPlus; simp [sub_eq_add_neg]
  rw [heq]
  exact natDegree_quadratic coeffA (-coeffB) coeffC coeffA_ne_zero

theorem polyMinus_natDegree : polyMinus.natDegree = 2 := by
  exact natDegree_quadratic coeffA coeffB coeffC coeffA_ne_zero

/-- The two quadratic factors are distinct (not even scalar multiples / associates). -/
theorem polyPlus_not_associated_polyMinus : ¬ Associated polyPlus polyMinus := by
  rintro ⟨u, hu⟩
  have hdeg : polyPlus.natDegree = 2 := polyPlus_natDegree
  have hdeg' : polyMinus.natDegree = 2 := polyMinus_natDegree
  have hu_isUnit : IsUnit (u : Polynomial (RatFunc ℂ)) := u.isUnit
  rcases Polynomial.isUnit_iff.mp hu_isUnit with ⟨c, hc_unit, huc⟩
  have h2 := congrArg (fun p => p.coeff 2) hu
  have h1 := congrArg (fun p => p.coeff 1) hu
  rw [← huc] at h2 h1
  have hp2 : polyPlus.coeff 2 = coeffA := by
    unfold polyPlus
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hm2 : polyMinus.coeff 2 = coeffA := by
    unfold polyMinus
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hp1 : polyPlus.coeff 1 = -coeffB := by
    unfold polyPlus
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hm1 : polyMinus.coeff 1 = coeffB := by
    unfold polyMinus
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp only [Polynomial.coeff_mul_C, hp2, hm2, hp1, hm1] at h2 h1
  have hc1 : c = 1 := by
    have : coeffA * (c - 1) = 0 := by linear_combination h2
    have := (mul_eq_zero.mp this).resolve_left coeffA_ne_zero
    linear_combination this
  rw [hc1, mul_one] at h1
  have h2b : (2 : RatFunc ℂ) * coeffB = 0 := by linear_combination -h1
  have h2ne : (2 : RatFunc ℂ) ≠ 0 := by norm_num
  exact coeffB_ne_zero ((mul_eq_zero.mp h2b).resolve_left h2ne)

theorem polyPlus_ne_polyMinus : polyPlus ≠ polyMinus := by
  intro h
  exact polyPlus_not_associated_polyMinus (by rw [h])

/-- The common polynomial discriminant `D(X) = -(2i/5)(5X² + 4)(4X² + 5) ∈ ℂ[X]`. -/
def discPoly : Polynomial ℂ :=
  Polynomial.C (-(2 * I / 5)) * (Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 4) *
    (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 5)

/-- The discriminant `b² - 4 a c` of both `polyPlus` and `polyMinus` equals `discPoly` in `ℂ(X)`. -/
theorem disc_eq_algebraMap :
    coeffB ^ 2 - 4 * coeffA * coeffC =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) discPoly := by
  unfold coeffA coeffB coeffC discPoly
  have hbc : cRF cConst ^ 2 = cRF (18 * I / 5) := by
    unfold cRF
    rw [← map_pow, ← map_pow, cConst_sq]
  have hl : (cRF cConst * xRF) ^ 2 - 4 * (xRF ^ 2 + 2) * (cRF I * (2 * xRF ^ 2 + 1)) =
      cRF (18 * I / 5) * xRF ^ 2 - 4 * cRF I * (xRF ^ 2 + 2) * (2 * xRF ^ 2 + 1) := by
    rw [mul_pow, hbc]; ring
  rw [hl]
  unfold cRF xRF
  have h4 : (4 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C 4) := by
    simp [map_ofNat]
  have h2 : (2 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C 2) := by
    simp [map_ofNat]
  have h1 : (1 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C 1) := by
    simp
  rw [h4, h2, h1]
  simp only [← map_pow, ← map_mul, ← map_add, ← map_sub]
  congr 1
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- The simple root `α = 2i / √5` of `5X² + 4`. -/
def alphaRoot : ℂ :=
  2 * I / ((Real.sqrt 5 : ℝ) : ℂ)

lemma sqrt5_complex_sq : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

lemma sqrt5_complex_ne_zero : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hs := sqrt5_complex_sq
  rw [h] at hs
  norm_num at hs

lemma alphaRoot_sq : alphaRoot ^ 2 = -4 / 5 := by
  unfold alphaRoot
  rw [div_pow, mul_pow, I_sq, sqrt5_complex_sq]
  ring

lemma alphaRoot_ne_zero : alphaRoot ≠ 0 := by
  unfold alphaRoot
  exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) sqrt5_complex_ne_zero

/-- `discPoly` has root multiplicity `1` at `α = 2i / √5`. -/
theorem discPoly_rootMultiplicity_alphaRoot :
    discPoly.rootMultiplicity alphaRoot = 1 := by
  have hfac : Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 4 =
      (Polynomial.X - Polynomial.C alphaRoot) *
        (Polynomial.C 5 * (Polynomial.X + Polynomial.C alphaRoot)) := by
    have h5a : Polynomial.C 5 * Polynomial.C alphaRoot ^ 2 = Polynomial.C (-4) := by
      rw [← map_pow, ← map_mul, alphaRoot_sq]
      congr 1; ring
    calc Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 4
        = Polynomial.C 5 * Polynomial.X ^ 2 - Polynomial.C 5 * Polynomial.C alphaRoot ^ 2 := by
          rw [h5a, map_neg, sub_neg_eq_add]
      _ = (Polynomial.X - Polynomial.C alphaRoot) *
            (Polynomial.C 5 * (Polynomial.X + Polynomial.C alphaRoot)) := by ring
  let R : Polynomial ℂ :=
    Polynomial.C (-(2 * I / 5)) *
      (Polynomial.C 5 * (Polynomial.X + Polynomial.C alphaRoot)) *
      (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 5)
  have hD : discPoly = (Polynomial.X - Polynomial.C alphaRoot) * R := by
    unfold discPoly
    rw [hfac]
    ring
  have hReval : R.eval alphaRoot ≠ 0 := by
    simp only [R, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, alphaRoot_sq]
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply neg_ne_zero.mpr
        exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (by norm_num)
      · apply mul_ne_zero (by norm_num)
        have : alphaRoot + alphaRoot = 2 * alphaRoot := by ring
        rw [this]
        exact mul_ne_zero (by norm_num) alphaRoot_ne_zero
    · have : (4 : ℂ) * (-4 / 5) + 5 = 9 / 5 := by ring
      rw [this]
      norm_num
  have hRne : R ≠ 0 := by
    intro hR
    rw [hR, Polynomial.eval_zero] at hReval
    exact hReval rfl
  have hXne : (Polynomial.X - Polynomial.C alphaRoot) ≠ 0 := Polynomial.X_sub_C_ne_zero alphaRoot
  have hRmult : R.rootMultiplicity alphaRoot = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hReval)
  rw [hD, Polynomial.rootMultiplicity_mul (mul_ne_zero hXne hRne),
    Polynomial.rootMultiplicity_X_sub_C_self, hRmult, add_zero]

/-- `discPoly` is not a square in `ℂ(X)`. -/
theorem discPoly_not_square_ratFunc :
    ∀ s : RatFunc ℂ, s ^ 2 ≠ algebraMap (Polynomial ℂ) (RatFunc ℂ) discPoly := by
  intro s hs
  rcases IsFractionRing.div_surjective (A := Polynomial ℂ) s with ⟨p, q, hq_mem, rfl⟩
  have hq_ne : (q : Polynomial ℂ) ≠ 0 := nonZeroDivisors.ne_zero hq_mem
  have hq_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
    mt (algebraMap_poly_eq_zero_iff q).mp hq_ne
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hq_rf)] at hs
  rw [← map_pow, ← map_pow, ← map_mul] at hs
  have hpoly : p ^ 2 = discPoly * q ^ 2 :=
    IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) hs
  have hDne : discPoly ≠ 0 := by
    intro h0
    have hmul := discPoly_rootMultiplicity_alphaRoot
    rw [h0, Polynomial.rootMultiplicity_zero] at hmul
    norm_num at hmul
  have hpne : p ≠ 0 := by
    intro hp0
    rw [hp0, zero_pow (by norm_num)] at hpoly
    exact mul_ne_zero hDne (pow_ne_zero 2 hq_ne) hpoly.symm
  have hrm := congrArg (fun f : Polynomial ℂ => f.rootMultiplicity alphaRoot) hpoly
  rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hpne hpne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hDne (pow_ne_zero 2 hq_ne)),
    sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hq_ne hq_ne),
    discPoly_rootMultiplicity_alphaRoot] at hrm
  omega

/-- General criterion: a quadratic `a W² + b W + d` over a field of characteristic `≠ 2`
with `a ≠ 0` is irreducible whenever `b² - 4ad` is not a square. -/
private lemma irreducible_quadratic_of_disc_not_square {K : Type*} [Field K] [CharZero K]
    (a b d : K) (ha : a ≠ 0) (hdisc : ∀ s : K, s ^ 2 ≠ b ^ 2 - 4 * a * d) :
    Irreducible (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C d) := by
  set P := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C d
  have hdeg : P.natDegree = 2 := natDegree_quadratic a b d ha
  have hnoroot : ∀ r : K, P.eval r ≠ 0 := by
    intro r hr
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at hr
    apply hdisc (2 * a * r + b)
    linear_combination 4 * a * hr
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := by
      rintro rfl; simp at hfg; rw [hfg] at hdeg; simp at hdeg
    have hg0 : g ≠ 0 := by
      rintro rfl; simp at hfg; rw [hfg] at hdeg; simp at hdeg
    have hsum : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
    by_cases hf : f.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hf0, hf]; rfl)
    · by_cases hg : g.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hg0, hg]; rfl)
      · exfalso
        have hf1 : f.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hf0, hf1]; rfl)
        have hPr : P.eval r = 0 := by
          rw [hfg, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
        exact hnoroot r hPr

/-- The plus-branch quadratic `polyPlus` is irreducible over `ℂ(X)`. -/
theorem polyPlus_irreducible : Irreducible polyPlus := by
  have heq : polyPlus =
      Polynomial.C coeffA * Polynomial.X ^ 2 + Polynomial.C (-coeffB) * Polynomial.X +
        Polynomial.C coeffC := by
    unfold polyPlus; simp [sub_eq_add_neg]
  rw [heq]
  apply irreducible_quadratic_of_disc_not_square coeffA (-coeffB) coeffC coeffA_ne_zero
  intro s
  rw [neg_sq, disc_eq_algebraMap]
  exact discPoly_not_square_ratFunc s

/-- The minus-branch quadratic `polyMinus` is irreducible over `ℂ(X)`. -/
theorem polyMinus_irreducible : Irreducible polyMinus := by
  apply irreducible_quadratic_of_disc_not_square coeffA coeffB coeffC coeffA_ne_zero
  intro s
  rw [disc_eq_algebraMap]
  exact discPoly_not_square_ratFunc s

/-- Any element `w` in a field extension of `ℂ(X)` annihilated by `polyPlus` has
minimal polynomial of degree `2`, hence `[ℂ(X)(w) : ℂ(X)] = 2`. -/
theorem finrank_adjoin_eq_two_of_polyPlus {E : Type*} [Field E] [Algebra (RatFunc ℂ) E]
    (w : E) (hw : Polynomial.aeval w polyPlus = 0) :
    Module.finrank (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ) ({w} : Set E)) = 2 := by
  have hirr : Irreducible polyPlus := polyPlus_irreducible
  have hlc : polyPlus.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  let Pmonic := Polynomial.C polyPlus.leadingCoeff⁻¹ * polyPlus
  have hmonic : Pmonic.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hu : IsUnit (Polynomial.C polyPlus.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
  have hassoc : Associated polyPlus Pmonic := ⟨hu.unit, by simp [Pmonic, mul_comm]⟩
  have hPmonic_irr : Irreducible Pmonic := hassoc.irreducible hirr
  have hPmonic_eval : Polynomial.aeval w Pmonic = 0 := by
    simp [Pmonic, hw]
  have hmin : minpoly (RatFunc ℂ) w = Pmonic :=
    (minpoly.eq_of_irreducible_of_monic hPmonic_irr hPmonic_eval hmonic).symm
  have hint : IsIntegral (RatFunc ℂ) w := ⟨Pmonic, hmonic, hPmonic_eval⟩
  rw [IntermediateField.adjoin.finrank hint, hmin]
  have hdeg : Pmonic.natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
    exact polyPlus_natDegree
  exact hdeg

/-- Any element `w` in a field extension of `ℂ(X)` annihilated by `polyMinus` has
minimal polynomial of degree `2`, hence `[ℂ(X)(w) : ℂ(X)] = 2`. -/
theorem finrank_adjoin_eq_two_of_polyMinus {E : Type*} [Field E] [Algebra (RatFunc ℂ) E]
    (w : E) (hw : Polynomial.aeval w polyMinus = 0) :
    Module.finrank (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ) ({w} : Set E)) = 2 := by
  have hirr : Irreducible polyMinus := polyMinus_irreducible
  have hlc : polyMinus.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  let Pmonic := Polynomial.C polyMinus.leadingCoeff⁻¹ * polyMinus
  have hmonic : Pmonic.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hu : IsUnit (Polynomial.C polyMinus.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
  have hassoc : Associated polyMinus Pmonic := ⟨hu.unit, by simp [Pmonic, mul_comm]⟩
  have hPmonic_irr : Irreducible Pmonic := hassoc.irreducible hirr
  have hPmonic_eval : Polynomial.aeval w Pmonic = 0 := by
    simp [Pmonic, hw]
  have hmin : minpoly (RatFunc ℂ) w = Pmonic :=
    (minpoly.eq_of_irreducible_of_monic hPmonic_irr hPmonic_eval hmonic).symm
  have hint : IsIntegral (RatFunc ℂ) w := ⟨Pmonic, hmonic, hPmonic_eval⟩
  rw [IntermediateField.adjoin.finrank hint, hmin]
  have hdeg : Pmonic.natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
    exact polyMinus_natDegree
  exact hdeg

/-! ### Explicit evaluation at `x = 1` and the two orbits `{u, -v}` and `{-u, v}` -/

/-- `u = (2 - i) / √5`. -/
def uOut : ℂ := (2 - I) / ((Real.sqrt 5 : ℝ) : ℂ)

/-- `v = (1 - 2i) / √5`. -/
def vOut : ℂ := (1 - 2 * I) / ((Real.sqrt 5 : ℝ) : ℂ)

theorem uOut_norm : ‖uOut‖ = 1 := by
  unfold uOut
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5)]
  have hnum : ‖(2 : ℂ) - I‖ = Real.sqrt 5 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp
    norm_num
  rw [hnum, div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]

theorem vOut_norm : ‖vOut‖ = 1 := by
  unfold vOut
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5)]
  have hnum : ‖(1 : ℂ) - 2 * I‖ = Real.sqrt 5 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp
    norm_num
  rw [hnum, div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- At `x = 1`, `A(1) = 1`, `B(1) = 1`, and `C(1) = u²`. -/
theorem maps_at_one : mapA 1 = 1 ∧ mapB 1 = 1 ∧ mapC 1 = uOut ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mapA; norm_num
  · unfold mapB; norm_num
  · unfold mapC uOut
    rw [div_pow, sqrt5_complex_sq]
    have hden : (2 : ℂ) + I * 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    rw [div_eq_div_iff hden (by norm_num : (5 : ℂ) ≠ 0)]
    have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    ring_nf
    rw [hI3, I_sq]
    ring

/-- The four outputs `u, -v, -u, v` at `x = 1` are pairwise distinct. -/
theorem four_outputs_distinct :
    uOut ≠ -vOut ∧ uOut ≠ -uOut ∧ uOut ≠ vOut ∧
    -vOut ≠ -uOut ∧ -vOut ≠ vOut ∧ -uOut ≠ vOut := by
  have hs := sqrt5_complex_ne_zero
  have hre_u : ((Real.sqrt 5 : ℝ) : ℂ) * uOut = 2 - I := by
    unfold uOut; exact mul_div_cancel₀ _ hs
  have hre_v : ((Real.sqrt 5 : ℝ) : ℂ) * vOut = 1 - 2 * I := by
    unfold vOut; exact mul_div_cancel₀ _ hs
  have check : ∀ a b : ℂ, ((Real.sqrt 5 : ℝ) : ℂ) * a ≠ ((Real.sqrt 5 : ℝ) : ℂ) * b → a ≠ b :=
    fun a b h hab => h (by rw [hab])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply check; rw [mul_neg, hre_u, hre_v]
    intro h; have := congrArg Complex.re h; simp at this; norm_num at this
  · apply check; rw [mul_neg, hre_u]
    intro h; have := congrArg Complex.re h; simp at this; norm_num at this
  · apply check; rw [hre_u, hre_v]
    intro h; have := congrArg Complex.re h; simp at this
  · apply check; rw [mul_neg, mul_neg, hre_u, hre_v]
    intro h; have := congrArg Complex.re h; simp at this
  · apply check; rw [mul_neg, hre_v]
    intro h; have := congrArg Complex.re h; simp at this; norm_num at this
  · apply check; rw [mul_neg, hre_u, hre_v]
    intro h; have := congrArg Complex.re h; simp at this; norm_num at this

/-- At `x = 1`, the plus-branch quadratic factors as `3 (w - u)(w + v)`. -/
theorem plus_branch_at_one (w : ℂ) :
    ((1 : ℂ) ^ 2 + 2) * w ^ 2 - cConst * 1 * w + I * (2 * (1 : ℂ) ^ 2 + 1) =
      3 * (w - uOut) * (w + vOut) := by
  unfold cConst uOut vOut
  have hs := sqrt5_complex_ne_zero
  have h5 := sqrt5_complex_sq
  have hsum : (2 - I) / ((Real.sqrt 5 : ℝ) : ℂ) - (1 - 2 * I) / ((Real.sqrt 5 : ℝ) : ℂ) =
      (1 + I) / ((Real.sqrt 5 : ℝ) : ℂ) := by
    rw [← sub_div]; congr 1; ring
  have hprod : ((2 - I) / ((Real.sqrt 5 : ℝ) : ℂ)) * ((1 - 2 * I) / ((Real.sqrt 5 : ℝ) : ℂ)) =
      -I := by
    rw [div_mul_div_comm, ← sq, h5]
    have hnum : (2 - I) * (1 - 2 * I) = -5 * I := by
      ring_nf; rw [I_sq]; ring
    rw [hnum]; ring
  calc ((1 : ℂ) ^ 2 + 2) * w ^ 2 - 3 * (1 + I) / ((Real.sqrt 5 : ℝ) : ℂ) * 1 * w +
        I * (2 * (1 : ℂ) ^ 2 + 1)
      = 3 * (w ^ 2 - ((1 + I) / ((Real.sqrt 5 : ℝ) : ℂ)) * w + I) := by ring
    _ = 3 * (w ^ 2 - ((2 - I) / ((Real.sqrt 5 : ℝ) : ℂ) -
          (1 - 2 * I) / ((Real.sqrt 5 : ℝ) : ℂ)) * w -
          ((2 - I) / ((Real.sqrt 5 : ℝ) : ℂ)) * ((1 - 2 * I) / ((Real.sqrt 5 : ℝ) : ℂ))) := by
        rw [hsum, hprod]; ring
    _ = 3 * (w - (2 - I) / ((Real.sqrt 5 : ℝ) : ℂ)) *
          (w + (1 - 2 * I) / ((Real.sqrt 5 : ℝ) : ℂ)) := by ring

/-- At `x = 1`, the minus-branch quadratic factors as `3 (w + u)(w - v)`. -/
theorem minus_branch_at_one (w : ℂ) :
    ((1 : ℂ) ^ 2 + 2) * w ^ 2 + cConst * 1 * w + I * (2 * (1 : ℂ) ^ 2 + 1) =
      3 * (w + uOut) * (w - vOut) := by
  have h := plus_branch_at_one (-w)
  calc ((1 : ℂ) ^ 2 + 2) * w ^ 2 + cConst * 1 * w + I * (2 * (1 : ℂ) ^ 2 + 1)
      = ((1 : ℂ) ^ 2 + 2) * (-w) ^ 2 - cConst * 1 * (-w) + I * (2 * (1 : ℂ) ^ 2 + 1) := by ring
    _ = 3 * (-w - uOut) * (-w + vOut) := h
    _ = 3 * (w + uOut) * (w - vOut) := by ring

/-- Root sets at `x = 1`: `u` and `-v` are the exact roots of the plus branch;
`-u` and `v` are the exact roots of the minus branch. -/
theorem roots_at_one_iff (w : ℂ) :
    (((1 : ℂ) ^ 2 + 2) * w ^ 2 - cConst * 1 * w + I * (2 * (1 : ℂ) ^ 2 + 1) = 0 ↔
      w = uOut ∨ w = -vOut) ∧
    (((1 : ℂ) ^ 2 + 2) * w ^ 2 + cConst * 1 * w + I * (2 * (1 : ℂ) ^ 2 + 1) = 0 ↔
      w = -uOut ∨ w = vOut) := by
  constructor
  · rw [plus_branch_at_one]
    simp [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · rw [minus_branch_at_one]
    simp [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

end

end MobiusLifts.ExampleSplit
