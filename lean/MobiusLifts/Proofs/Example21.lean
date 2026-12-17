/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.Example21
public import MobiusLifts.Defs.CircleLine
public import MobiusLifts.Proofs.ExampleSplit
public import MobiusLifts.Proofs.ExampleSplitMonodromy
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Example 2.1 and Figure 1: Statements-Adapter Module

Wires `ExampleSplit` and `ExampleSplitMonodromy` to the exact signatures of Section 2
and Figure 1 in `MobiusLifts.Paper.Statements` (`C08a`--`C08h`), plus the loop-separation
theorems `example_2_1_continuation_stays_in_plus_orbit` and
`example_2_1_continuation_stays_in_minus_orbit`.
-/

@[expose] public section

namespace MobiusLifts

open Complex Set Polynomial

noncomputable section

private lemma dpMap_evalC_eq_dpMobius (b : Complex.UnitDisc) (s : ℂ) :
    (DiskAut.dpMap b).evalC s = ExampleSplit.dpMobius (b : ℂ) s := by
  unfold DiskAut.dpMap DiskAut.evalC ExampleSplit.dpMobius
  simp only [Circle.coe_one, one_mul]
  change (s + starRingEnd ℂ (b : ℂ)) / (1 + starRingEnd ℂ (starRingEnd ℂ (b : ℂ)) * s) =
    (s + starRingEnd ℂ (b : ℂ)) / (1 + (b : ℂ) * s)
  simp

private lemma mapA_evalC_eq (s : ℂ) : Example21.mapA.evalC s = ExampleSplit.mapA s := by
  rw [Example21.mapA, dpMap_evalC_eq_dpMobius]
  change ExampleSplit.dpMobius (1 / 2 : ℂ) s = ExampleSplit.mapA s
  exact (ExampleSplit.mapA_eq_dpMobius s).symm

private lemma mapB_evalC_eq (s : ℂ) : Example21.mapB.evalC s = ExampleSplit.mapB s := by
  rw [Example21.mapB, dpMap_evalC_eq_dpMobius]
  change ExampleSplit.dpMobius (-1 / 4 : ℂ) s = ExampleSplit.mapB s
  exact (ExampleSplit.mapB_eq_dpMobius s).symm

private lemma mapC_evalC_eq (s : ℂ) : Example21.mapC.evalC s = ExampleSplit.mapC s := by
  rw [Example21.mapC, dpMap_evalC_eq_dpMobius]
  change ExampleSplit.dpMobius (Complex.I / 2 : ℂ) s = ExampleSplit.mapC s
  exact (ExampleSplit.mapC_eq_dpMobius s).symm

private lemma constC_eq : Example21.constC = ExampleSplit.cConst := rfl
private lemma rootU_eq : Example21.rootU = ExampleSplit.uOut := rfl
private lemma rootV_eq : Example21.rootV = ExampleSplit.vOut := rfl

private lemma ratFuncX_eq : (RatFunc.X : RatFunc ℂ) = ExampleSplit.xRF := by
  rfl

private lemma ratFuncC_eq (z : ℂ) : (RatFunc.C z : RatFunc ℂ) = ExampleSplit.cRF z := by
  rfl

private lemma quadPlus_eq : Example21.quadPlus = ExampleSplit.polyPlus := by
  unfold Example21.quadPlus ExampleSplit.polyPlus ExampleSplit.coeffA ExampleSplit.coeffB
    ExampleSplit.coeffC
  rw [ratFuncX_eq, ratFuncC_eq, ratFuncC_eq, constC_eq]

private lemma quadMinus_eq : Example21.quadMinus = ExampleSplit.polyMinus := by
  unfold Example21.quadMinus ExampleSplit.polyMinus ExampleSplit.coeffA ExampleSplit.coeffB
    ExampleSplit.coeffC
  rw [ratFuncX_eq, ratFuncC_eq, ratFuncC_eq, constC_eq]

/-- Proved `example_2_1_dp_formula_31`. -/
theorem example_2_1_dp_formula_31_proved :
    Example21.dpFormula31 [2, 4, 2] = 4 := by
  simp only [Example21.dpFormula31]
  norm_num

/-- Proved `example_2_1_maps`. -/
theorem example_2_1_maps_proved (s : ℂ) :
    (s + 2 ≠ 0 → Example21.mapA.evalC s = (2 * s + 1) / (s + 2)) ∧
    (4 - s ≠ 0 → Example21.mapB.evalC s = (4 * s - 1) / (4 - s)) ∧
    (2 + Complex.I * s ≠ 0 → Example21.mapC.evalC s = (2 * s - Complex.I) / (2 + Complex.I * s)) := by
  refine ⟨fun _ => mapA_evalC_eq s, fun _ => mapB_evalC_eq s, fun _ => mapC_evalC_eq s⟩

/-- Proved `example_2_1_elimination`. -/
theorem example_2_1_elimination_proved (x t w : ℂ)
    (h1 : x ^ 2 + 2 ≠ 0) (h2 : 4 * x ^ 2 + 5 ≠ 0)
    (h3 : 2 + Complex.I * t ≠ 0) (h4 : 2 - Complex.I * w ^ 2 ≠ 0)
    (ht : t ^ 2 = Example21.mapB.evalC ((Example21.mapA.evalC (x ^ 2)) ^ 2))
    (hw : w ^ 2 = Example21.mapC.evalC t) :
    t ^ 2 = x ^ 2 * (5 * x ^ 2 + 4) / (4 * x ^ 2 + 5) ∧
    t = (2 * w ^ 2 + Complex.I) / (2 - Complex.I * w ^ 2) ∧
    5 * ((x ^ 2 + 2) * w ^ 2 + Complex.I * (2 * x ^ 2 + 1)) ^ 2 =
      18 * Complex.I * x ^ 2 * w ^ 2 ∧
    (Example21.factorPlusC x w = 0 ∨ Example21.factorMinusC x w = 0) := by
  rw [mapA_evalC_eq, mapB_evalC_eq] at ht
  rw [mapC_evalC_eq] at hw
  have htsq : t ^ 2 = x ^ 2 * (5 * x ^ 2 + 4) / (4 * x ^ 2 + 5) :=
    ht.trans (ExampleSplit.mapB_mapA_sq x h1 h2)
  have hteq : t = (2 * w ^ 2 + Complex.I) / (2 - Complex.I * w ^ 2) :=
    ExampleSplit.solve_t_of_mapC t w h3 h4 hw
  have helim : 5 * ((x ^ 2 + 2) * w ^ 2 + Complex.I * (2 * x ^ 2 + 1)) ^ 2 =
      18 * Complex.I * x ^ 2 * w ^ 2 :=
    ExampleSplit.elimination_identity_pointwise x t w h2 h3 h4 htsq hw
  have hdich : Example21.factorPlusC x w = 0 ∨ Example21.factorMinusC x w = 0 := by
    unfold Example21.factorPlusC Example21.factorMinusC
    rw [constC_eq]
    rcases ExampleSplit.quadratic_dichotomy x w helim with hp | hm
    · left; linear_combination hp
    · right; linear_combination hm
  exact ⟨htsq, hteq, helim, hdich⟩

/-- Proved `example_2_1_quadratics_distinct_irreducible`. -/
theorem example_2_1_quadratics_distinct_irreducible_proved :
    Example21.quadPlus ≠ Example21.quadMinus ∧
    Irreducible Example21.quadPlus ∧
    Irreducible Example21.quadMinus ∧
    Module.finrank (RatFunc ℂ) (AdjoinRoot Example21.quadPlus) = 2 ∧
    Module.finrank (RatFunc ℂ) (AdjoinRoot Example21.quadMinus) = 2 := by
  rw [quadPlus_eq, quadMinus_eq]
  have hp_ne : ExampleSplit.polyPlus ≠ 0 := ExampleSplit.polyPlus_irreducible.ne_zero
  have hm_ne : ExampleSplit.polyMinus ≠ 0 := ExampleSplit.polyMinus_irreducible.ne_zero
  refine ⟨ExampleSplit.polyPlus_ne_polyMinus, ExampleSplit.polyPlus_irreducible,
    ExampleSplit.polyMinus_irreducible, ?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis hp_ne).finrank, AdjoinRoot.powerBasis_dim,
      ExampleSplit.polyPlus_natDegree]
  · rw [(AdjoinRoot.powerBasis hm_ne).finrank, AdjoinRoot.powerBasis_dim,
      ExampleSplit.polyMinus_natDegree]

/-- Proved `example_2_1_discriminant_not_square`. -/
theorem example_2_1_discriminant_not_square_proved :
    ¬ IsSquare ((5 * RatFunc.X ^ 2 + 4) / (4 * RatFunc.X ^ 2 + 5) : RatFunc ℂ) ∧
    ¬ IsSquare (-(2 * RatFunc.C Complex.I / 5) *
      (5 * RatFunc.X ^ 2 + 4) * (4 * RatFunc.X ^ 2 + 5) : RatFunc ℂ) ∧
    Polynomial.rootMultiplicity (2 * Complex.I / (Real.sqrt 5 : ℂ))
      (Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + 4) = 1 ∧
    Polynomial.rootMultiplicity (-(2 * Complex.I / (Real.sqrt 5 : ℂ)))
      (Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + 4) = 1 := by
  have hD_eq : (-(2 * RatFunc.C Complex.I / 5) *
      (5 * RatFunc.X ^ 2 + 4) * (4 * RatFunc.X ^ 2 + 5) : RatFunc ℂ) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) ExampleSplit.discPoly := by
    unfold ExampleSplit.discPoly
    rw [ratFuncX_eq, ratFuncC_eq]
    unfold ExampleSplit.xRF ExampleSplit.cRF
    have h2 : (2 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C 2) := by
      simp [map_ofNat]
    have h4 : (4 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C 4) := by
      simp [map_ofNat]
    have h5 : (5 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C 5) := by
      simp [map_ofNat]
    have hconst : -(2 * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C Complex.I) / 5) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C (-(2 * Complex.I / 5))) := by
      change -(2 * RatFunc.C Complex.I / 5) = RatFunc.C (-(2 * Complex.I / 5))
      simp only [map_neg, map_div₀, map_mul, map_ofNat]
    rw [hconst, h4, h5]
    simp only [← map_pow, ← map_mul, ← map_add]
  have hnotD : ¬ IsSquare (-(2 * RatFunc.C Complex.I / 5) *
      (5 * RatFunc.X ^ 2 + 4) * (4 * RatFunc.X ^ 2 + 5) : RatFunc ℂ) := by
    rintro ⟨s, hs⟩
    rw [hD_eq, ← sq] at hs
    exact ExampleSplit.discPoly_not_square_ratFunc s hs.symm
  have hnotRatio : ¬ IsSquare ((5 * RatFunc.X ^ 2 + 4) / (4 * RatFunc.X ^ 2 + 5) : RatFunc ℂ) := by
    rintro ⟨s, hs⟩
    have h4x5 : (4 * RatFunc.X ^ 2 + 5 : RatFunc ℂ) ≠ 0 := by
      have heq : (4 * RatFunc.X ^ 2 + 5 : RatFunc ℂ) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 5) := by
        rw [ratFuncX_eq]; unfold ExampleSplit.xRF
        simp only [map_add, map_mul, map_pow, map_ofNat]
      rw [heq]
      intro hc
      have h0 : Polynomial.C (4 : ℂ) * Polynomial.X ^ 2 + Polynomial.C 5 = 0 :=
        IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by rw [hc, map_zero])
      have := congrArg (fun p => p.eval 0) h0
      simp at this
    -- ((1 - I)/√5)^2 = -2I/5
    let lam : ℂ := (1 - Complex.I) / (Real.sqrt 5 : ℂ)
    have hlam_sq : lam ^ 2 = -(2 * Complex.I / 5) := by
      dsimp only [lam]
      rw [div_pow, ExampleSplit.sqrt5_complex_sq]
      ring_nf; rw [Complex.I_sq]; ring
    have hlam_rf : (RatFunc.C lam) ^ 2 = -(2 * RatFunc.C Complex.I / 5) := by
      rw [← map_pow, hlam_sq]
      simp only [map_neg, map_div₀, map_mul, map_ofNat]
    apply hnotD
    refine ⟨RatFunc.C lam * s * (4 * RatFunc.X ^ 2 + 5), ?_⟩
    rw [← sq] at hs
    have hmul : 5 * RatFunc.X ^ 2 + 4 = s ^ 2 * (4 * RatFunc.X ^ 2 + 5) := by
      exact (div_eq_iff h4x5).mp hs
    calc -(2 * RatFunc.C Complex.I / 5) * (5 * RatFunc.X ^ 2 + 4) * (4 * RatFunc.X ^ 2 + 5)
        = (RatFunc.C lam) ^ 2 * (s ^ 2 * (4 * RatFunc.X ^ 2 + 5)) * (4 * RatFunc.X ^ 2 + 5) := by
          rw [hlam_rf, hmul]
      _ = (RatFunc.C lam * s * (4 * RatFunc.X ^ 2 + 5)) *
          (RatFunc.C lam * s * (4 * RatFunc.X ^ 2 + 5)) := by ring
  have hfac_p : Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + 4 =
      (Polynomial.X - Polynomial.C ExampleSplit.alphaRoot) *
        (Polynomial.C 5 * (Polynomial.X + Polynomial.C ExampleSplit.alphaRoot)) := by
    have h5a : Polynomial.C (5 : ℂ) * Polynomial.C ExampleSplit.alphaRoot ^ 2 = Polynomial.C (-4) := by
      rw [← map_pow, ← map_mul, ExampleSplit.alphaRoot_sq]
      congr 1; ring
    have h4c : (4 : Polynomial ℂ) = Polynomial.C 4 := by rw [map_ofNat]
    rw [h4c]
    calc Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + Polynomial.C 4
        = Polynomial.C 5 * Polynomial.X ^ 2 - Polynomial.C 5 * Polynomial.C ExampleSplit.alphaRoot ^ 2 := by
          rw [h5a, map_neg, sub_neg_eq_add]
      _ = (Polynomial.X - Polynomial.C ExampleSplit.alphaRoot) *
            (Polynomial.C 5 * (Polynomial.X + Polynomial.C ExampleSplit.alphaRoot)) := by ring
  have hfac_m : Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + 4 =
      (Polynomial.X - Polynomial.C (-ExampleSplit.alphaRoot)) *
        (Polynomial.C 5 * (Polynomial.X - Polynomial.C ExampleSplit.alphaRoot)) := by
    rw [hfac_p, map_neg, sub_neg_eq_add]; ring
  have hmult_p : Polynomial.rootMultiplicity (2 * Complex.I / (Real.sqrt 5 : ℂ))
      (Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + 4) = 1 := by
    change Polynomial.rootMultiplicity ExampleSplit.alphaRoot _ = 1
    let R := Polynomial.C (5 : ℂ) * (Polynomial.X + Polynomial.C ExampleSplit.alphaRoot)
    have hReval : R.eval ExampleSplit.alphaRoot ≠ 0 := by
      simp only [R, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      have : ExampleSplit.alphaRoot + ExampleSplit.alphaRoot = 2 * ExampleSplit.alphaRoot := by ring
      rw [this]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) ExampleSplit.alphaRoot_ne_zero)
    have hRne : R ≠ 0 := fun h0 => hReval (by rw [h0, Polynomial.eval_zero])
    have hXne := Polynomial.X_sub_C_ne_zero ExampleSplit.alphaRoot
    have hRmult : R.rootMultiplicity ExampleSplit.alphaRoot = 0 :=
      Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hReval)
    rw [hfac_p, Polynomial.rootMultiplicity_mul (mul_ne_zero hXne hRne),
      Polynomial.rootMultiplicity_X_sub_C_self, hRmult, add_zero]
  have hmult_m : Polynomial.rootMultiplicity (-(2 * Complex.I / (Real.sqrt 5 : ℂ)))
      (Polynomial.C (5 : ℂ) * Polynomial.X ^ 2 + 4) = 1 := by
    change Polynomial.rootMultiplicity (-ExampleSplit.alphaRoot) _ = 1
    let R := Polynomial.C (5 : ℂ) * (Polynomial.X - Polynomial.C ExampleSplit.alphaRoot)
    have hReval : R.eval (-ExampleSplit.alphaRoot) ≠ 0 := by
      simp only [R, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      have : -ExampleSplit.alphaRoot - ExampleSplit.alphaRoot = -(2 * ExampleSplit.alphaRoot) := by
        ring
      rw [this]
      exact mul_ne_zero (by norm_num)
        (neg_ne_zero.mpr (mul_ne_zero (by norm_num) ExampleSplit.alphaRoot_ne_zero))
    have hRne : R ≠ 0 := fun h0 => hReval (by rw [h0, Polynomial.eval_zero])
    have hXne := Polynomial.X_sub_C_ne_zero (-ExampleSplit.alphaRoot)
    have hRmult : R.rootMultiplicity (-ExampleSplit.alphaRoot) = 0 :=
      Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hReval)
    rw [hfac_m, Polynomial.rootMultiplicity_mul (mul_ne_zero hXne hRne),
      Polynomial.rootMultiplicity_X_sub_C_self, hRmult, add_zero]
  exact ⟨hnotRatio, hnotD, hmult_p, hmult_m⟩

/-- `dpPrincipalLift m b` is a continuous level-`m` lift of `DiskAut.dpMap b`. -/
theorem dpPrincipalLift_isContinuousLift (m : ℕ+) (b : Complex.UnitDisc) :
    IsContinuousLift m (DiskAut.dpMap b) (Example21.dpPrincipalLift m b) := by
  have hre_pos : ∀ v : Circle, 0 < (1 + (b : ℂ) * (v : ℂ) ^ (m : ℕ)).re := by
    intro v
    have hnorm : ‖(b : ℂ) * (v : ℂ) ^ (m : ℕ)‖ < 1 := by
      rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
      exact b.norm_lt_one
    have hre_le : |((b : ℂ) * (v : ℂ) ^ (m : ℕ)).re| ≤ ‖(b : ℂ) * (v : ℂ) ^ (m : ℕ)‖ :=
      Complex.abs_re_le_norm _
    have hle := neg_abs_le ((b : ℂ) * (v : ℂ) ^ (m : ℕ)).re
    simp only [Complex.add_re, Complex.one_re]
    linarith
  constructor
  · unfold Example21.dpPrincipalLift
    have harg_cont : Continuous (fun v : Circle =>
        Complex.arg (1 + (b : ℂ) * (v : ℂ) ^ (m : ℕ))) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hf : ContinuousAt (fun u : Circle => 1 + (b : ℂ) * (u : ℂ) ^ (m : ℕ)) v := by
        fun_prop
      exact (Complex.continuousAt_arg (Or.inl (hre_pos v))).comp (f := fun u : Circle =>
        1 + (b : ℂ) * (u : ℂ) ^ (m : ℕ)) hf
    have hexp_cont : Continuous (fun v : Circle =>
        Circle.exp (-2 * Complex.arg (1 + (b : ℂ) * (v : ℂ) ^ (m : ℕ)) / (m : ℝ))) := by
      have harg_scaled : Continuous (fun v : Circle =>
          -2 * Complex.arg (1 + (b : ℂ) * (v : ℂ) ^ (m : ℕ)) / (m : ℝ)) :=
        (continuous_const.mul harg_cont).div_const _
      exact Continuous.subtype_mk (by fun_prop) _
    exact continuous_id.mul hexp_cont
  · intro v
    apply Circle.coe_injective
    unfold Example21.dpPrincipalLift
    rw [mul_pow, Circle.coe_mul, Circle.coe_pow, Circle.coe_pow, Circle.coe_exp,
      ← Complex.exp_nat_mul]
    set w : ℂ := 1 + (b : ℂ) * (v : ℂ) ^ (m : ℕ)
    have hw_ne : w ≠ 0 := by
      intro h0
      have hpos : 0 < w.re := hre_pos v
      rw [h0, Complex.zero_re] at hpos
      linarith
    have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
    have hmC : ((m : ℕ) : ℂ) * ((-2 * Complex.arg w / (m : ℝ) : ℝ) : ℂ) * Complex.I =
        ((-2 * Complex.arg w : ℝ) : ℂ) * Complex.I := by
      have hR : ((m : ℕ) : ℝ) * (-2 * Complex.arg w / (m : ℝ)) = -2 * Complex.arg w := by
        field_simp [hm_ne]
      have hC : ((m : ℕ) : ℂ) * ((-2 * Complex.arg w / (m : ℝ) : ℝ) : ℂ) =
          ((-2 * Complex.arg w : ℝ) : ℂ) := by
        exact_mod_cast hR
      rw [hC]
    rw [← mul_assoc, hmC]
    have hpolar := Complex.norm_mul_exp_arg_mul_I w
    have hconj_polar : starRingEnd ℂ w = (‖w‖ : ℂ) * Complex.exp (-(Complex.arg w : ℂ) * Complex.I) := by
      have hc := congrArg (starRingEnd ℂ) hpolar
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        mul_neg] at hc
      simpa [neg_mul] using hc.symm
    have hexp2 : Complex.exp (((-2 * Complex.arg w : ℝ) : ℂ) * Complex.I) = starRingEnd ℂ w / w := by
      rw [eq_div_iff hw_ne]
      calc Complex.exp (((-2 * Complex.arg w : ℝ) : ℂ) * Complex.I) * w
          = Complex.exp (((-2 * Complex.arg w : ℝ) : ℂ) * Complex.I) *
              ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by rw [hpolar]
        _ = (‖w‖ : ℂ) * (Complex.exp (((-2 * Complex.arg w : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by ring
        _ = (‖w‖ : ℂ) * Complex.exp (-(Complex.arg w : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = starRingEnd ℂ w := hconj_polar.symm
    rw [hexp2]
    change (v : ℂ) ^ (m : ℕ) * (starRingEnd ℂ w / w) = (DiskAut.dpMap b).evalC ((v : ℂ) ^ (m : ℕ))
    rw [dpMap_evalC_eq_dpMobius, ExampleSplit.dpMobius]
    have hv_conj : (v : ℂ) ^ (m : ℕ) * starRingEnd ℂ ((v : ℂ) ^ (m : ℕ)) = 1 := by
      rw [← Circle.coe_pow, mul_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
        Complex.ofReal_one]
    rw [← mul_div_assoc]
    congr 1
    dsimp only [w]
    simp only [map_add, map_one, map_mul]
    calc (v : ℂ) ^ (m : ℕ) * (1 + starRingEnd ℂ (b : ℂ) * starRingEnd ℂ ((v : ℂ) ^ (m : ℕ)))
        = (v : ℂ) ^ (m : ℕ) +
            starRingEnd ℂ (b : ℂ) * ((v : ℂ) ^ (m : ℕ) * starRingEnd ℂ ((v : ℂ) ^ (m : ℕ))) := by
          ring
      _ = (v : ℂ) ^ (m : ℕ) + starRingEnd ℂ (b : ℂ) := by rw [hv_conj, mul_one]

/-- Proved `example_2_1_fiber_at_one` (100% self-contained, including principal lifts of (0.1)). -/
theorem example_2_1_fiber_at_one_proved :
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
  have hd := ExampleSplit.four_outputs_distinct
  have hmaps := ExampleSplit.maps_at_one
  have hCneg1 : ExampleSplit.mapC (-1) = ExampleSplit.vOut ^ 2 := by
    unfold ExampleSplit.mapC ExampleSplit.vOut
    rw [div_pow, ExampleSplit.sqrt5_complex_sq]
    have hden : (2 : ℂ) + Complex.I * -1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [div_eq_div_iff hden (by norm_num : (5 : ℂ) ≠ 0)]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    ring_nf; rw [hI3, Complex.I_sq]; ring
  refine ⟨ExampleSplit.uOut_norm, ExampleSplit.vOut_norm, ?_, ?_, ?_, ?_,
    dpPrincipalLift_isContinuousLift 2 Example21.paramB1,
    dpPrincipalLift_isContinuousLift 4 Example21.paramB2,
    dpPrincipalLift_isContinuousLift 2 Example21.paramB3, ?_, ?_, ?_⟩
  · rw [rootU_eq, rootV_eq]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hd.2.2.2.2.1.symm]
    · simp [hd.2.2.2.2.2, hd.2.2.2.1.symm]
    · simp [hd.2.1, hd.2.2.1, hd.1]
  · intro w
    rw [mapA_evalC_eq, mapB_evalC_eq, hmaps.1, one_pow, hmaps.2.1, rootU_eq, rootV_eq]
    constructor
    · rintro ⟨t, ht, hw⟩
      rw [mapC_evalC_eq] at hw
      have ht1 : t = 1 ∨ t = -1 := sq_eq_one_iff.mp ht
      rcases ht1 with rfl | rfl
      · rw [hmaps.2.2] at hw
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rw [hCneg1] at hw
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, by norm_num, by rw [mapC_evalC_eq, hmaps.2.2]⟩
      · exact ⟨1, by norm_num, by rw [mapC_evalC_eq, hmaps.2.2, neg_sq]⟩
      · exact ⟨-1, by norm_num, by rw [mapC_evalC_eq, hCneg1]⟩
      · exact ⟨-1, by norm_num, by rw [mapC_evalC_eq, hCneg1, neg_sq]⟩
  · intro w
    have h := (ExampleSplit.roots_at_one_iff w).1
    unfold Example21.factorPlusC
    rw [constC_eq, rootU_eq, rootV_eq]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
  · intro w
    have h := (ExampleSplit.roots_at_one_iff w).2
    unfold Example21.factorMinusC
    rw [constC_eq, rootU_eq, rootV_eq]
    simpa [add_assoc, add_left_comm, add_comm] using h
  · apply Circle.coe_injective
    unfold Example21.dpPrincipalLift Example21.paramB1
    simp only [Circle.coe_one, one_mul, one_pow, mul_one, Circle.coe_exp,
      Complex.UnitDisc.coe_mk]
    have h32 : (1 : ℂ) + (1 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
    have harg : Complex.arg ((3 / 2 : ℝ) : ℂ) = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
    rw [h32, harg]
    norm_num
  · apply Circle.coe_injective
    unfold Example21.dpPrincipalLift Example21.paramB2
    simp only [Circle.coe_one, one_mul, one_pow, mul_one, Circle.coe_exp,
      Complex.UnitDisc.coe_mk]
    have h34 : (1 : ℂ) + (-1 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    have harg : Complex.arg ((3 / 4 : ℝ) : ℂ) = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
    rw [h34, harg]
    norm_num
  · unfold Example21.dpPrincipalLift Example21.paramB3 Example21.rootU
    simp only [Circle.coe_one, one_mul, one_pow, mul_one, Circle.coe_exp,
      Complex.UnitDisc.coe_mk]
    set z : ℂ := 1 + Complex.I / 2
    have hz_norm : ‖z‖ = Real.sqrt 5 / 2 := by
      have hsq : ‖z‖ ^ 2 = (Real.sqrt 5 / 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, div_pow,
          Real.sq_sqrt (by norm_num)]
        simp [z]; norm_num
      nlinarith [norm_nonneg z, Real.sqrt_nonneg 5]
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    have hconj_polar : starRingEnd ℂ z = (‖z‖ : ℂ) * Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
      have hc := congrArg (starRingEnd ℂ) hpolar
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        mul_neg] at hc
      simpa [neg_mul] using hc.symm
    have harg_eq : ((-2 * Complex.arg z / ((2 : ℕ+) : ℝ) : ℝ) : ℂ) * Complex.I =
        -(Complex.arg z : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg_eq]
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := by
      rw [hz_norm]
      have h5 := ExampleSplit.sqrt5_complex_ne_zero
      push_cast
      exact div_ne_zero h5 (by norm_num)
    have hexp_eq : Complex.exp (-(Complex.arg z : ℂ) * Complex.I) = starRingEnd ℂ z / (‖z‖ : ℂ) := by
      rw [eq_div_iff hnorm_ne, mul_comm, hconj_polar]
    rw [hexp_eq, hz_norm]
    have hcz : starRingEnd ℂ z = 1 - Complex.I / 2 := by
      simp [z, map_div₀, map_ofNat, sub_eq_add_neg, neg_div]
    rw [hcz]
    push_cast
    have h5 := ExampleSplit.sqrt5_complex_ne_zero
    field_simp [h5]

/-- Proved `example_2_1_loop_orbit_separation`. -/
theorem example_2_1_loop_orbit_separation_proved (γ w : ℝ → ℂ)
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
  constructor
  · intro hw0
    have h := ExampleSplit.continuation_stays_in_plus_orbit γ w hγ_cont hw_cont hγ0 hγ1 hw0
      hγ_ne0 hγ_ne_zeroW heq
    refine ⟨fun t ht => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
    unfold Example21.factorPlusC; rw [constC_eq]; linear_combination h.1 t ht
  · intro hw0
    have h := ExampleSplit.continuation_stays_in_minus_orbit γ w hγ_cont hw_cont hγ0 hγ1 hw0
      hγ_ne0 hγ_ne_zeroW heq
    refine ⟨fun t ht => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
    unfold Example21.factorMinusC; rw [constC_eq]; linear_combination h.1 t ht

/-- Proved `example_2_1_continuation_stays_in_factor`. -/
theorem example_2_1_continuation_stays_in_factor_proved (U : Set ℂ) (_hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) (h1 : (1 : ℂ) ∈ U) (w : ℂ → ℂ)
    (hw : AnalyticOnNhd ℂ w U) :
    ((∀ᶠ x in nhds (1 : ℂ), Example21.factorPlusC x (w x) = 0) →
      (∀ x ∈ U, Example21.factorPlusC x (w x) = 0) ∧
        (w 1 = Example21.rootU ∨ w 1 = -Example21.rootV)) ∧
    ((∀ᶠ x in nhds (1 : ℂ), Example21.factorMinusC x (w x) = 0) →
      (∀ x ∈ U, Example21.factorMinusC x (w x) = 0) ∧
        (w 1 = -Example21.rootU ∨ w 1 = Example21.rootV)) := by
  have hA_plus : AnalyticOnNhd ℂ (fun x => Example21.factorPlusC x (w x)) U := by
    unfold Example21.factorPlusC
    exact (((analyticOnNhd_id.pow 2).add analyticOnNhd_const).mul (hw.pow 2)).add
      (analyticOnNhd_const.mul ((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).add
        analyticOnNhd_const)) |>.sub ((analyticOnNhd_const.mul analyticOnNhd_id).mul hw)
  have hA_minus : AnalyticOnNhd ℂ (fun x => Example21.factorMinusC x (w x)) U := by
    unfold Example21.factorMinusC
    exact (((analyticOnNhd_id.pow 2).add analyticOnNhd_const).mul (hw.pow 2)).add
      (analyticOnNhd_const.mul ((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).add
        analyticOnNhd_const)) |>.add ((analyticOnNhd_const.mul analyticOnNhd_id).mul hw)
  constructor
  · intro hev
    have hall : Set.EqOn (fun x => Example21.factorPlusC x (w x)) 0 U :=
      hA_plus.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn h1 hev
    have hval1 : Example21.factorPlusC 1 (w 1) = 0 := hall h1
    refine ⟨fun x hx => hall hx, ?_⟩
    have h := (ExampleSplit.roots_at_one_iff (w 1)).1
    unfold Example21.factorPlusC at hval1
    rw [constC_eq] at hval1
    rw [rootU_eq, rootV_eq]
    exact h.mp (by linear_combination hval1)
  · intro hev
    have hall : Set.EqOn (fun x => Example21.factorMinusC x (w x)) 0 U :=
      hA_minus.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn h1 hev
    have hval1 : Example21.factorMinusC 1 (w 1) = 0 := hall h1
    refine ⟨fun x hx => hall hx, ?_⟩
    have h := (ExampleSplit.roots_at_one_iff (w 1)).2
    unfold Example21.factorMinusC at hval1
    rw [constC_eq] at hval1
    rw [rootU_eq, rootV_eq]
    exact h.mp (by linear_combination hval1)

/-- Proved `example_2_1_figure_1_loop_swap` (explicit loop avoiding `branchLocus ∪ {0, ±i/√2}`). -/
theorem example_2_1_figure_1_loop_swap_proved :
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
  obtain ⟨γ, wPlus, wMinus, hγc, hpc, hmc, hγ0, hγ1, havoid, hpeq, hmeq, hp0, hp1, hm0, hm1⟩ :=
    ExampleSplit.exists_loop_swapping_orbits
  refine ⟨γ, wPlus, wMinus, hγc, hpc, hmc, hγ0, hγ1, ?_, ?_, ?_, hp0, hp1, hm0, hm1⟩
  · intro t ht hmem
    have ⟨h0, h2, h21, h54, h45⟩ := havoid t ht
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h2) h21) h54) h45 hmem
  · intro t ht
    unfold Example21.factorPlusC
    rw [constC_eq]
    linear_combination hpeq t ht
  · intro t ht
    unfold Example21.factorMinusC
    rw [constC_eq]
    linear_combination hmeq t ht

end

end MobiusLifts
