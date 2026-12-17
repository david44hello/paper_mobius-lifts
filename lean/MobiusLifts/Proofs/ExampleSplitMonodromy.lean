/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Proofs.ExampleSplit
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Example 2.1 & Figure 1: Analytic Continuation and Two Monodromy Orbits

This module proves unconditionally (from Lean's three standard foundations alone) the
analytic-continuation / monodromy claims of Example 2.1 and Figure 1:

1. **Orbit separation (`continuation_stays_in_plus_orbit`, `continuation_stays_in_minus_orbit`):**
   Along *any* continuous loop `γ : [0, 1] → ℂ` based at `1` avoiding `{0, ±i/√2, ±i√2}`,
   any continuous solution `w` of the elimination equation starting at `u` stays on the
   plus quadratic branch and ends in `{u, -v}` (never `-u` or `v`); similarly starting at
   `-u` stays on the minus quadratic branch and ends in `{-u, v}`.
2. **Transitivity on each orbit (`exists_loop_swapping_orbits`):**
   There is an explicit continuous loop `γ : [0, 1] → ℂ` based at `1`, avoiding all poles,
   zero-points, and branch points (`0, ±i√2, ±i/√2, ±2i/√5, ±i√5/2`) and circling the
   simple discriminant zero `α = 2i/√5` once, along which continuous continuation carries
   `u` to `-v` (on `P₊`) and `-u` to `v` (on `P₋`).
-/

@[expose] public section

namespace MobiusLifts.ExampleSplit

open Complex Set

noncomputable section

/-! ### Orbit separation via connectedness / IVT -/

/-- Along any continuous loop `γ` based at `1` avoiding `{0, ±i/√2, ±i√2}`, any continuous
branch `w` of the elimination equation starting at `uOut` remains on the plus quadratic
branch everywhere and ends in `{uOut, -vOut}`. -/
theorem continuation_stays_in_plus_orbit
    (γ w : ℝ → ℂ)
    (hγ_cont : ContinuousOn γ (Icc 0 1))
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hγ0 : γ 0 = 1) (hγ1 : γ 1 = 1) (hw0 : w 0 = uOut)
    (hγ_ne0 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0)
    (hγ_ne_zeroW : ∀ t ∈ Icc (0 : ℝ) 1, 2 * (γ t) ^ 2 + 1 ≠ 0)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1,
      5 * (((γ t) ^ 2 + 2) * (w t) ^ 2 + I * (2 * (γ t) ^ 2 + 1)) ^ 2 =
        18 * I * (γ t) ^ 2 * (w t) ^ 2) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      ((γ t) ^ 2 + 2) * (w t) ^ 2 - cConst * (γ t) * (w t) + I * (2 * (γ t) ^ 2 + 1) = 0) ∧
    (w 1 = uOut ∨ w 1 = -vOut) ∧ w 1 ≠ -uOut ∧ w 1 ≠ vOut := by
  let f : ℝ → ℂ := fun t => ((γ t) ^ 2 + 2) * (w t) ^ 2 + I * (2 * (γ t) ^ 2 + 1)
  let g : ℝ → ℂ := fun t => cConst * (γ t) * (w t)
  have hg_ne : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := by
    intro t ht
    have hw_ne : w t ≠ 0 := by
      intro hwt
      have h0 := heq t ht
      rw [hwt] at h0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h0
      have hsq0 : (I * (2 * (γ t) ^ 2 + 1)) ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (by norm_num)
      have hmul0 : I * (2 * (γ t) ^ 2 + 1) = 0 :=
        mul_self_eq_zero.mp (by simpa [sq] using hsq0)
      exact hγ_ne_zeroW t ht ((mul_eq_zero.mp hmul0).resolve_left I_ne_zero)
    exact mul_ne_zero (mul_ne_zero cConst_ne_zero (hγ_ne0 t ht)) hw_ne
  let r : ℝ → ℝ := fun t => (f t / g t).re
  have hr_cont : ContinuousOn r (Icc 0 1) := by
    have hf_cont : ContinuousOn f (Icc 0 1) := by
      unfold f
      fun_prop
    have hg_cont : ContinuousOn g (Icc 0 1) := by
      unfold g
      fun_prop
    exact Complex.continuous_re.comp_continuousOn (hf_cont.div hg_cont hg_ne)
  have hr_pm : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t ∨ f t = -g t := by
    intro t ht
    simpa [f, g, neg_mul] using quadratic_dichotomy (γ t) (w t) (heq t ht)
  have hr_val : ∀ t ∈ Icc (0 : ℝ) 1, r t = 1 ∨ r t = -1 := by
    intro t ht
    rcases hr_pm t ht with h1 | h2
    · left
      dsimp only [r]
      rw [h1, div_self (hg_ne t ht), Complex.one_re]
    · right
      dsimp only [r]
      rw [h2, neg_div, div_self (hg_ne t ht), Complex.neg_re, Complex.one_re]
  have hr0 : r 0 = 1 := by
    have hplus : f 0 = g 0 := by
      have hroot := (roots_at_one_iff uOut).1.mpr (Or.inl rfl)
      dsimp only [f, g]
      rw [hγ0, hw0]
      linear_combination hroot
    dsimp only [r]
    rw [hplus, div_self (hg_ne 0 (by norm_num)), Complex.one_re]
  have hr_eq1 : ∀ t ∈ Icc (0 : ℝ) 1, r t = 1 := by
    intro t ht
    rcases hr_val t ht with h1 | hm1
    · exact h1
    · exfalso
      have h0mem : (0 : ℝ) ∈ Icc (r t) (r 0) := by rw [hm1, hr0]; norm_num
      have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := fun x hx => ⟨hx.1, le_trans hx.2 ht.2⟩
      have hmem := intermediate_value_Icc' ht.1 (hr_cont.mono hsub) h0mem
      rcases hmem with ⟨s, hs, hrs⟩
      rcases hr_val s (hsub hs) with h1 | hm1' <;> linarith
  have hplus_all : ∀ t ∈ Icc (0 : ℝ) 1,
      ((γ t) ^ 2 + 2) * (w t) ^ 2 - cConst * (γ t) * (w t) + I * (2 * (γ t) ^ 2 + 1) = 0 := by
    intro t ht
    rcases hr_pm t ht with h1 | h2
    · dsimp only [f, g] at h1
      linear_combination h1
    · exfalso
      have hrt := hr_eq1 t ht
      have hrm : r t = -1 := by
        dsimp only [r]
        rw [h2, neg_div, div_self (hg_ne t ht), Complex.neg_re, Complex.one_re]
      linarith
  have h1_root : w 1 = uOut ∨ w 1 = -vOut := by
    have h1 := hplus_all 1 (by norm_num)
    rw [hγ1] at h1
    exact (roots_at_one_iff (w 1)).1.mp h1
  have hne_mu : w 1 ≠ -uOut := by
    rcases h1_root with h | h <;> rw [h]
    · exact four_outputs_distinct.2.1
    · exact four_outputs_distinct.2.2.2.1
  have hne_v : w 1 ≠ vOut := by
    rcases h1_root with h | h <;> rw [h]
    · exact four_outputs_distinct.2.2.1
    · exact four_outputs_distinct.2.2.2.2.1
  exact ⟨hplus_all, h1_root, hne_mu, hne_v⟩

/-- Analogous orbit separation for the minus branch starting at `-uOut`. -/
theorem continuation_stays_in_minus_orbit
    (γ w : ℝ → ℂ)
    (hγ_cont : ContinuousOn γ (Icc 0 1))
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hγ0 : γ 0 = 1) (hγ1 : γ 1 = 1) (hw0 : w 0 = -uOut)
    (hγ_ne0 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0)
    (hγ_ne_zeroW : ∀ t ∈ Icc (0 : ℝ) 1, 2 * (γ t) ^ 2 + 1 ≠ 0)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1,
      5 * (((γ t) ^ 2 + 2) * (w t) ^ 2 + I * (2 * (γ t) ^ 2 + 1)) ^ 2 =
        18 * I * (γ t) ^ 2 * (w t) ^ 2) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      ((γ t) ^ 2 + 2) * (w t) ^ 2 + cConst * (γ t) * (w t) + I * (2 * (γ t) ^ 2 + 1) = 0) ∧
    (w 1 = -uOut ∨ w 1 = vOut) ∧ w 1 ≠ uOut ∧ w 1 ≠ -vOut := by
  have h := continuation_stays_in_plus_orbit γ (fun t => -w t) hγ_cont hw_cont.neg hγ0 hγ1
    (by simp [hw0]) hγ_ne0 hγ_ne_zeroW (fun t ht => by simpa [neg_sq] using heq t ht)
  refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
  · have h1 := h.1 t ht
    linear_combination h1
  · rcases h.2.1 with h1 | h2
    · left; linear_combination -h1
    · right; linear_combination -h2
  · intro hc
    exact h.2.2.1 (by simp [hc])
  · intro hc
    exact h.2.2.2 (by simp [hc])

/-! ### Explicit loop around `α = 2i / √5` swapping `u ↔ -v` and `-u ↔ v` -/

/-- The second branch point `β = (√5 / 2) i` (root of `4X² + 5`). -/
def betaRoot : ℂ := ((Real.sqrt 5 : ℝ) : ℂ) / 2 * I

/-- Principal complex square root `exp((1/2) * log z)`, continuous on `Complex.slitPlane`. -/
def psqrt (z : ℂ) : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log z)

private lemma psqrt_sq {z : ℂ} (hz : z ≠ 0) : (psqrt z) ^ 2 = z := by
  unfold psqrt
  rw [sq, ← Complex.exp_add]
  have hhalf : (1 / 2 : ℂ) * Complex.log z + (1 / 2 : ℂ) * Complex.log z = Complex.log z := by
    ring
  rw [hhalf, Complex.exp_log hz]

private lemma psqrt_ofReal_pos {x : ℝ} (hx : 0 < x) :
    psqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  unfold psqrt
  rw [← Complex.ofReal_log (le_of_lt hx)]
  have h1 : (1 / 2 : ℂ) * ((Real.log x : ℝ) : ℂ) = (((Real.log x / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h1, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, div_eq_mul_inv, one_div]

private lemma continuousAt_psqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt psqrt z := by
  unfold psqrt
  exact Complex.continuous_exp.continuousAt.comp
    (continuousAt_const.mul (continuousAt_clog hz))

private lemma continuousAt_psqrt_comp {f : ℝ → ℂ} {t : ℝ}
    (hf : ContinuousAt f t) (hsp : f t ∈ Complex.slitPlane) :
    ContinuousAt (fun x => psqrt (f x)) t :=
  (continuousAt_psqrt hsp).comp (f := f) hf

private lemma sqrt5_bounds : (2.2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.25 := by
  constructor
  · have : (2.2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  · have : Real.sqrt 5 ^ 2 < (2.25 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]

private lemma alphaRoot_re_im : alphaRoot.re = 0 ∧ alphaRoot.im = 2 / Real.sqrt 5 := by
  unfold alphaRoot
  have h : 2 * I / ((Real.sqrt 5 : ℝ) : ℂ) = ((2 / Real.sqrt 5 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h]
  simp

private lemma betaRoot_re_im : betaRoot.re = 0 ∧ betaRoot.im = Real.sqrt 5 / 2 := by
  unfold betaRoot
  have h : ((Real.sqrt 5 : ℝ) : ℂ) / 2 * I = ((Real.sqrt 5 / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h]
  simp

/-- The explicit loop `γ(t)` based at `1` that travels linearly to `α + 1/10`, circles `α`
once counterclockwise at radius `1/10`, and returns linearly to `1`. -/
def monoLoop (t : ℝ) : ℂ :=
  let p : ℂ := alphaRoot + (1 / 10 : ℂ)
  if t ≤ 1 / 3 then
    ((1 - 3 * t : ℝ) : ℂ) * 1 + ((3 * t : ℝ) : ℂ) * p
  else if t ≤ 2 / 3 then
    alphaRoot + (1 / 10 : ℂ) * Complex.exp (((2 * Real.pi * (3 * t - 1) : ℝ) : ℂ) * I)
  else
    ((3 * t - 2 : ℝ) : ℂ) * 1 + ((3 - 3 * t : ℝ) : ℂ) * p

private lemma monoLoop_zero : monoLoop 0 = 1 := by
  unfold monoLoop
  norm_num

private lemma monoLoop_one : monoLoop 1 = 1 := by
  unfold monoLoop
  norm_num

private lemma monoLoop_continuous : Continuous monoLoop := by
  unfold monoLoop
  set p : ℂ := alphaRoot + (1 / 10 : ℂ)
  have hf1 : Continuous (fun t : ℝ => ((1 - 3 * t : ℝ) : ℂ) * 1 + ((3 * t : ℝ) : ℂ) * p) := by
    fun_prop
  have hf2 : Continuous (fun t : ℝ =>
      alphaRoot + (1 / 10 : ℂ) * Complex.exp (((2 * Real.pi * (3 * t - 1) : ℝ) : ℂ) * I)) := by
    fun_prop
  have hf3 : Continuous (fun t : ℝ => ((3 * t - 2 : ℝ) : ℂ) * 1 + ((3 - 3 * t : ℝ) : ℂ) * p) := by
    fun_prop
  have h23 : Continuous (fun t : ℝ =>
      if t ≤ 2 / 3 then
        alphaRoot + (1 / 10 : ℂ) * Complex.exp (((2 * Real.pi * (3 * t - 1) : ℝ) : ℂ) * I)
      else ((3 * t - 2 : ℝ) : ℂ) * 1 + ((3 - 3 * t : ℝ) : ℂ) * p) := by
    refine Continuous.if_le hf2 hf3 continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have h2pi : ((2 * Real.pi * (3 * (2 / 3 : ℝ) - 1) : ℝ) : ℂ) * I = 2 * Real.pi * I := by
      push_cast; ring
    rw [h2pi, Complex.exp_two_pi_mul_I]
    norm_num [p]
  refine Continuous.if_le hf1 h23 continuous_id continuous_const ?_
  intro t ht
  rw [ht]
  have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  simp only [hle, ↓reduceIte]
  norm_num [p]

/-- Bounds on the real and imaginary parts of `monoLoop t` on each piece. -/
private lemma monoLoop_piece_bounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (0 < (monoLoop t).re) ∨
    (‖monoLoop t - alphaRoot‖ = 1 / 10 ∧
      (0.75 : ℝ) < (monoLoop t).im ∧ (monoLoop t).im < 1.05) := by
  have ⟨hs1, hs2⟩ := sqrt5_bounds
  have ⟨har, hai⟩ := alphaRoot_re_im
  have ha_lo : (0.88 : ℝ) < alphaRoot.im := by
    rw [hai, lt_div_iff₀ (by linarith)]; linarith
  have ha_hi : alphaRoot.im < (0.91 : ℝ) := by
    rw [hai, div_lt_iff₀ (by linarith)]; linarith
  unfold monoLoop
  by_cases h1 : t ≤ 1 / 3
  · left
    simp only [h1, ↓reduceIte, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re, har]
    have ht0 : 0 ≤ t := ht.1
    norm_num
    linarith
  · by_cases h2 : t ≤ 2 / 3
    · right
      simp only [h1, h2, ↓reduceIte]
      constructor
      · rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        norm_num
      · simp only [Complex.add_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hsin1 : -1 ≤ Real.sin (2 * Real.pi * (3 * t - 1)) := Real.neg_one_le_sin _
        have hsin2 : Real.sin (2 * Real.pi * (3 * t - 1)) ≤ 1 := Real.sin_le_one _
        constructor <;> linarith
    · left
      simp only [h1, h2, ↓reduceIte, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re, har]
      have ht1 : t ≤ 1 := ht.2
      norm_num
      linarith

/-- On `[0, 1]`, `monoLoop t` avoids all poles, zero-points, and branch points. -/
private lemma monoLoop_avoids_bad (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    monoLoop t ≠ 0 ∧
    (monoLoop t) ^ 2 + 2 ≠ 0 ∧
    2 * (monoLoop t) ^ 2 + 1 ≠ 0 ∧
    5 * (monoLoop t) ^ 2 + 4 ≠ 0 ∧
    4 * (monoLoop t) ^ 2 + 5 ≠ 0 := by
  have hbounds := monoLoop_piece_bounds t ht
  -- Any z with z² = -c (c > 0) has z.re = 0 and z.im² = c!
  have no_neg_sq : ∀ c : ℝ, 0 < c → (monoLoop t) ^ 2 = -(c : ℂ) →
      (monoLoop t).re = 0 ∧ (monoLoop t).im ^ 2 = c := by
    intro c hc hsq
    have hre := congrArg Complex.re hsq
    have him := congrArg Complex.im hsq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im] at hre him
    have hmul : (monoLoop t).re * (monoLoop t).im = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hr0 | hi0
    · exact ⟨hr0, by rw [hr0] at hre; nlinarith⟩
    · rw [hi0] at hre; nlinarith [sq_nonneg (monoLoop t).re]
  rcases hbounds with hre_pos | ⟨hdist, him_lo, him_hi⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [h0, Complex.zero_re] at hre_pos; linarith
    · intro h0
      have ⟨hr0, _⟩ := no_neg_sq 2 (by norm_num) (by push_cast; linear_combination h0)
      linarith
    · intro h0
      have ⟨hr0, _⟩ := no_neg_sq (1 / 2) (by norm_num) (by push_cast; linear_combination (1 / 2 : ℂ) * h0)
      linarith
    · intro h0
      have ⟨hr0, _⟩ := no_neg_sq (4 / 5) (by norm_num) (by push_cast; linear_combination (1 / 5 : ℂ) * h0)
      linarith
    · intro h0
      have ⟨hr0, _⟩ := no_neg_sq (5 / 4) (by norm_num) (by push_cast; linear_combination (1 / 4 : ℂ) * h0)
      linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [h0, Complex.zero_im] at him_lo; linarith
    · intro h0
      have ⟨_, hi2⟩ := no_neg_sq 2 (by norm_num) (by push_cast; linear_combination h0)
      nlinarith
    · intro h0
      have ⟨_, hi2⟩ := no_neg_sq (1 / 2) (by norm_num) (by push_cast; linear_combination (1 / 2 : ℂ) * h0)
      nlinarith
    · intro h0
      have ⟨hr0, hi2⟩ := no_neg_sq (4 / 5) (by norm_num) (by push_cast; linear_combination (1 / 5 : ℂ) * h0)
      -- Then monoLoop t = alphaRoot, contradicting ‖monoLoop t - alphaRoot‖ = 1/10!
      have ⟨har, hai⟩ := alphaRoot_re_im
      have him_eq : (monoLoop t).im = alphaRoot.im := by
        have hsq : alphaRoot.im ^ 2 = 4 / 5 := by
          rw [hai, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have ha_pos : 0 < alphaRoot.im := by rw [hai]; positivity
        nlinarith
      have hmt : monoLoop t = alphaRoot := Complex.ext (by linarith) him_eq
      rw [hmt, sub_self, norm_zero] at hdist
      norm_num at hdist
    · intro h0
      have ⟨_, hi2⟩ := no_neg_sq (5 / 4) (by norm_num) (by push_cast; linear_combination (1 / 4 : ℂ) * h0)
      nlinarith

/-- On `[0, 1]`, the three non-circled factors `γ + α`, `γ - β`, `γ + β` stay inside `slitPlane`. -/
private lemma monoLoop_other_factors_slitPlane (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    monoLoop t + alphaRoot ∈ Complex.slitPlane ∧
    monoLoop t - betaRoot ∈ Complex.slitPlane ∧
    monoLoop t + betaRoot ∈ Complex.slitPlane := by
  have ⟨hs1, hs2⟩ := sqrt5_bounds
  have ⟨har, hai⟩ := alphaRoot_re_im
  have ⟨hbr, hbi⟩ := betaRoot_re_im
  have ha_pos : (0.88 : ℝ) < alphaRoot.im := by
    rw [hai, lt_div_iff₀ (by linarith)]; linarith
  have hb_lo : (1.1 : ℝ) < betaRoot.im := by rw [hbi]; linarith
  rcases monoLoop_piece_bounds t ht with hre_pos | ⟨_, him_lo, him_hi⟩
  · refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;> simp [har, hbr, hre_pos]
  · refine ⟨Or.inr ?_, Or.inr ?_, Or.inr ?_⟩
    · simp only [Complex.add_im]; linarith
    · simp only [Complex.sub_im]; linarith
    · simp only [Complex.add_im]; linarith

/-- Explicit continuous square root of `monoLoop t - alphaRoot` along `[0, 1]`,
which reverses sign between `t = 0` and `t = 1`. -/
private def sqrtAlphaFactor (t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then
    psqrt (monoLoop t - alphaRoot)
  else if t ≤ 2 / 3 then
    ((1 / Real.sqrt 10 : ℝ) : ℂ) * Complex.exp (((Real.pi * (3 * t - 1) : ℝ) : ℂ) * I)
  else
    -psqrt (monoLoop t - alphaRoot)

private lemma sqrtAlphaFactor_sq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (sqrtAlphaFactor t) ^ 2 = monoLoop t - alphaRoot := by
  have ⟨har, _⟩ := alphaRoot_re_im
  unfold sqrtAlphaFactor
  by_cases h1 : t ≤ 1 / 3
  · simp only [h1, ↓reduceIte]
    apply psqrt_sq
    intro hc
    have hre := congrArg Complex.re hc
    have hre_pos : 0 < (monoLoop t).re := by
      unfold monoLoop
      simp only [h1, ↓reduceIte, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re, har]
      have := ht.1; norm_num; linarith
    simp only [Complex.sub_re, har, sub_zero, Complex.zero_re] at hre
    linarith
  · by_cases h2 : t ≤ 2 / 3
    · simp only [h1, h2, ↓reduceIte]
      unfold monoLoop
      simp only [h1, h2, ↓reduceIte, add_sub_cancel_left]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have h10 : (((1 / Real.sqrt 10 : ℝ) : ℂ)) ^ 2 = (1 / 10 : ℂ) := by
        rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        push_cast; ring
      rw [h10]
      congr 2
      push_cast; ring
    · simp only [h1, h2, ↓reduceIte, neg_sq]
      apply psqrt_sq
      intro hc
      have hre := congrArg Complex.re hc
      have hre_pos : 0 < (monoLoop t).re := by
        unfold monoLoop
        simp only [h1, h2, ↓reduceIte, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re, har]
        have := ht.2; norm_num; linarith
      simp only [Complex.sub_re, har, sub_zero, Complex.zero_re] at hre
      linarith

private lemma sqrtAlphaFactor_continuousOn : ContinuousOn sqrtAlphaFactor (Icc 0 1) := by
  have ⟨har, _⟩ := alphaRoot_re_im
  have hsq10 : psqrt ((1 / 10 : ℝ) : ℂ) = ((1 / Real.sqrt 10 : ℝ) : ℂ) := by
    rw [psqrt_ofReal_pos (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
  -- Continuity on [0, 1/3], [1/3, 2/3], [2/3, 1], glued at 1/3 and 2/3:
  have hc1 : ContinuousOn (fun t => psqrt (monoLoop t - alphaRoot)) (Icc 0 (1 / 3)) := by
    intro t ht
    have hre : 0 < (monoLoop t - alphaRoot).re := by
      unfold monoLoop
      simp only [ht.2, ↓reduceIte, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, har]
      have ht1 := ht.1
      have ht2 := ht.2
      norm_num
      linarith
    have hf : ContinuousAt (fun x => monoLoop x - alphaRoot) t :=
      monoLoop_continuous.continuousAt.sub continuousAt_const
    exact (continuousAt_psqrt_comp hf (Or.inl hre)).continuousWithinAt
  have hc2 : ContinuousOn (fun t : ℝ =>
      ((1 / Real.sqrt 10 : ℝ) : ℂ) * Complex.exp (((Real.pi * (3 * t - 1) : ℝ) : ℂ) * I))
      (Icc (1 / 3) (2 / 3)) := by
    fun_prop
  have hc3 : ContinuousOn (fun t => -psqrt (monoLoop t - alphaRoot)) (Icc (2 / 3) 1) := by
    intro t ht
    have hre : 0 < (monoLoop t - alphaRoot).re := by
      by_cases h2 : t = 2 / 3
      · rw [h2]; unfold monoLoop
        have h13 : ¬ ((2 / 3 : ℝ) ≤ 1 / 3) := by norm_num
        have h23 : (2 / 3 : ℝ) ≤ 2 / 3 := le_rfl
        simp only [h13, h23, ↓reduceIte, add_sub_cancel_left]
        have h2pi : ((2 * Real.pi * (3 * (2 / 3 : ℝ) - 1) : ℝ) : ℂ) * I = 2 * Real.pi * I := by
          push_cast; ring
        rw [h2pi, Complex.exp_two_pi_mul_I]
        norm_num
      · have h13 : ¬ (t ≤ 1 / 3) := by linarith [ht.1]
        have h23 : ¬ (t ≤ 2 / 3) := by
          have : 2 / 3 < t := lt_of_le_of_ne ht.1 (Ne.symm h2)
          linarith
        unfold monoLoop
        simp only [h13, h23, ↓reduceIte, Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
          Complex.div_ofNat_re, har]
        have ht1 := ht.1
        have ht2 := ht.2
        norm_num
        linarith
    have hf : ContinuousAt (fun x => monoLoop x - alphaRoot) t :=
      monoLoop_continuous.continuousAt.sub continuousAt_const
    exact (continuousAt_psqrt_comp hf (Or.inl hre)).neg.continuousWithinAt
  have hval_13 : monoLoop (1 / 3) - alphaRoot = ((1 / 10 : ℝ) : ℂ) := by
    unfold monoLoop; norm_num
  have hval_23 : monoLoop (2 / 3) - alphaRoot = ((1 / 10 : ℝ) : ℂ) := by
    unfold monoLoop
    have h13 : ¬ ((2 / 3 : ℝ) ≤ 1 / 3) := by norm_num
    have h23 : (2 / 3 : ℝ) ≤ 2 / 3 := le_rfl
    simp only [h13, h23, ↓reduceIte, add_sub_cancel_left]
    have h2pi : ((2 * Real.pi * (3 * (2 / 3 : ℝ) - 1) : ℝ) : ℂ) * I = 2 * Real.pi * I := by
      push_cast; ring
    rw [h2pi, Complex.exp_two_pi_mul_I]
    norm_num
  -- Glue [1/3, 2/3] and [2/3, 1] into [1/3, 1], then glue [0, 1/3] and [1/3, 1] into [0, 1]:
  let g23 : ℝ → ℂ := fun t =>
    if t ≤ 2 / 3 then
      ((1 / Real.sqrt 10 : ℝ) : ℂ) * Complex.exp (((Real.pi * (3 * t - 1) : ℝ) : ℂ) * I)
    else -psqrt (monoLoop t - alphaRoot)
  have hg23_cont : ContinuousOn g23 (Icc (1 / 3) 1) := by
    have hunion : Icc (1 / 3 : ℝ) 1 = Icc (1 / 3) (2 / 3) ∪ Icc (2 / 3) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hc2.congr (fun t ht => by simp only [g23, ht.2, ↓reduceIte])
    · refine hc3.congr (fun t ht => ?_)
      dsimp only [g23]
      by_cases h2 : t ≤ 2 / 3
      · have ht23 : t = 2 / 3 := le_antisymm h2 ht.1
        rw [ht23]
        simp only [le_rfl, ↓reduceIte, hval_23, hsq10]
        have hpi : ((Real.pi * (3 * (2 / 3 : ℝ) - 1) : ℝ) : ℂ) * I = Real.pi * I := by
          push_cast; ring
        rw [hpi, Complex.exp_pi_mul_I]; ring
      · simp only [h2, ↓reduceIte]
  have hunion2 : Icc (0 : ℝ) 1 = Icc 0 (1 / 3) ∪ Icc (1 / 3) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hunion2]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact hc1.congr (fun t ht => by simp only [sqrtAlphaFactor, ht.2, ↓reduceIte])
  · refine hg23_cont.congr (fun t ht => ?_)
    unfold sqrtAlphaFactor
    dsimp only [g23]
    by_cases h1 : t ≤ 1 / 3
    · have ht13 : t = 1 / 3 := le_antisymm h1 ht.1
      have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
      rw [ht13]
      simp only [le_rfl, hle, ↓reduceIte, hval_13, hsq10]
      norm_num
    · simp only [h1, ↓reduceIte]

/-- Complete algebraic factorization of the discriminant in `ℂ`:
`c² x² - 4 i (x² + 2)(2x² + 1) = (-8 i) (x - α)(x + α)(x - β)(x + β)`. -/
private lemma disc_complex_factor (x : ℂ) :
    cConst ^ 2 * x ^ 2 - 4 * I * (x ^ 2 + 2) * (2 * x ^ 2 + 1) =
      (-8 * I) * (x - alphaRoot) * (x + alphaRoot) * (x - betaRoot) * (x + betaRoot) := by
  have hβsq : betaRoot ^ 2 = -5 / 4 := by
    unfold betaRoot
    have h5 := sqrt5_complex_sq
    rw [mul_pow, div_pow, h5, I_sq]
    ring
  rw [cConst_sq]
  calc (18 * I / 5) * x ^ 2 - 4 * I * (x ^ 2 + 2) * (2 * x ^ 2 + 1)
      = (-8 * I) * (x ^ 2 - (-4 / 5)) * (x ^ 2 - (-5 / 4)) := by ring
    _ = (-8 * I) * (x ^ 2 - alphaRoot ^ 2) * (x ^ 2 - betaRoot ^ 2) := by
        rw [alphaRoot_sq, hβsq]
    _ = (-8 * I) * (x - alphaRoot) * (x + alphaRoot) * (x - betaRoot) * (x + betaRoot) := by
        ring

/-- Figure 1 & Example 2.1 monodromy theorem: there is an explicit continuous loop `γ`
based at `1` avoiding all poles, zeros, and branch points, along which continuous
continuation swaps `u ↔ -v` on the plus branch and `-u ↔ v` on the minus branch. -/
theorem exists_loop_swapping_orbits :
    ∃ γ wPlus wMinus : ℝ → ℂ,
      ContinuousOn γ (Icc 0 1) ∧
      ContinuousOn wPlus (Icc 0 1) ∧
      ContinuousOn wMinus (Icc 0 1) ∧
      γ 0 = 1 ∧ γ 1 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        γ t ≠ 0 ∧ (γ t) ^ 2 + 2 ≠ 0 ∧ 2 * (γ t) ^ 2 + 1 ≠ 0 ∧
        5 * (γ t) ^ 2 + 4 ≠ 0 ∧ 4 * (γ t) ^ 2 + 5 ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ((γ t) ^ 2 + 2) * (wPlus t) ^ 2 - cConst * (γ t) * (wPlus t) +
          I * (2 * (γ t) ^ 2 + 1) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ((γ t) ^ 2 + 2) * (wMinus t) ^ 2 + cConst * (γ t) * (wMinus t) +
          I * (2 * (γ t) ^ 2 + 1) = 0) ∧
      wPlus 0 = uOut ∧ wPlus 1 = -vOut ∧
      wMinus 0 = -uOut ∧ wMinus 1 = vOut := by
  let s : ℝ → ℂ := fun t =>
    psqrt (-8 * I) * sqrtAlphaFactor t *
      psqrt (monoLoop t + alphaRoot) *
      psqrt (monoLoop t - betaRoot) *
      psqrt (monoLoop t + betaRoot)
  have hs_cont : ContinuousOn s (Icc 0 1) := by
    have hcA : ContinuousOn (fun t => psqrt (monoLoop t + alphaRoot)) (Icc 0 1) := fun t ht =>
      (continuousAt_psqrt_comp (monoLoop_continuous.continuousAt.add continuousAt_const)
        (monoLoop_other_factors_slitPlane t ht).1).continuousWithinAt
    have hcBm : ContinuousOn (fun t => psqrt (monoLoop t - betaRoot)) (Icc 0 1) := fun t ht =>
      (continuousAt_psqrt_comp (monoLoop_continuous.continuousAt.sub continuousAt_const)
        (monoLoop_other_factors_slitPlane t ht).2.1).continuousWithinAt
    have hcBp : ContinuousOn (fun t => psqrt (monoLoop t + betaRoot)) (Icc 0 1) := fun t ht =>
      (continuousAt_psqrt_comp (monoLoop_continuous.continuousAt.add continuousAt_const)
        (monoLoop_other_factors_slitPlane t ht).2.2).continuousWithinAt
    exact (((continuousOn_const.mul sqrtAlphaFactor_continuousOn).mul hcA).mul hcBm).mul hcBp
  have hs_sq : ∀ t ∈ Icc (0 : ℝ) 1,
      (s t) ^ 2 = cConst ^ 2 * (monoLoop t) ^ 2 -
        4 * I * ((monoLoop t) ^ 2 + 2) * (2 * (monoLoop t) ^ 2 + 1) := by
    intro t ht
    have h8 : (-8 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num : (-8 : ℂ) ≠ 0) I_ne_zero
    have hsp := monoLoop_other_factors_slitPlane t ht
    have hne1 : monoLoop t + alphaRoot ≠ 0 := Complex.slitPlane_ne_zero hsp.1
    have hne2 : monoLoop t - betaRoot ≠ 0 := Complex.slitPlane_ne_zero hsp.2.1
    have hne3 : monoLoop t + betaRoot ≠ 0 := Complex.slitPlane_ne_zero hsp.2.2
    rw [disc_complex_factor]
    dsimp only [s]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, psqrt_sq h8, sqrtAlphaFactor_sq t ht,
      psqrt_sq hne1, psqrt_sq hne2, psqrt_sq hne3]
  have hs1 : s 1 = -s 0 := by
    dsimp only [s]
    have hsa0 : sqrtAlphaFactor 0 = psqrt (1 - alphaRoot) := by
      unfold sqrtAlphaFactor
      have h0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
      simp only [h0, ↓reduceIte, monoLoop_zero]
    have hsa1 : sqrtAlphaFactor 1 = -psqrt (1 - alphaRoot) := by
      unfold sqrtAlphaFactor
      have h1 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
      have h2 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
      simp only [h1, h2, ↓reduceIte, monoLoop_one]
    rw [monoLoop_zero, monoLoop_one, hsa0, hsa1]
    ring
  -- At t = 0, (cConst ± s 0) / 6 are the two roots uOut and -vOut of the plus quadratic!
  have hquad : ∀ eps : ℂ, eps ^ 2 = 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      let w := (cConst * monoLoop t + eps * s t) / (2 * ((monoLoop t) ^ 2 + 2))
      ((monoLoop t) ^ 2 + 2) * w ^ 2 - cConst * (monoLoop t) * w +
        I * (2 * (monoLoop t) ^ 2 + 1) = 0 := by
    intro eps heps t ht
    have hden : (monoLoop t) ^ 2 + 2 ≠ 0 := (monoLoop_avoids_bad t ht).2.1
    have hden2 : 2 * ((monoLoop t) ^ 2 + 2) ≠ 0 := mul_ne_zero (by norm_num) hden
    have hst := hs_sq t ht
    dsimp only
    field_simp [hden2]
    linear_combination hst + (s t) ^ 2 * heps
  -- Pick eps ∈ {1, -1} so that wPlus 0 = uOut:
  let eps : ℂ := if (cConst + s 0) / 6 = uOut then 1 else -1
  have heps_sq : eps ^ 2 = 1 := by
    dsimp only [eps]; split_ifs <;> norm_num
  let wPlus : ℝ → ℂ := fun t => (cConst * monoLoop t + eps * s t) / (2 * ((monoLoop t) ^ 2 + 2))
  let wMinus : ℝ → ℂ := fun t => -wPlus t
  have hwPlus_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      ((monoLoop t) ^ 2 + 2) * (wPlus t) ^ 2 - cConst * (monoLoop t) * (wPlus t) +
        I * (2 * (monoLoop t) ^ 2 + 1) = 0 := hquad eps heps_sq
  have hw0_roots : (cConst + s 0) / 6 = uOut ∨ (cConst + s 0) / 6 = -vOut := by
    have h := hquad 1 (by norm_num) 0 (by norm_num)
    rw [monoLoop_zero] at h
    have h' : ((1 : ℂ) ^ 2 + 2) * ((cConst + s 0) / 6) ^ 2 -
        cConst * 1 * ((cConst + s 0) / 6) + I * (2 * (1 : ℂ) ^ 2 + 1) = 0 := by
      have heq1 : (cConst * 1 + 1 * s 0) / (2 * ((1 : ℂ) ^ 2 + 2)) = (cConst + s 0) / 6 := by ring
      simpa only [heq1] using h
    exact (roots_at_one_iff _).1.mp h'
  have hsum_roots : (cConst + s 0) / 6 + (cConst - s 0) / 6 = uOut + (-vOut) := by
    have h1 : (cConst + s 0) / 6 + (cConst - s 0) / 6 = cConst / 3 := by ring
    have h2 : uOut + (-vOut) = cConst / 3 := by
      unfold uOut vOut cConst
      ring
    exact h1.trans h2.symm
  have hwPlus0 : wPlus 0 = uOut := by
    dsimp only [wPlus]
    rw [monoLoop_zero]
    have h6 : 2 * ((1 : ℂ) ^ 2 + 2) = 6 := by norm_num
    rw [h6, mul_one]
    dsimp only [eps]
    split_ifs with h
    · simpa using h
    · rcases hw0_roots with hu | hv
      · exact absurd hu h
      · have : (cConst + (-1) * s 0) / 6 = (cConst - s 0) / 6 := by ring
        rw [this]
        linear_combination hsum_roots - hv
  have hwPlus1 : wPlus 1 = -vOut := by
    dsimp only [wPlus]
    rw [monoLoop_one, hs1]
    have h6 : 2 * ((1 : ℂ) ^ 2 + 2) = 6 := by norm_num
    rw [h6, mul_one]
    dsimp only [eps]
    split_ifs with h
    · have : (cConst + 1 * -s 0) / 6 = (cConst - s 0) / 6 := by ring
      rw [this]
      linear_combination hsum_roots - h
    · rcases hw0_roots with hu | hv
      · exact absurd hu h
      · have : (cConst + (-1) * -s 0) / 6 = (cConst + s 0) / 6 := by ring
        rw [this]; exact hv
  have hwPlus_cont : ContinuousOn wPlus (Icc 0 1) := by
    have hnum : ContinuousOn (fun t => cConst * monoLoop t + eps * s t) (Icc 0 1) :=
      (continuousOn_const.mul monoLoop_continuous.continuousOn).add (continuousOn_const.mul hs_cont)
    have hden : ContinuousOn (fun t => 2 * ((monoLoop t) ^ 2 + 2)) (Icc 0 1) :=
      continuousOn_const.mul ((monoLoop_continuous.continuousOn.pow 2).add continuousOn_const)
    exact hnum.div hden (fun t ht => mul_ne_zero (by norm_num) (monoLoop_avoids_bad t ht).2.1)
  refine ⟨monoLoop, wPlus, wMinus, monoLoop_continuous.continuousOn, hwPlus_cont, hwPlus_cont.neg,
    monoLoop_zero, monoLoop_one, monoLoop_avoids_bad, hwPlus_eq, ?_, hwPlus0, hwPlus1, ?_, ?_⟩
  · intro t ht
    have h := hwPlus_eq t ht
    dsimp only [wMinus]
    linear_combination h
  · dsimp only [wMinus]; rw [hwPlus0]
  · dsimp only [wMinus]; rw [hwPlus1, neg_neg]

end

end MobiusLifts.ExampleSplit
