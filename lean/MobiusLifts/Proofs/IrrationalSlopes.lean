/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

open Complex Finset

namespace MobiusLifts

/-- Exponentials `x ↦ exp (2πi α x)` with distinct real frequencies `α` are `ℂ`-linearly
independent on `ℝ`. -/
theorem linearIndependent_cexp_freq (s : Finset ℝ) (c : ℝ → ℂ)
    (h : ∀ x : ℝ, ∑ α ∈ s, c α * Complex.exp (2 * Real.pi * Complex.I * (α * x)) = 0) :
    ∀ α ∈ s, c α = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    intro α hα
    exact absurd hα (Finset.notMem_empty α)
  | @insert a t hat ih =>
    -- Multiply by exp(-2πi a x) so the `a`-term becomes constant `c a`.
    have hshift : ∀ x : ℝ,
        c a + ∑ b ∈ t, c b * Complex.exp (2 * Real.pi * Complex.I * ((b - a) * x)) = 0 := by
      intro x
      have hx := h x
      rw [Finset.sum_insert hat] at hx
      have hmul := congrArg (fun z => z * Complex.exp (-(2 * Real.pi * Complex.I * (a * x)))) hx
      simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
      have ha_term : c a * Complex.exp (2 * Real.pi * Complex.I * (a * x)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (a * x))) = c a := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      rw [ha_term] at hmul
      have ht_term : ∑ b ∈ t, c b * Complex.exp (2 * Real.pi * Complex.I * (b * x)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (a * x))) =
          ∑ b ∈ t, c b * Complex.exp (2 * Real.pi * Complex.I * ((b - a) * x)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        ring
      rw [ht_term] at hmul
      exact hmul
    -- Differentiate `hshift` with respect to `x : ℝ`.
    have hderiv_zero : ∀ x : ℝ,
        ∑ b ∈ t, (c b * (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((b - a) * x)) = 0 := by
      intro x
      have hterm : ∀ b ∈ t, HasDerivAt
          (fun y : ℝ => c b * Complex.exp (2 * Real.pi * Complex.I * ((b - a) * y)))
          ((c b * (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((b - a) * x))) x := by
        intro b _
        have hlin : HasDerivAt (fun y : ℝ => 2 * Real.pi * Complex.I * (((b - a : ℝ) : ℂ) * (y : ℂ)))
            (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ)) x := by
          have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
            simpa using (hasDerivAt_id x).ofReal_comp
          have h2 := h1.const_mul (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ))
          simpa [mul_assoc] using h2
        have hexp : HasDerivAt
            (fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (((b - a : ℝ) : ℂ) * (y : ℂ))))
            (Complex.exp (2 * Real.pi * Complex.I * (((b - a : ℝ) : ℂ) * (x : ℂ))) *
              (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ))) x :=
          hlin.cexp
        have hcm := hexp.const_mul (c b)
        convert hcm using 1
        · ext y; push_cast; ring
        · push_cast; ring
      have hsum : HasDerivAt
          (fun y : ℝ => c a + ∑ b ∈ t, c b * Complex.exp (2 * Real.pi * Complex.I * ((b - a) * y)))
          (0 + ∑ b ∈ t, (c b * (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((b - a) * x))) x :=
        (hasDerivAt_const x (c a)).add (HasDerivAt.fun_sum hterm)
      have hconst : HasDerivAt
          (fun y : ℝ => c a + ∑ b ∈ t, c b * Complex.exp (2 * Real.pi * Complex.I * ((b - a) * y)))
          0 x := by
        have hfun : (fun y : ℝ => c a + ∑ b ∈ t,
            c b * Complex.exp (2 * Real.pi * Complex.I * ((b - a) * y))) = fun _ => 0 :=
          funext hshift
        rw [hfun]
        exact hasDerivAt_const x 0
      have heq := hsum.unique hconst
      simpa using heq
    -- Multiply back by `exp(2πi a x)` to apply `ih` on `t`.
    have hderiv_orig : ∀ x : ℝ,
        ∑ b ∈ t, (c b * (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (b * x)) = 0 := by
      intro x
      have hx := hderiv_zero x
      have hmul := congrArg (fun z => z * Complex.exp (2 * Real.pi * Complex.I * (a * x))) hx
      simp only [zero_mul, Finset.sum_mul] at hmul
      have hcongr : ∑ b ∈ t, (c b * (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((b - a) * x)) *
            Complex.exp (2 * Real.pi * Complex.I * (a * x)) =
          ∑ b ∈ t, (c b * (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (b * x)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        ring
      rw [hcongr] at hmul
      exact hmul
    have ht_zero : ∀ b ∈ t, c b = 0 := by
      intro b hb
      have hcb := ih (fun y => c y * (2 * Real.pi * Complex.I * ((y - a : ℝ) : ℂ))) hderiv_orig b hb
      have hne : (2 * Real.pi * Complex.I * ((b - a : ℝ) : ℂ)) ≠ 0 := by
        have hba : (b - a : ℝ) ≠ 0 := sub_ne_zero.mpr (fun hEq => hat (hEq ▸ hb))
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hbaC : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hba
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hbaC
      exact (mul_eq_zero.mp hcb).resolve_right hne
    have hca : c a = 0 := by
      have h0 := hshift 0
      have hsum0 : ∑ b ∈ t, c b * Complex.exp (2 * Real.pi * Complex.I * ((b - a) * (0 : ℝ))) = 0 :=
        Finset.sum_eq_zero fun b hb => by rw [ht_zero b hb, zero_mul]
      rw [hsum0, add_zero] at h0
      exact h0
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hαt
    · exact hca
    · exact ht_zero α hαt

/-- Discussion (§7): for irrational `q`, the functions `x ↦ exp (2πi x)` and
`x ↦ exp (2πi q x)` satisfy no nonzero polynomial relation over `ℂ`. -/
theorem irrational_exp_no_poly_relation {q : ℝ} (hq : Irrational q)
    (P : MvPolynomial (Fin 2) ℂ)
    (hP : ∀ x : ℝ, MvPolynomial.eval
      ![Complex.exp (2 * Real.pi * Complex.I * x),
        Complex.exp (2 * Real.pi * Complex.I * (q * x))] P = 0) :
    P = 0 := by
  classical
  -- Map each exponent vector `e : Fin 2 →₀ ℕ` to its frequency `e 0 + (e 1) * q : ℝ`.
  let freq : (Fin 2 →₀ ℕ) → ℝ := fun e => (e 0 : ℝ) + (e 1 : ℝ) * q
  have hfreq_inj : Function.Injective freq := by
    intro e₁ e₂ hEq
    have hdiff : ((e₁ 1 : ℤ) - (e₂ 1 : ℤ) : ℝ) * q = ((e₂ 0 : ℤ) - (e₁ 0 : ℤ) : ℝ) := by
      simp only [freq] at hEq
      push_cast
      linarith
    have h1 : e₁ 1 = e₂ 1 := by
      by_contra hne
      have hneZ : ((e₁ 1 : ℤ) - (e₂ 1 : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have hneR : ((e₁ 1 : ℝ) - (e₂ 1 : ℝ)) ≠ 0 := by
        intro h0
        have : ((e₁ 1 : ℤ) - (e₂ 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
        exact hneZ (by exact_mod_cast this)
      have hqRat : q = ((((e₂ 0 : ℤ) - (e₁ 0 : ℤ)) : ℚ) / (((e₁ 1 : ℤ) - (e₂ 1 : ℤ)) : ℚ) : ℚ) := by
        push_cast
        exact eq_div_of_mul_eq hneR (by rw [mul_comm]; push_cast at hdiff; linarith)
      exact hq ⟨_, hqRat.symm⟩
    have h0 : e₁ 0 = e₂ 0 := by
      simp only [freq, h1] at hEq
      have : (e₁ 0 : ℝ) = (e₂ 0 : ℝ) := by linarith
      exact_mod_cast this
    ext i
    fin_cases i
    · exact h0
    · exact h1
  -- Rewrite `MvPolynomial.eval` as a finite sum over `P.support.image freq`.
  let s : Finset ℝ := P.support.image freq
  let c : ℝ → ℂ := fun α =>
    if h : ∃ e ∈ P.support, freq e = α then P.coeff h.choose else 0
  have hsum : ∀ x : ℝ, ∑ α ∈ s, c α * Complex.exp (2 * Real.pi * Complex.I * (α * x)) = 0 := by
    intro x
    have h1 := hP x
    rw [MvPolynomial.eval_eq'] at h1
    have h2 : ∑ α ∈ s, c α * Complex.exp (2 * Real.pi * Complex.I * (α * x)) =
        ∑ e ∈ P.support, P.coeff e *
          ∏ i : Fin 2, (![Complex.exp (2 * Real.pi * Complex.I * x),
            Complex.exp (2 * Real.pi * Complex.I * (q * x))] i) ^ e i := by
      rw [Finset.sum_image (fun e₁ _ e₂ _ h => hfreq_inj h)]
      refine Finset.sum_congr rfl fun e he => ?_
      have hex : ∃ e' ∈ P.support, freq e' = freq e := ⟨e, he, rfl⟩
      have hchoose : hex.choose = e := hfreq_inj hex.choose_spec.2
      simp only [c, hex, ↓reduceDIte, hchoose]
      congr 1
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [freq]
      push_cast
      ring
    rw [h2]
    exact h1
  have hc0 := linearIndependent_cexp_freq s c hsum
  ext e
  by_cases he : e ∈ P.support
  · have hmem : freq e ∈ s := Finset.mem_image_of_mem freq he
    have h0 := hc0 (freq e) hmem
    have hex : ∃ e' ∈ P.support, freq e' = freq e := ⟨e, he, rfl⟩
    have hchoose : hex.choose = e := hfreq_inj hex.choose_spec.2
    simp only [c, hex, ↓reduceDIte, hchoose] at h0
    simpa using h0
  · simp [Finsupp.notMem_support_iff.mp he]

end MobiusLifts
