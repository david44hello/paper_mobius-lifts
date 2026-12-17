/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import MobiusLifts.Defs.CircleLine
public import MobiusLifts.Defs.PathDefs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Complex Set
open scoped ComplexConjugate

namespace MobiusLifts

namespace CircleLift

/-! ### Explicit real-analytic lift `liftR` of any `M ∈ Aut(𝔻)` to `ℝ` -/

lemma re_one_add_conj_mul_fourier_pos (a : Complex.UnitDisc) (x : ℝ) :
    0 < (1 + conj (a : ℂ) * (Real.fourierChar x : ℂ)).re := by
  have hle : ‖conj (a : ℂ) * (Real.fourierChar x : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
    exact a.norm_lt_one
  have hre : -(conj (a : ℂ) * (Real.fourierChar x : ℂ)).re ≤
      ‖conj (a : ℂ) * (Real.fourierChar x : ℂ)‖ := by
    have := neg_le_abs (conj (a : ℂ) * (Real.fourierChar x : ℂ)).re
    exact this.trans (Complex.abs_re_le_norm _)
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma one_add_conj_mul_fourier_mem_slitPlane (a : Complex.UnitDisc) (x : ℝ) :
    1 + conj (a : ℂ) * (Real.fourierChar x : ℂ) ∈ Complex.slitPlane :=
  Or.inl (re_one_add_conj_mul_fourier_pos a x)

lemma one_add_conj_mul_fourier_ne_zero (a : Complex.UnitDisc) (x : ℝ) :
    1 + conj (a : ℂ) * (Real.fourierChar x : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_conj_mul_fourier_mem_slitPlane a x)

/-- Explicit real-analytic degree-1 lift of `M ∈ Aut(𝔻)` to `ℝ`:
`liftR M x = x + arg(M.rot)/(2π) - arg(1 + conj(M.shift) · e(x))/π`. -/
noncomputable def liftR (M : DiskAut) (x : ℝ) : ℝ :=
  x + Complex.arg (M.rot : ℂ) / (2 * Real.pi) -
    (Complex.log (1 + conj (M.shift : ℂ) * (Real.fourierChar x : ℂ))).im / Real.pi

lemma liftR_add_one (M : DiskAut) (x : ℝ) : liftR M (x + 1) = liftR M x + 1 := by
  simp only [liftR]
  have hf : Real.fourierChar (x + 1) = Real.fourierChar x := by
    rw [AddChar.map_add_eq_mul]
    have h1 : Real.fourierChar 1 = 1 := by
      apply Circle.coe_injective
      rw [Real.fourierChar_apply]
      simp [Complex.exp_two_pi_mul_I]
    rw [h1, mul_one]
  rw [hf]
  ring

lemma fourierChar_liftR (M : DiskAut) (x : ℝ) :
    Real.fourierChar (liftR M x) = M.evalCircle (Real.fourierChar x) := by
  apply Circle.coe_injective
  set w : ℂ := 1 + conj (M.shift : ℂ) * (Real.fourierChar x : ℂ)
  have hw0 : w ≠ 0 := one_add_conj_mul_fourier_ne_zero M.shift x
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [Real.fourierChar_apply, DiskAut.coe_evalCircle, DiskAut.evalC]
  have hexp_split :
      ↑(2 * Real.pi * liftR M x) * I =
        ↑(2 * Real.pi * x) * I + ↑(Complex.arg (M.rot : ℂ)) * I +
          (-(2 * (Complex.log w).im : ℝ) : ℂ) * I := by
    simp only [liftR]
    push_cast
    field_simp [hpi]
    ring
  rw [hexp_split, Complex.exp_add, Complex.exp_add]
  have hrot : Complex.exp (↑(Complex.arg (M.rot : ℂ)) * I) = (M.rot : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (M.rot : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h
  have harg : Complex.exp ((-(2 * (Complex.log w).im : ℝ) : ℂ) * I) = conj w / w := by
    have h1 : Complex.exp (↑(Complex.arg w) * I) = w / (‖w‖ : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      have hnorm : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw0
      exact eq_div_of_mul_eq hnorm (by rw [mul_comm]; exact h)
    have h2 : Complex.exp (↑(-Complex.arg w) * I) = conj w / (‖w‖ : ℂ) := by
      have hc := congrArg conj h1
      rw [map_div₀, Complex.conj_ofReal, ← Complex.exp_conj] at hc
      simpa [map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul] using hc
    have him : (Complex.log w).im = Complex.arg w := Complex.log_im w
    rw [him]
    have hsq : Complex.exp ((-(2 * Complex.arg w : ℝ) : ℂ) * I) =
        Complex.exp (↑(-Complex.arg w) * I) / Complex.exp (↑(Complex.arg w) * I) := by
      rw [← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [hsq, h1, h2]
    have hnorm : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw0
    rw [div_div_div_cancel_right₀ hnorm]
  rw [hrot, harg]
  have hzx : Complex.exp (↑(2 * Real.pi * x) * I) = (Real.fourierChar x : ℂ) :=
    (Real.fourierChar_apply x).symm
  rw [hzx]
  have hzc : (Real.fourierChar x : ℂ) * conj (Real.fourierChar x : ℂ) = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  have hcw : (Real.fourierChar x : ℂ) * conj w = (Real.fourierChar x : ℂ) + (M.shift : ℂ) := by
    simp only [w, map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc (Real.fourierChar x : ℂ) * (1 + (M.shift : ℂ) * conj (Real.fourierChar x : ℂ))
        = (Real.fourierChar x : ℂ) + (M.shift : ℂ) * ((Real.fourierChar x : ℂ) * conj (Real.fourierChar x : ℂ)) := by ring
      _ = (Real.fourierChar x : ℂ) + (M.shift : ℂ) := by rw [hzc, mul_one]
  calc (Real.fourierChar x : ℂ) * (M.rot : ℂ) * (conj w / w)
      = (M.rot : ℂ) * ((Real.fourierChar x : ℂ) * conj w) / w := by ring
    _ = (M.rot : ℂ) * ((Real.fourierChar x : ℂ) + (M.shift : ℂ)) / w := by rw [hcw]

lemma hasDerivAt_liftR (M : DiskAut) (x : ℝ) :
    HasDerivAt (liftR M)
      ((1 - Complex.normSq (M.shift : ℂ)) /
        Complex.normSq (1 + conj (M.shift : ℂ) * (Real.fourierChar x : ℂ))) x := by
  set w : ℝ → ℂ := fun y => 1 + conj (M.shift : ℂ) * (Real.fourierChar y : ℂ)
  have hw_slit : w x ∈ Complex.slitPlane := one_add_conj_mul_fourier_mem_slitPlane M.shift x
  have hw0 : w x ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hfe : HasDerivAt (fun y : ℝ => (Real.fourierChar y : ℂ))
      ((Real.fourierChar x : ℂ) * (2 * Real.pi * I)) x := by
    have hlin : HasDerivAt (fun y : ℝ => ((2 * Real.pi * y : ℝ) : ℂ) * I)
        ((2 * Real.pi : ℂ) * I) x := by
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      have h2 := (h1.const_mul (2 * Real.pi : ℂ)).mul_const I
      convert h2 using 1
      · ext y; push_cast; ring
      · ring
    have hexp := hlin.cexp
    convert hexp using 1
    · ext y; exact Real.fourierChar_apply y
    · rw [Real.fourierChar_apply]
  have hw_deriv : HasDerivAt w
      (conj (M.shift : ℂ) * ((Real.fourierChar x : ℂ) * (2 * Real.pi * I))) x := by
    convert (hasDerivAt_const x (1 : ℂ)).add (hfe.const_mul (conj (M.shift : ℂ))) using 1
    rw [zero_add]
  have hlog : HasDerivAt (fun y : ℝ => Complex.log (w y))
      ((conj (M.shift : ℂ) * ((Real.fourierChar x : ℂ) * (2 * Real.pi * I))) / w x) x := by
    have hcl := (Complex.hasDerivAt_log hw_slit).hasFDerivAt
    have hcomp := (hcl.restrictScalars ℝ).comp_hasDerivAt x hw_deriv
    have heq : (conj (M.shift : ℂ) * ((Real.fourierChar x : ℂ) * (2 * Real.pi * I))) * (w x)⁻¹ =
        conj (M.shift : ℂ) * ((Real.fourierChar x : ℂ) * (2 * Real.pi * I)) / w x :=
      (div_eq_mul_inv _ _).symm
    rw [← heq]
    simpa [Function.comp_def] using hcomp
  have him : HasDerivAt (fun y : ℝ => (Complex.log (w y)).im)
      (((conj (M.shift : ℂ) * ((Real.fourierChar x : ℂ) * (2 * Real.pi * I))) / w x).im) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hlog
  have hsub := ((hasDerivAt_id x).add (hasDerivAt_const x (Complex.arg (M.rot : ℂ) / (2 * Real.pi)))).sub
    (him.div_const Real.pi)
  have hval : 1 + 0 - ((conj (M.shift : ℂ) * ((Real.fourierChar x : ℂ) * (2 * Real.pi * I))) / w x).im / Real.pi =
      (1 - Complex.normSq (M.shift : ℂ)) /
        Complex.normSq (1 + conj (M.shift : ℂ) * (Real.fourierChar x : ℂ)) := by
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    set z : ℂ := (Real.fourierChar x : ℂ)
    set a : ℂ := (M.shift : ℂ)
    have hnorm_z : Complex.normSq z = 1 := Circle.normSq_coe _
    have h1 : (conj a * (z * (2 * Real.pi * I)) / (1 + conj a * z)).im =
        2 * Real.pi * (conj a * z / (1 + conj a * z)).re := by
      have heq : conj a * (z * (2 * Real.pi * I)) / (1 + conj a * z) =
          ((2 * Real.pi : ℝ) : ℂ) * (I * (conj a * z / (1 + conj a * z))) := by
        push_cast; ring
      rw [heq, Complex.im_ofReal_mul, Complex.I_mul_im]
    rw [add_zero, h1]
    have h2 : 1 - 2 * Real.pi * (conj a * z / (1 + conj a * z)).re / Real.pi =
        1 - 2 * (conj a * z / (1 + conj a * z)).re := by
      field_simp [hpi]
    rw [h2]
    have hdiv_re : (conj a * z / (1 + conj a * z)).re =
        ((conj a * z) * conj (1 + conj a * z)).re / Complex.normSq (1 + conj a * z) := by
      rw [Complex.div_re, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hdiv_re]
    have hden : Complex.normSq (1 + conj a * z) ≠ 0 := (Complex.normSq_pos.mpr hw0).ne'
    rw [← mul_div_assoc, one_sub_div hden]
    congr 1
    have hre_calc :
        Complex.normSq (1 + conj a * z) - 2 * ((conj a * z) * conj (1 + conj a * z)).re =
          1 - Complex.normSq a * Complex.normSq z := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
        map_add, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [hre_calc, hnorm_z, mul_one]
  rw [← hval]
  exact hsub

lemma strictMono_liftR (M : DiskAut) : StrictMono (liftR M) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_liftR M x).deriv]
  exact div_pos (sub_pos.mpr M.shift.normSq_lt_one)
    (Complex.normSq_pos.mpr (one_add_conj_mul_fourier_ne_zero M.shift x))

lemma analyticOnNhd_liftR (M : DiskAut) : AnalyticOnNhd ℝ (liftR M) Set.univ := by
  intro x _
  have hfourier : AnalyticAt ℝ (fun y : ℝ => (Real.fourierChar y : ℂ)) x := by
    have hlin : AnalyticAt ℝ (fun y : ℝ => ((2 * Real.pi * y : ℝ) : ℂ) * I) x := by
      have h1 : AnalyticAt ℝ (fun y : ℝ => (y : ℂ)) x := Complex.ofRealCLM.analyticAt x
      have h2 : AnalyticAt ℝ (fun y : ℝ => (2 * Real.pi * I : ℂ) * (y : ℂ)) x :=
        analyticAt_const.mul h1
      convert h2 using 1
      ext y; push_cast; ring
    have hexp : AnalyticAt ℝ (fun y : ℝ => Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * I)) x :=
      (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hlin
    convert hexp using 1
    ext y; exact Real.fourierChar_apply y
  have hw : AnalyticAt ℝ (fun y : ℝ => 1 + conj (M.shift : ℂ) * (Real.fourierChar y : ℂ)) x :=
    analyticAt_const.add (analyticAt_const.mul hfourier)
  have hlog : AnalyticAt ℝ (fun y : ℝ => Complex.log (1 + conj (M.shift : ℂ) * (Real.fourierChar y : ℂ))) x := by
    have hc : AnalyticAt ℝ Complex.log (1 + conj (M.shift : ℂ) * (Real.fourierChar x : ℂ)) :=
      (analyticAt_clog (one_add_conj_mul_fourier_mem_slitPlane M.shift x)).restrictScalars
    exact AnalyticAt.comp (g := Complex.log) (f := fun y : ℝ => 1 + conj (M.shift : ℂ) * (Real.fourierChar y : ℂ)) hc hw
  have him : AnalyticAt ℝ (fun y : ℝ => (Complex.log (1 + conj (M.shift : ℂ) * (Real.fourierChar y : ℂ))).im) x :=
    (Complex.imCLM.analyticAt _).comp hlog
  exact (analyticAt_id.add analyticAt_const).sub (him.div analyticAt_const Real.pi_ne_zero)

lemma add_int_of_add_one {F : ℝ → ℝ} (hF : ∀ x : ℝ, F (x + 1) = F x + 1) (x : ℝ) (k : ℤ) :
    F (x + k) = F x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ d ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hF, ih]
    ring
  | pred d ih =>
    push_cast at ih ⊢
    have h := hF (x + (-(d : ℝ) - 1))
    have h1 : x + (-(d : ℝ) - 1) + 1 = x + -(d : ℝ) := by ring
    rw [h1, ih] at h
    linarith

lemma liftR_add_int (M : DiskAut) (x : ℝ) (k : ℤ) : liftR M (x + k) = liftR M x + k :=
  add_int_of_add_one (liftR_add_one M) x k

lemma surjective_liftR (M : DiskAut) : Function.Surjective (liftR M) := by
  intro y
  have hcont : Continuous (liftR M) := continuousOn_univ.mp (analyticOnNhd_liftR M).continuousOn
  obtain ⟨n, hn⟩ := exists_int_gt (y - liftR M 0)
  obtain ⟨m, hm⟩ := exists_int_lt (y - liftR M 0)
  have hle : (m : ℝ) ≤ (n : ℝ) := by linarith
  have hlo : liftR M (m : ℝ) ≤ y := by
    have := liftR_add_int M 0 m
    rw [zero_add] at this
    linarith
  have hhi : y ≤ liftR M (n : ℝ) := by
    have := liftR_add_int M 0 n
    rw [zero_add] at this
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

/-- If `Real.fourierChar x = Real.fourierChar y`, then `x - y` is an integer. -/
lemma exists_int_of_fourierChar_eq {x y : ℝ} (hxy : Real.fourierChar x = Real.fourierChar y) :
    ∃ k : ℤ, x = y + (k : ℝ) := by
  have h1 : Real.fourierChar (x - y) = 1 := by
    rw [AddChar.map_sub_eq_div, hxy, div_self']
  have h2 : Complex.exp (↑(2 * Real.pi * (x - y)) * I) = 1 := by
    simpa [Real.fourierChar_apply] using congrArg Subtype.val h1
  rw [Complex.exp_eq_one_iff] at h2
  rcases h2 with ⟨k, hk⟩
  have h2piI : ((2 * Real.pi : ℝ) : ℂ) * I ≠ 0 := by
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact mul_ne_zero h2pi I_ne_zero
  refine ⟨k, ?_⟩
  have heqC : ((x - y : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) =
      ((k : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) := by
    push_cast at hk ⊢; linear_combination hk
  have hR : x - y = (k : ℝ) := by exact_mod_cast mul_right_cancel₀ h2piI heqC
  linarith

/-- Two continuous functions `ℝ → ℝ` with equal `fourierChar` differ by a constant integer. -/
lemma eq_add_int_of_fourierChar_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : ℝ, Real.fourierChar (f x) = Real.fourierChar (g x)) :
    ∃ k : ℤ, ∀ x : ℝ, f x = g x + k := by
  have hint : ∀ x : ℝ, ∃ k : ℤ, f x - g x = k := fun x => by
    obtain ⟨k, hk⟩ := exists_int_of_fourierChar_eq (h x)
    exact ⟨k, by linarith⟩
  obtain ⟨k0, hk0⟩ := hint 0
  refine ⟨k0, fun x => ?_⟩
  by_contra hne
  have hdiff_ne : f x - g x ≠ (k0 : ℝ) := fun heq => hne (by linarith)
  have hconn : IsConnected (Set.range (fun y : ℝ => f y - g y)) := by
    simpa [Set.image_univ] using isConnected_univ.image (fun y : ℝ => f y - g y) (hf.sub hg).continuousOn
  have hmem0 : (k0 : ℝ) ∈ Set.range (fun y : ℝ => f y - g y) := ⟨0, hk0⟩
  have hmemx : f x - g x ∈ Set.range (fun y : ℝ => f y - g y) := ⟨x, rfl⟩
  obtain ⟨kx, hkx⟩ := hint x
  have hne_int : (kx : ℝ) ≠ (k0 : ℝ) := hkx ▸ hdiff_ne
  rcases lt_or_gt_of_ne hne_int with hlt | hgt
  · have hmid : (kx : ℝ) + (1 / 2 : ℝ) ∈ Set.Icc (kx : ℝ) (k0 : ℝ) := by
      have : kx + 1 ≤ k0 := Int.add_one_le_of_lt (by exact_mod_cast hlt)
      have : (kx : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast this
      constructor <;> linarith
    have hmem_mid : (kx : ℝ) + 1 / 2 ∈ Set.range (fun y : ℝ => f y - g y) :=
      hconn.isPreconnected.Icc_subset (hkx ▸ hmemx) hmem0 hmid
    rcases hmem_mid with ⟨y, hy⟩
    obtain ⟨ky, hky⟩ := hint y
    have h1 : (ky : ℝ) = (kx : ℝ) + 1 / 2 := hky ▸ hy
    have h2 : (2 * ky : ℤ) = 2 * kx + 1 := by
      have : ((2 * ky : ℤ) : ℝ) = ((2 * kx + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have hmid : (k0 : ℝ) + (1 / 2 : ℝ) ∈ Set.Icc (k0 : ℝ) (kx : ℝ) := by
      have : k0 + 1 ≤ kx := Int.add_one_le_of_lt (by exact_mod_cast hgt)
      have : (k0 : ℝ) + 1 ≤ (kx : ℝ) := by exact_mod_cast this
      constructor <;> linarith
    have hmem_mid : (k0 : ℝ) + 1 / 2 ∈ Set.range (fun y : ℝ => f y - g y) :=
      hconn.isPreconnected.Icc_subset hmem0 (hkx ▸ hmemx) hmid
    rcases hmem_mid with ⟨y, hy⟩
    obtain ⟨ky, hky⟩ := hint y
    have h1 : (ky : ℝ) = (k0 : ℝ) + 1 / 2 := hky ▸ hy
    have h2 : (2 * ky : ℤ) = 2 * k0 + 1 := by
      have : ((2 * ky : ℤ) : ℝ) = ((2 * k0 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- `liftR M` promoted to an element of `Diff^ω_+(ℝ)`. -/
noncomputable def liftRDiff (M : DiskAut) : DiffOmegaPosR :=
  let e : Equiv.Perm ℝ := Equiv.ofBijective (liftR M) ⟨(strictMono_liftR M).injective, surjective_liftR M⟩
  { toEquiv := e
    strictMono := strictMono_liftR M
    analytic := analyticOnNhd_liftR M
    analytic_inv := by
      have hcont_inv : Continuous e.symm := by
        let oi := (strictMono_liftR M).orderIsoOfSurjective (liftR M) (surjective_liftR M)
        have hEq : (e.symm : ℝ → ℝ) = oi.symm := funext fun y => by
          apply (strictMono_liftR M).injective
          change e (e.symm y) = oi (oi.symm y)
          rw [e.apply_symm_apply, oi.apply_symm_apply]
        rw [hEq]
        exact oi.symm.continuous
      have hcont_l : Continuous (liftR M⁻¹) :=
        continuousOn_univ.mp (analyticOnNhd_liftR M⁻¹).continuousOn
      have hf_eq : ∀ y : ℝ, Real.fourierChar (e.symm y) = Real.fourierChar (liftR M⁻¹ y) := by
        intro y
        rw [fourierChar_liftR]
        have hy : Real.fourierChar y = M.evalCircle (Real.fourierChar (e.symm y)) := by
          have := fourierChar_liftR M (e.symm y)
          have he : liftR M (e.symm y) = y := e.apply_symm_apply y
          rw [he] at this
          exact this
        rw [hy]
        apply Circle.coe_injective
        exact (DiskAut.inv_evalC M (le_of_eq (Real.fourierChar (e.symm y)).norm_coe)).symm
      obtain ⟨k, hk⟩ := eq_add_int_of_fourierChar_eq hcont_inv hcont_l hf_eq
      have hfun : (e.symm : ℝ → ℝ) = fun y => liftR M⁻¹ y + (k : ℝ) := funext hk
      rw [hfun]
      exact (analyticOnNhd_liftR M⁻¹).add analyticOnNhd_const }

lemma fourierChar_int (k : ℤ) : Real.fourierChar (k : ℝ) = 1 := by
  apply Circle.coe_injective
  rw [Real.fourierChar_apply]
  have : ↑(2 * Real.pi * (k : ℝ)) * I = (k : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rfl

lemma fourierChar_apply_of_add_one {F : ℝ → ℝ} (hF_per : ∀ x : ℝ, F (x + 1) = F x + 1)
    {x y : ℝ} (hxy : Real.fourierChar x = Real.fourierChar y) :
    Real.fourierChar (F x) = Real.fourierChar (F y) := by
  obtain ⟨k, rfl⟩ := exists_int_of_fourierChar_eq hxy
  rw [add_int_of_add_one hF_per, AddChar.map_add_eq_mul, fourierChar_int, mul_one]

/-- Descend any degree-1 periodic `F ∈ Diff^ω_+(ℝ)` (`F(x+1) = F(x)+1`) to `Diff^ω_+(S¹)`. -/
noncomputable def descendToCircle (F : DiffOmegaPosR) (hF_per : ∀ x : ℝ, F (x + 1) = F x + 1) :
    DiffOmegaPosCircle :=
  have hF_inv_per : ∀ x : ℝ, F⁻¹ (x + 1) = F⁻¹ x + 1 := fun x => by
    apply F.toEquiv.injective
    change F (F⁻¹ (x + 1)) = F (F⁻¹ x + 1)
    rw [hF_per]
    have h1 : F (F⁻¹ (x + 1)) = x + 1 := F.toEquiv.apply_symm_apply (x + 1)
    have h2 : F (F⁻¹ x) = x := F.toEquiv.apply_symm_apply x
    rw [h1, h2]
  let toFun : Circle → Circle := fun v =>
    Real.fourierChar (F (DiffOmegaPosCircle.exists_fourierChar_eq v).choose)
  let invFun : Circle → Circle := fun v =>
    Real.fourierChar (F⁻¹ (DiffOmegaPosCircle.exists_fourierChar_eq v).choose)
  have htoFun : ∀ x : ℝ, toFun (Real.fourierChar x) = Real.fourierChar (F x) := fun x =>
    fourierChar_apply_of_add_one hF_per (DiffOmegaPosCircle.exists_fourierChar_eq (Real.fourierChar x)).choose_spec
  have hinvFun : ∀ x : ℝ, invFun (Real.fourierChar x) = Real.fourierChar (F⁻¹ x) := fun x =>
    fourierChar_apply_of_add_one hF_inv_per (DiffOmegaPosCircle.exists_fourierChar_eq (Real.fourierChar x)).choose_spec
  { toEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun v => by
          rcases DiffOmegaPosCircle.exists_fourierChar_eq v with ⟨x, rfl⟩
          rw [htoFun, hinvFun]
          congr 1
          exact F.toEquiv.symm_apply_apply x
        right_inv := fun v => by
          rcases DiffOmegaPosCircle.exists_fourierChar_eq v with ⟨x, rfl⟩
          rw [hinvFun, htoFun]
          congr 1
          exact F.toEquiv.apply_symm_apply x }
    hasLift := ⟨F, hF_per, htoFun⟩ }

lemma descendToCircle_fourier (F : DiffOmegaPosR) (hF_per : ∀ x : ℝ, F (x + 1) = F x + 1)
    (x : ℝ) :
    descendToCircle F hF_per (Real.fourierChar x) = Real.fourierChar (F x) :=
  fourierChar_apply_of_add_one hF_per
    (DiffOmegaPosCircle.exists_fourierChar_eq (Real.fourierChar x)).choose_spec

/-- Scaled lift `x ↦ liftR M (m * x) / m` in `Diff^ω_+(ℝ)`. -/
noncomputable def baseLiftR (m : ℕ+) (M : DiskAut) : DiffOmegaPosR :=
  let hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
  (DiffOmegaPosR.scaling hm)⁻¹ * liftRDiff M * DiffOmegaPosR.scaling hm

lemma baseLiftR_apply (m : ℕ+) (M : DiskAut) (x : ℝ) :
    baseLiftR m M x = liftR M ((m : ℝ) * x) / (m : ℝ) := by
  change (m : ℝ)⁻¹ * liftR M ((m : ℝ) * x) = liftR M ((m : ℝ) * x) / (m : ℝ)
  ring

lemma baseLiftR_add_one (m : ℕ+) (M : DiskAut) (x : ℝ) :
    baseLiftR m M (x + 1) = baseLiftR m M x + 1 := by
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
  rw [baseLiftR_apply, baseLiftR_apply]
  have hmul : (m : ℝ) * (x + 1) = (m : ℝ) * x + ((m : ℕ) : ℤ) := by push_cast; ring
  rw [hmul, liftR_add_int]
  push_cast
  field_simp [hm.ne']

/-- Canonical base level-`m` lift of `M` in `Diff^ω_+(S¹)`, induced by
`x ↦ liftR M (m x) / m`. -/
noncomputable def baseLiftDiff (m : ℕ+) (M : DiskAut) : DiffOmegaPosCircle :=
  descendToCircle (baseLiftR m M) (baseLiftR_add_one m M)

lemma baseLiftDiff_apply_fourier (m : ℕ+) (M : DiskAut) (x : ℝ) :
    baseLiftDiff m M (Real.fourierChar x) = Real.fourierChar (liftR M ((m : ℝ) * x) / (m : ℝ)) := by
  rw [baseLiftDiff, descendToCircle_fourier, baseLiftR_apply]

lemma baseLiftDiff_pow (m : ℕ+) (M : DiskAut) (v : Circle) :
    (baseLiftDiff m M v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ)) := by
  rcases DiffOmegaPosCircle.exists_fourierChar_eq v with ⟨x, rfl⟩
  rw [baseLiftDiff_apply_fourier]
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
  have hpow : ∀ t : ℝ, (Real.fourierChar t) ^ (m : ℕ) = Real.fourierChar ((m : ℝ) * t) := fun t => by
    apply Circle.coe_injective
    rw [Circle.coe_pow, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hpow, hpow]
  have hcancel : (m : ℝ) * (liftR M ((m : ℝ) * x) / (m : ℝ)) = liftR M ((m : ℝ) * x) := by
    field_simp [hm.ne']
  rw [hcancel, fourierChar_liftR]

/-- Base lift in `liftGroup m`. -/
noncomputable def baseLift (m : ℕ+) (M : DiskAut) : liftGroup m :=
  ⟨baseLiftDiff m M, ⟨M, baseLiftDiff_pow m M⟩⟩

lemma continuous_of_diffOmegaPosCircle (g : DiffOmegaPosCircle) : Continuous (g : Circle → Circle) := by
  rcases g.hasLift with ⟨F, _, hF⟩
  have hcontF : Continuous (F : ℝ → ℝ) := continuousOn_univ.mp F.analytic.continuousOn
  have hcomp : Continuous (fun x : ℝ => g (Real.fourierChar x)) := by
    have : (fun x : ℝ => g (Real.fourierChar x)) = fun x => Real.fourierChar (F x) := funext hF
    rw [this]
    exact Real.continuous_fourierChar.comp hcontF
  have hsurj : Function.Surjective (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) := by
    intro v
    rcases DiffOmegaPosCircle.exists_fourierChar_eq v with ⟨x, rfl⟩
    refine ⟨⟨Int.fract x, Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩, ?_⟩
    change Real.fourierChar (x - Int.floor x) = Real.fourierChar x
    rw [AddChar.map_sub_eq_div, fourierChar_int, div_one]
  have hq : Topology.IsQuotientMap (fun t : Set.Icc (0 : ℝ) 1 => Real.fourierChar t.1) :=
    Topology.IsQuotientMap.of_surjective_continuous hsurj
      (Real.continuous_fourierChar.comp continuous_subtype_val)
  rw [hq.continuous_iff]
  exact hcomp.comp continuous_subtype_val

lemma baseLiftDiff_isContinuousLift (m : ℕ+) (M : DiskAut) :
    IsContinuousLift m M (baseLiftDiff m M) :=
  ⟨continuous_of_diffOmegaPosCircle (baseLiftDiff m M), baseLiftDiff_pow m M⟩

/-- Any `m`-th root of unity on `S¹` equals `Real.fourierChar (k / m)` for some `k : Fin m`. -/
lemma exists_fin_of_pow_eq_one (m : ℕ+) {ω : Circle} (hω : ω ^ (m : ℕ) = 1) :
    ∃ k : Fin (m : ℕ), ω = Real.fourierChar ((k.1 : ℝ) / (m : ℝ)) := by
  rcases DiffOmegaPosCircle.exists_fourierChar_eq ω with ⟨t, ht⟩
  have h1 : Complex.exp (↑(2 * Real.pi * ((m : ℝ) * t)) * I) = 1 := by
    have hp := congrArg Subtype.val hω
    rw [← ht, Circle.coe_pow, Circle.coe_one, Real.fourierChar_apply, ← Complex.exp_nat_mul] at hp
    convert hp using 2; push_cast; ring
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have h2piI : ((2 * Real.pi : ℝ) : ℂ) * I ≠ 0 := by
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact mul_ne_zero h2pi I_ne_zero
  have hmt : (m : ℝ) * t = (n : ℝ) := by
    have heqC : (((m : ℝ) * t : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) =
        ((n : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) := by
      push_cast at hn ⊢; linear_combination hn
    exact_mod_cast mul_right_cancel₀ h2piI heqC
  have hm_pos : (0 : ℤ) < (m : ℕ) := by exact_mod_cast m.2
  let r : ℕ := (n % (m : ℕ)).toNat
  have hr_lt : r < (m : ℕ) := by
    have hnn : 0 ≤ n % (m : ℕ) := Int.emod_nonneg n hm_pos.ne'
    have hlt : n % (m : ℕ) < (m : ℕ) := Int.emod_lt_of_pos n hm_pos
    omega
  refine ⟨⟨r, hr_lt⟩, ?_⟩
  rw [← ht]
  apply Circle.coe_injective
  rw [Real.fourierChar_apply, Real.fourierChar_apply]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast m.2.ne'
  have htd : t = (n : ℝ) / (m : ℝ) := eq_div_of_mul_eq hmR (by rw [mul_comm]; exact hmt)
  have hmod : (n : ℤ) = (m : ℕ) * (n / (m : ℕ)) + (r : ℤ) := by
    have hnn : 0 ≤ n % (m : ℕ) := Int.emod_nonneg n hm_pos.ne'
    have htoNat : ((r : ℤ)) = n % (m : ℕ) := Int.toNat_of_nonneg hnn
    rw [htoNat]
    exact (Int.mul_ediv_add_emod n (m : ℕ)).symm
  have hdiff : t = (r : ℝ) / (m : ℝ) + ((n / (m : ℕ) : ℤ) : ℝ) := by
    rw [htd]
    have hmodR : (n : ℝ) = (m : ℝ) * ((n / (m : ℕ) : ℤ) : ℝ) + (r : ℝ) := by exact_mod_cast hmod
    field_simp [hmR]; linarith
  have hexp_diff : ↑(2 * Real.pi * t) * I =
      ↑(2 * Real.pi * ((r : ℝ) / (m : ℝ))) * I + ((n / (m : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hdiff]; push_cast; ring
  rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Any continuous function `h : ℝ → Circle` satisfying `(h x)^m = 1` is constant. -/
lemma const_of_continuous_pow_eq_one (m : ℕ+) {h : ℝ → Circle} (hc : Continuous h)
    (hpow : ∀ x : ℝ, (h x) ^ (m : ℕ) = 1) :
    ∀ x : ℝ, h x = h 0 := by
  classical
  let S : Set ℝ := { x : ℝ | h x = h 0 }
  have hS_closed : IsClosed S := isClosed_eq hc continuous_const
  have hS_compl_closed : IsClosed Sᶜ := by
    have hEq : Sᶜ = ⋃ k ∈ (Finset.univ.filter (fun k : Fin (m : ℕ) =>
        Real.fourierChar ((k.1 : ℝ) / (m : ℝ)) ≠ h 0)),
        { x : ℝ | h x = Real.fourierChar ((k.1 : ℝ) / (m : ℝ)) } := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hne
        obtain ⟨k, hk⟩ := exists_fin_of_pow_eq_one m (hpow x)
        exact ⟨k, hk ▸ hne, hk⟩
      · rintro ⟨k, hkne, hkx⟩
        exact hkx.symm ▸ hkne
    rw [hEq]
    exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun k _ =>
      isClosed_eq hc continuous_const
  have hclopen : IsClopen S := ⟨hS_closed, isClosed_compl_iff.mp hS_compl_closed⟩
  have huniv : S = Set.univ := (isClopen_iff.mp hclopen).resolve_left (Set.Nonempty.ne_empty ⟨0, rfl⟩)
  intro x
  have : x ∈ S := huniv ▸ Set.mem_univ x
  exact this

/-- Every continuous lift `f` of `M` at level `m` equals `rotation ω * baseLiftDiff m M` for a
unique `m`-th root of unity `ω`. -/
lemma eq_rotation_mul_baseLiftDiff (m : ℕ+) (M : DiskAut) (f : Circle → Circle)
    (hf : IsContinuousLift m M f) :
    ∃ ω : Circle, ω ^ (m : ℕ) = 1 ∧
      ∀ v : Circle, f v = DiffOmegaPosCircle.rotation ω (baseLiftDiff m M v) := by
  let g := baseLiftDiff m M
  have hg := baseLiftDiff_isContinuousLift m M
  let h : ℝ → Circle := fun x => f (Real.fourierChar x) / g (Real.fourierChar x)
  have hc : Continuous h := (hf.1.comp Real.continuous_fourierChar).div' (hg.1.comp Real.continuous_fourierChar)
  have hpow : ∀ x : ℝ, (h x) ^ (m : ℕ) = 1 := fun x => by
    simp only [h, div_pow, hf.2]
    rw [baseLiftDiff_pow, div_self']
  have hconst := const_of_continuous_pow_eq_one m hc hpow
  refine ⟨h 0, hpow 0, fun v => ?_⟩
  rcases DiffOmegaPosCircle.exists_fourierChar_eq v with ⟨x, rfl⟩
  have hx : h x = h 0 := hconst x
  change f (Real.fourierChar x) = h 0 * g (Real.fourierChar x)
  rw [← hx]
  exact (div_mul_cancel _ _).symm

/-- C01a proved: every raw continuous lift lies in `liftGroup m ≤ Diff^ω_+(S¹)`. -/
theorem prop_continuous_lift_mem_diff_proved (m : ℕ+) (M : DiskAut) (f : Circle → Circle)
    (hf : IsContinuousLift m M f) :
    ∃ g : liftGroup m, ∀ v : Circle, (g : DiffOmegaPosCircle) v = f v := by
  obtain ⟨ω, _, hfeq⟩ := eq_rotation_mul_baseLiftDiff m M f hf
  refine ⟨rotationToLiftGroup m ω * baseLift m M, fun v => ?_⟩
  exact (hfeq v).symm

/-- C01b proved: each `M ∈ Aut(𝔻)` has exactly `m` continuous level-`m` lifts. -/
theorem prop_lift_card_proved (m : ℕ+) (M : DiskAut) :
    Nat.card { f : Circle → Circle // IsContinuousLift m M f } = (m : ℕ) := by
  let rootOfK : Fin (m : ℕ) → Circle := fun k => Real.fourierChar ((k.1 : ℝ) / (m : ℝ))
  have hroot_pow : ∀ k : Fin (m : ℕ), (rootOfK k) ^ (m : ℕ) = 1 := fun k => by
    apply Circle.coe_injective
    rw [Circle.coe_pow, Real.fourierChar_apply, ← Complex.exp_nat_mul]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast m.2.ne'
    have hmul : (m : ℂ) * (↑(2 * Real.pi * ((k.1 : ℝ) / (m : ℝ))) * I) =
        ((k.1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; field_simp [hmR]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    rfl
  let φ : Fin (m : ℕ) → { f : Circle → Circle // IsContinuousLift m M f } := fun k =>
    ⟨fun v => rootOfK k * baseLiftDiff m M v,
      ⟨continuous_const.mul (baseLiftDiff_isContinuousLift m M).1, fun v => by
        rw [mul_pow, hroot_pow k, one_mul, baseLiftDiff_pow]⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ heq
    have h1 := congrArg (fun g => g.1 1) heq
    dsimp only [φ] at h1
    have hr : rootOfK k₁ = rootOfK k₂ := mul_right_cancel h1
    obtain ⟨z, hz⟩ := exists_int_of_fourierChar_eq hr
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast m.2.ne'
    have hZ : (k₁.1 : ℤ) - (k₂.1 : ℤ) = z * (m : ℕ) := by
      have hdiv : ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (m : ℝ) = (z : ℝ) := by
        have : (k₁.1 : ℝ) / (m : ℝ) - (k₂.1 : ℝ) / (m : ℝ) = (z : ℝ) := by linarith
        linarith [sub_div (k₁.1 : ℝ) (k₂.1 : ℝ) (m : ℝ)]
      have : (k₁.1 : ℝ) - (k₂.1 : ℝ) = (z : ℝ) * (m : ℝ) := by
        field_simp [hmR] at hdiv; linarith
      exact_mod_cast this
    have hz0 : z = 0 := by
      have h1lt : (k₁.1 : ℤ) < (m : ℕ) := by exact_mod_cast k₁.2
      have h2lt : (k₂.1 : ℤ) < (m : ℕ) := by exact_mod_cast k₂.2
      nlinarith
    rw [hz0, zero_mul] at hZ
    have hk : k₁.1 = k₂.1 := by omega
    exact Fin.ext hk
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨f, hf⟩
    obtain ⟨ω, hω, hfeq⟩ := eq_rotation_mul_baseLiftDiff m M f hf
    obtain ⟨k, hk⟩ := exists_fin_of_pow_eq_one m hω
    refine ⟨k, Subtype.ext (funext fun v => ?_)⟩
    change rootOfK k * baseLiftDiff m M v = f v
    rw [hfeq v, hk]
    rfl
  rw [← Nat.card_eq_of_bijective φ ⟨hφ_inj, hφ_surj⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- If `M ∈ Aut(𝔻)` acts on `S¹` as multiplication by `ζ`, then `M` is a rotation (`M.shift = 0`). -/
lemma isRotation_of_evalCircle_eq_mul (M : DiskAut) (ζ : Circle)
    (h : ∀ w : Circle, M.evalCircle w = ζ * w) : M.IsRotation := by
  have hC : ∀ w : Circle, (M.rot : ℂ) * ((w : ℂ) + (M.shift : ℂ)) =
      (ζ : ℂ) * (w : ℂ) * (1 + conj (M.shift : ℂ) * (w : ℂ)) := fun w => by
    have hw := congrArg Subtype.val (h w)
    simp only [DiskAut.coe_evalCircle, DiskAut.evalC, Circle.coe_mul] at hw
    have hd : 1 + conj (M.shift : ℂ) * (w : ℂ) ≠ 0 :=
      DiskAut.denom_ne_zero_of_norm_le_one M.shift (le_of_eq w.norm_coe)
    exact (div_eq_iff hd).mp hw
  have h1 := hC 1
  have hm1 := hC (-1)
  have hI_mem : (I : ℂ) ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.mpr Complex.norm_I
  have hI := hC ⟨I, hI_mem⟩
  simp only [Circle.coe_one, Circle.coe_neg, mul_one, mul_neg] at h1 hm1
  change (M.rot : ℂ) * (I + (M.shift : ℂ)) = (ζ : ℂ) * I * (1 + conj (M.shift : ℂ) * I) at hI
  have hrot : (M.rot : ℂ) = (ζ : ℂ) := by
    have h2 : 2 * (M.rot : ℂ) = 2 * (ζ : ℂ) := by linear_combination h1 - hm1
    exact mul_left_cancel₀ two_ne_zero h2
  have ha1 : (M.shift : ℂ) = conj (M.shift : ℂ) := by
    have h2 : 2 * (ζ : ℂ) * (M.shift : ℂ) = 2 * (ζ : ℂ) * conj (M.shift : ℂ) := by
      rw [hrot] at h1 hm1
      linear_combination h1 + hm1
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ζ.coe_ne_zero) h2
  have ha2 : (M.shift : ℂ) = -conj (M.shift : ℂ) := by
    rw [hrot] at hI
    have h2 : (ζ : ℂ) * (M.shift : ℂ) = (ζ : ℂ) * (-conj (M.shift : ℂ)) := by
      linear_combination hI + (ζ : ℂ) * conj (M.shift : ℂ) * Complex.I_sq
    exact mul_left_cancel₀ ζ.coe_ne_zero h2
  have ha0 : (M.shift : ℂ) = 0 := by
    have : 2 * (M.shift : ℂ) = 0 := by linear_combination ha1 + ha2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  exact Complex.UnitDisc.coe_injective ha0

/-- C01c proved: `f ∈ G_m` projecting to `M` is a rotation iff `M.IsRotation`. -/
theorem prop_lift_mem_rotation_iff_proved (m : ℕ+) (M : DiskAut) (f : DiffOmegaPosCircle)
    (hf : ∀ v : Circle, (f v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ))) :
    f ∈ DiffOmegaPosCircle.rotationGroup ↔ M.IsRotation := by
  constructor
  · rintro ⟨ρ, rfl⟩
    apply isRotation_of_evalCircle_eq_mul M (ρ ^ (m : ℕ))
    intro w
    rcases DiffOmegaPosCircle.exists_fourierChar_eq w with ⟨t, rfl⟩
    let v : Circle := Real.fourierChar (t / (m : ℝ))
    have hvm : v ^ (m : ℕ) = Real.fourierChar t := by
      apply Circle.coe_injective
      rw [Circle.coe_pow, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_nat_mul]
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast m.2.ne'
      congr 1; push_cast; field_simp [hmR]
    have hv := hf v
    rw [hvm] at hv
    simpa [DiffOmegaPosCircle.rotationHom, DiffOmegaPosCircle.rotation_apply, mul_pow, hvm] using hv.symm
  · intro hrot
    rcases DiffOmegaPosCircle.exists_fourierChar_eq M.rot with ⟨t, ht⟩
    let ρ : Circle := Real.fourierChar (t / (m : ℝ))
    have hρm : ρ ^ (m : ℕ) = M.rot := by
      rw [← ht]
      apply Circle.coe_injective
      rw [Circle.coe_pow, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_nat_mul]
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast m.2.ne'
      congr 1; push_cast; field_simp [hmR]
    have hshift0 : M.shift = 0 := hrot
    have hρ_lift : IsContinuousLift m M (DiffOmegaPosCircle.rotation ρ) := by
      refine ⟨continuous_const.mul continuous_id, fun v => ?_⟩
      apply Circle.coe_injective
      rw [DiffOmegaPosCircle.rotation_apply, mul_pow, hρm, DiskAut.coe_evalCircle, DiskAut.evalC,
        hshift0]
      simp [Circle.coe_mul]
    have hf_lift : IsContinuousLift m M f := ⟨continuous_of_diffOmegaPosCircle f, hf⟩
    obtain ⟨ω₁, _, hf1⟩ := eq_rotation_mul_baseLiftDiff m M f hf_lift
    obtain ⟨ω₂, _, hρ2⟩ := eq_rotation_mul_baseLiftDiff m M (DiffOmegaPosCircle.rotation ρ) hρ_lift
    refine ⟨ω₁ * ω₂⁻¹ * ρ, ?_⟩
    apply DiffOmegaPosCircle.ext
    apply Equiv.ext
    intro v
    have h1 := hf1 v
    have h2 := hρ2 v
    change (ω₁ * ω₂⁻¹ * ρ) * v = f v
    rw [h1]
    change ω₁ * ω₂⁻¹ * ρ * v = ω₁ * baseLiftDiff m M v
    have h2' : ρ * v = ω₂ * baseLiftDiff m M v := h2
    rw [mul_assoc, h2']
    group

/-- C09a proved (Lemma 3.1): circle-invariance and unique lift extension along `S¹` for
arbitrary positive level sequences and disk automorphisms. -/
theorem lemma_3_1_circle_branches_proved (r : ℕ) (ms : Fin r → ℕ+) (Ms : Fin r → DiskAut)
    (v : Fin (r + 1) → ℂ)
    (hchain : ∀ j : Fin r,
      1 + conj ((Ms j).shift : ℂ) * (v j.castSucc) ^ (ms j : ℕ) ≠ 0 ∧
      (v j.succ) ^ (ms j : ℕ) = (Ms j).evalC ((v j.castSucc) ^ (ms j : ℕ)))
    (hs1 : ∃ k : Fin (r + 1), ‖v k‖ = 1) :
    (∀ k : Fin (r + 1), ‖v k‖ = 1) ∧
    ∃ (fs : ∀ j : Fin r, liftGroup (ms j)),
      (∀ j : Fin r, IsContinuousLift (ms j) (Ms j) (fs j : DiffOmegaPosCircle)) ∧
      (∀ (j : Fin r) (c : Circle), (c : ℂ) = v j.castSucc →
        ((fs j : DiffOmegaPosCircle) c : ℂ) = v j.succ) ∧
      (∀ (j : Fin r) (g : Circle → Circle),
        IsContinuousLift (ms j) (Ms j) g →
        (∀ c : Circle, (c : ℂ) = v j.castSucc → (g c : ℂ) = v j.succ) →
        ∀ u : Circle, g u = (fs j : DiffOmegaPosCircle) u) := by
  have hstep_fwd : ∀ j : Fin r, ‖v j.castSucc‖ = 1 → ‖v j.succ‖ = 1 := by
    intro j hj
    have hpow1 : ‖(v j.castSucc) ^ (ms j : ℕ)‖ = 1 := by rw [norm_pow, hj, one_pow]
    let c : Circle := ⟨(v j.castSucc) ^ (ms j : ℕ), mem_sphere_zero_iff_norm.mpr hpow1⟩
    have hnorm := (Ms j).norm_evalC_eq_one c
    have hEq := (hchain j).2
    have hnorm_succ : ‖(v j.succ) ^ (ms j : ℕ)‖ = 1 := by
      rw [hEq]; exact hnorm
    rw [norm_pow] at hnorm_succ
    have hpos : 0 < (ms j : ℕ) := (ms j).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖v j.succ‖ ^ (ms j : ℕ) < 1 := pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
      linarith
    · have : 1 < ‖v j.succ‖ ^ (ms j : ℕ) := one_lt_pow₀ hgt hpos.ne'
      linarith
  have hstep_bwd : ∀ j : Fin r, ‖v j.succ‖ = 1 → ‖v j.castSucc‖ = 1 := by
    intro j hj
    have hpow1 : ‖(v j.succ) ^ (ms j : ℕ)‖ = 1 := by rw [norm_pow, hj, one_pow]
    have h1 := (hchain j).1
    have h2 := (hchain j).2
    have hns : Complex.normSq ((Ms j).evalC ((v j.castSucc) ^ (ms j : ℕ))) = 1 := by
      rw [← h2, Complex.normSq_eq_norm_sq, hpow1, one_pow]
    simp only [DiskAut.evalC, map_div₀, map_mul, Circle.normSq_coe, one_mul] at hns
    have hden_pos : 0 < Complex.normSq (1 + conj ((Ms j).shift : ℂ) * (v j.castSucc) ^ (ms j : ℕ)) :=
      Complex.normSq_pos.mpr h1
    have hnum_eq : Complex.normSq ((v j.castSucc) ^ (ms j : ℕ) + ((Ms j).shift : ℂ)) =
        Complex.normSq (1 + conj ((Ms j).shift : ℂ) * (v j.castSucc) ^ (ms j : ℕ)) := by
      exact (div_eq_one_iff_eq hden_pos.ne').mp hns
    have hdiff := DiskAut.normSq_denom_sub_num ((Ms j).shift : ℂ) ((v j.castSucc) ^ (ms j : ℕ))
    rw [hnum_eq, sub_self] at hdiff
    have ha_pos : 0 < 1 - Complex.normSq ((Ms j).shift : ℂ) := sub_pos.mpr (Ms j).shift.normSq_lt_one
    have hz1 : Complex.normSq ((v j.castSucc) ^ (ms j : ℕ)) = 1 := by
      have := (mul_eq_zero.mp hdiff.symm).resolve_left ha_pos.ne'
      linarith
    rw [Complex.normSq_eq_norm_sq] at hz1
    have hnorm_pow : ‖(v j.castSucc) ^ (ms j : ℕ)‖ = 1 := by nlinarith [norm_nonneg ((v j.castSucc) ^ (ms j : ℕ))]
    rw [norm_pow] at hnorm_pow
    have hpos : 0 < (ms j : ℕ) := (ms j).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖v j.castSucc‖ ^ (ms j : ℕ) < 1 := pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
      linarith
    · have : 1 < ‖v j.castSucc‖ ^ (ms j : ℕ) := one_lt_pow₀ hgt hpos.ne'
      linarith
  have hall : ∀ k : Fin (r + 1), ‖v k‖ = 1 := by
    rcases hs1 with ⟨k0, hk0⟩
    have hup : ∀ d : ℕ, ∀ (h : k0.1 + d < r + 1), ‖v ⟨k0.1 + d, h⟩‖ = 1 := by
      intro d
      induction d with
      | zero => intro h; simpa using hk0
      | succ d ih =>
        intro h
        have hprev : k0.1 + d < r := by omega
        exact hstep_fwd ⟨k0.1 + d, hprev⟩ (ih (by omega))
    have hdown : ∀ d : ℕ, ∀ (h : d ≤ k0.1), ‖v ⟨k0.1 - d, by omega⟩‖ = 1 := by
      intro d
      induction d with
      | zero => intro _; simpa using hk0
      | succ d ih =>
        intro h
        have hlt : k0.1 - (d + 1) < r := by omega
        have hsucc : (⟨k0.1 - (d + 1), hlt⟩ : Fin r).succ = ⟨k0.1 - d, by omega⟩ := by
          ext; dsimp; omega
        have hprev := ih (by omega)
        rw [← hsucc] at hprev
        exact hstep_bwd ⟨k0.1 - (d + 1), hlt⟩ hprev
    intro k
    by_cases hle : k0.1 ≤ k.1
    · have := hup (k.1 - k0.1) (by omega)
      have hidx : (⟨k0.1 + (k.1 - k0.1), by omega⟩ : Fin (r + 1)) = k := by ext; dsimp; omega
      rw [hidx] at this; exact this
    · have := hdown (k0.1 - k.1) (by omega)
      have hidx : (⟨k0.1 - (k0.1 - k.1), by omega⟩ : Fin (r + 1)) = k := by ext; dsimp; omega
      rw [hidx] at this; exact this
  refine ⟨hall, ?_⟩
  let vc : Fin (r + 1) → Circle := fun k => ⟨v k, mem_sphere_zero_iff_norm.mpr (hall k)⟩
  let ω : Fin r → Circle := fun j => vc j.succ / baseLiftDiff (ms j) (Ms j) (vc j.castSucc)
  have hω_pow : ∀ j : Fin r, (ω j) ^ (ms j : ℕ) = 1 := fun j => by
    simp only [ω, div_pow, baseLiftDiff_pow]
    have hEq : (vc j.succ) ^ (ms j : ℕ) = (Ms j).evalCircle ((vc j.castSucc) ^ (ms j : ℕ)) := by
      apply Circle.coe_injective
      rw [Circle.coe_pow, DiskAut.coe_evalCircle, Circle.coe_pow]
      exact (hchain j).2
    rw [hEq, div_self']
  let fs : ∀ j : Fin r, liftGroup (ms j) := fun j =>
    rotationToLiftGroup (ms j) (ω j) * baseLift (ms j) (Ms j)
  refine ⟨fs, fun j => ?_, fun j c hc => ?_, fun j g hg hgv u => ?_⟩
  · refine ⟨continuous_of_diffOmegaPosCircle (fs j).1, fun u => ?_⟩
    change (ω j * baseLiftDiff (ms j) (Ms j) u) ^ (ms j : ℕ) =
      (Ms j).evalCircle (u ^ (ms j : ℕ))
    rw [mul_pow, hω_pow j, one_mul, baseLiftDiff_pow]
  · have hceq : c = vc j.castSucc := Circle.coe_injective hc
    rw [hceq]
    change ((ω j * baseLiftDiff (ms j) (Ms j) (vc j.castSucc) : Circle) : ℂ) = v j.succ
    have hcancel : ω j * baseLiftDiff (ms j) (Ms j) (vc j.castSucc) = vc j.succ :=
      div_mul_cancel _ _
    rw [hcancel]
  · obtain ⟨ωg, _, hgeq⟩ := eq_rotation_mul_baseLiftDiff (ms j) (Ms j) g hg
    have h0 : g (vc j.castSucc) = vc j.succ := Circle.coe_injective (hgv (vc j.castSucc) rfl)
    have h0' : ωg * baseLiftDiff (ms j) (Ms j) (vc j.castSucc) =
        ω j * baseLiftDiff (ms j) (Ms j) (vc j.castSucc) := by
      have h1 : g (vc j.castSucc) = ωg * baseLiftDiff (ms j) (Ms j) (vc j.castSucc) := hgeq (vc j.castSucc)
      rw [← h1, h0]
      exact (div_mul_cancel _ _).symm
    have hωeq : ωg = ω j := mul_right_cancel h0'
    rw [hgeq u, hωeq]
    rfl

end CircleLift

end MobiusLifts
