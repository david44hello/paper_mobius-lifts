/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import MobiusLifts.Defs.CircleLine
public import MobiusLifts.Defs.PathDefs
public import MobiusLifts.Proofs.CircleLift
public import MobiusLifts.Proofs.AmalgamCore
public import MobiusLifts.Proofs.DiskEngines
public import MobiusLifts.Proofs.KummerEndAction
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Ultrafilter-Germ Analytic Embedding, Lemma 3.2, and §5.5 Displacement Uniqueness

Constructs the concrete ultrafilter-germ field `UF := Filter.Germ ufZero ℂ` for an ultrafilter
`ufZero ≤ 𝓝[≠] (0 : ℝ)` and its algebraic closure `UFAlg := AlgebraicClosure UF`.
Using `IsAlgClosed.lift`, real-analytic circle-lift realization (`CircleLift.baseLiftDiff`),
the analytic identity theorem (`AnalyticOnNhd.eq_of_frequently_eq`), and the level-induction
uniqueness theorem (`AmalgamCore.unique_reduced_word_of_sub_injective`), proves:
1. `lemma_3_2_intermediate_powers_proved` (Lemma 3.2).
2. `chainWord_dispList_eq_of_same_endpoints` and `chainWord_dispList_finite_of_finite_endpoints`
   (§5.5 finite displacement lists for fixed endpoints / finite orbit).
-/

@[expose] public section

open Complex Filter Topology Set Polynomial
open scoped ComplexConjugate

namespace MobiusLifts

namespace UltrafilterField

open CircleLift AmalgamCore

noncomputable section

/-! ### Part 0: Algebraic helpers (self-contained field closure of algebraic elements) -/

private lemma isAlgebraic_inv_field {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {x : Ω} (hx : IsAlgebraic F x) : IsAlgebraic F x⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact isAlgebraic_zero
  · rcases hx with ⟨P, hP_ne, hP_eval⟩
    refine ⟨P.reverse, ?_, ?_⟩
    · intro hrev
      have hne0 : P.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP_ne
      have hcoeff : P.reverse.leadingCoeff = P.trailingCoeff := Polynomial.reverse_leadingCoeff P
      rw [hrev, Polynomial.leadingCoeff_zero] at hcoeff
      exact hne0 hcoeff.symm
    · let _ : Invertible x := invertibleOfNonzero hx0
      rw [Polynomial.aeval_def, ← invOf_eq_inv x, Polynomial.eval₂_reverse_eq_zero_iff]
      simpa [Polynomial.aeval_def] using hP_eval

private lemma isAlgebraic_div_field {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {a b : Ω} (ha : IsAlgebraic F a) (hb : IsAlgebraic F b) : IsAlgebraic F (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul (isAlgebraic_inv_field hb)

private def algSubalgebra (F : Type*) (Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] :
    Subalgebra F Ω where
  carrier := { x : Ω | IsAlgebraic F x }
  mul_mem' := fun ha hb => ha.mul hb
  one_mem' := isAlgebraic_one
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := isAlgebraic_zero
  algebraMap_mem' := fun c => isAlgebraic_algebraMap c

private def algIntermediateField (F : Type*) (Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] :
    IntermediateField F Ω :=
  (algSubalgebra F Ω).toIntermediateField (fun _ hx => isAlgebraic_inv_field hx)

/-! ### Part 1: DiskAut rigidity on `S¹` and rotation commutation -/

lemma DiskAut.ofCircle_one : DiskAut.ofCircle 1 = 1 := by
  ext <;> rfl

lemma DiskAut.ofCircle_inv (ζ : Circle) : (DiskAut.ofCircle ζ)⁻¹ = DiskAut.ofCircle ζ⁻¹ := by
  ext
  · rfl
  · change (-(ζ • (0 : Complex.UnitDisc)) : ℂ) = 0
    simp

/-- Two disk automorphisms that agree pointwise on `S¹` are equal. -/
lemma DiskAut.eq_of_evalCircle_eq {A B : DiskAut}
    (h : ∀ u : Circle, A.evalCircle u = B.evalCircle u) : A = B := by
  suffices hC : B⁻¹ * A = 1 by
    calc A = B * (B⁻¹ * A) := by group
      _ = B * 1 := by rw [hC]
      _ = B := mul_one B
  set C : DiskAut := B⁻¹ * A
  have hfix : ∀ u : Circle, C.evalC (u : ℂ) = (u : ℂ) := by
    intro u
    have h1 : (B⁻¹).evalCircle (A.evalCircle u) = (B⁻¹).evalCircle (B.evalCircle u) :=
      congrArg (B⁻¹).evalCircle (h u)
    have hL : ((B⁻¹).evalCircle (A.evalCircle u) : ℂ) = C.evalC (u : ℂ) := by
      change (B⁻¹).evalC (A.evalC (u : ℂ)) = (B⁻¹.mul A).evalC (u : ℂ)
      exact (DiskAut.mul_evalC B⁻¹ A (le_of_eq u.norm_coe)).symm
    have hR : ((B⁻¹).evalCircle (B.evalCircle u) : ℂ) = (u : ℂ) := by
      change (B⁻¹).evalC (B.evalC (u : ℂ)) = (u : ℂ)
      exact DiskAut.inv_evalC B (le_of_eq u.norm_coe)
    rw [← hL, h1, hR]
  have hrel : ∀ u : Circle,
      (C.rot : ℂ) * ((u : ℂ) + (C.shift : ℂ)) =
        (u : ℂ) * (1 + conj (C.shift : ℂ) * (u : ℂ)) := by
    intro u
    have hden : 1 + conj (C.shift : ℂ) * (u : ℂ) ≠ 0 :=
      DiskAut.denom_ne_zero_of_norm_le_one C.shift (le_of_eq u.norm_coe)
    have hf := hfix u
    unfold DiskAut.evalC at hf
    exact (div_eq_iff hden).mp hf
  let u1 : Circle := 1
  let um1 : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let uI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have h1 := hrel u1
  have hm1 := hrel um1
  have hI := hrel uI
  change (C.rot : ℂ) * (1 + (C.shift : ℂ)) = 1 * (1 + conj (C.shift : ℂ) * 1) at h1
  change (C.rot : ℂ) * (-1 + (C.shift : ℂ)) = (-1) * (1 + conj (C.shift : ℂ) * (-1)) at hm1
  change (C.rot : ℂ) * (Complex.I + (C.shift : ℂ)) =
    Complex.I * (1 + conj (C.shift : ℂ) * Complex.I) at hI
  have hrot : (C.rot : ℂ) = 1 := by
    have h2 : (2 : ℂ) * (C.rot : ℂ) = 2 := by linear_combination h1 - hm1
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using h2)
  have hshift_conj : (C.shift : ℂ) = conj (C.shift : ℂ) := by
    rw [hrot] at h1
    linear_combination h1
  have hshift_neg : (C.shift : ℂ) = -conj (C.shift : ℂ) := by
    rw [hrot] at hI
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination hI + conj (C.shift : ℂ) * hI2
  have hshift : (C.shift : ℂ) = 0 := by
    have h2 : (2 : ℂ) * (C.shift : ℂ) = 0 := by linear_combination hshift_conj + hshift_neg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  ext
  · exact hrot
  · exact hshift

/-- If a connector `M` satisfies `M * R(ζ₁) = R(ζ₂) * M`, then `ζ₁ = 1` and `ζ₂ = 1`. -/
lemma connector_conj_rot_eq_one {M : DiskAut} (hM : M.IsConnector) {ζ₁ ζ₂ : Circle}
    (h : M * DiskAut.ofCircle ζ₁ = DiskAut.ofCircle ζ₂ * M) :
    ζ₁ = 1 ∧ ζ₂ = 1 := by
  have hshift_ne : (M.shift : ℂ) ≠ 0 := by
    have hs := (DiskAut.isConnector_iff_shift_ne_zero M).mp hM
    intro h0
    exact hs (Complex.UnitDisc.coe_injective h0)
  have hM0_ne : M.evalC 0 ≠ 0 := by
    have h0 : M.evalC 0 = (M.rot : ℂ) * (M.shift : ℂ) := by simp [DiskAut.evalC]
    rw [h0]
    exact mul_ne_zero M.rot.coe_ne_zero hshift_ne
  have hζ2 : ζ₂ = 1 := by
    have hev : (M.mul (DiskAut.ofCircle ζ₁)).evalC 0 = ((DiskAut.ofCircle ζ₂).mul M).evalC 0 :=
      congrArg (fun G : DiskAut => G.evalC 0) h
    rw [DiskAut.mul_evalC M (DiskAut.ofCircle ζ₁) (by norm_num),
        DiskAut.mul_evalC (DiskAut.ofCircle ζ₂) M (by norm_num)] at hev
    have hR1 : (DiskAut.ofCircle ζ₁).evalC 0 = 0 := by simp [DiskAut.ofCircle, DiskAut.evalC]
    have hR2 : (DiskAut.ofCircle ζ₂).evalC (M.evalC 0) = (ζ₂ : ℂ) * M.evalC 0 := by
      simp [DiskAut.ofCircle, DiskAut.evalC]
    rw [hR1, hR2] at hev
    have h1 : (1 : ℂ) * M.evalC 0 = (ζ₂ : ℂ) * M.evalC 0 := by simpa using hev
    exact Circle.coe_injective (mul_right_cancel₀ hM0_ne h1).symm
  have hζ1 : ζ₁ = 1 := by
    rw [hζ2, DiskAut.ofCircle_one, one_mul] at h
    have hmul : DiskAut.ofCircle ζ₁ = 1 := by
      calc DiskAut.ofCircle ζ₁ = M⁻¹ * (M * DiskAut.ofCircle ζ₁) := by group
        _ = M⁻¹ * M := by rw [h]
        _ = 1 := inv_mul_cancel M
    have hev := congrArg (fun G : DiskAut => G.evalC 1) hmul
    have hL : (DiskAut.ofCircle ζ₁).evalC 1 = (ζ₁ : ℂ) := by
      simp [DiskAut.ofCircle, DiskAut.evalC]
    have hR : (1 : DiskAut).evalC 1 = 1 := by
      change DiskAut.one.evalC 1 = 1
      simp [DiskAut.one, DiskAut.evalC]
    rw [hL, hR] at hev
    exact Circle.coe_injective hev
  exact ⟨hζ1, hζ2⟩

/-! ### Part 2: Concrete ultrafilter field `UF` and algebraically closed field `UFAlg` -/

/-- A fixed nonprincipal ultrafilter `ufZero` on `ℝ` converging to `0` through `ℝ \ {0}`. -/
def ufZero : Ultrafilter ℝ :=
  (Ultrafilter.exists_le (𝓝[≠] (0 : ℝ))).choose

lemma ufZero_le : (ufZero : Filter ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
  (Ultrafilter.exists_le (𝓝[≠] (0 : ℝ))).choose_spec

/-- The concrete ultrafilter-germ field `UF := Filter.Germ ufZero ℂ`. -/
abbrev UF : Type := Filter.Germ (ufZero : Filter ℝ) ℂ

/-- The algebraically closed field `UFAlg := AlgebraicClosure UF`. -/
abbrev UFAlg : Type := AlgebraicClosure UF

/-- Constant-germ ring homomorphism `ℂ →+* UF`. -/
def constToUF : ℂ →+* UF where
  toFun c := Filter.Germ.const c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance instAlgebraComplexUF : Algebra ℂ UF :=
  constToUF.toAlgebra

instance instAlgebraComplexUFAlg : Algebra ℂ UFAlg :=
  ((algebraMap UF UFAlg).comp (algebraMap ℂ UF)).toAlgebra

/-- Explicit `ℂ`-algebra embedding `UF →ₐ[ℂ] UFAlg` (avoids any `SMul` diamond on `Filter.Germ`). -/
def ufToAlg : UF →ₐ[ℂ] UFAlg where
  toRingHom := algebraMap UF UFAlg
  commutes' _ := rfl

lemma ufToAlg_apply (x : UF) : ufToAlg x = algebraMap UF UFAlg x := rfl

lemma algebraMap_complex_UF (c : ℂ) :
    algebraMap ℂ UF c = ((fun _ : ℝ => c) : UF) := rfl

lemma aeval_germ (f : ℝ → ℂ) (P : Polynomial ℂ) :
    Polynomial.aeval (f : UF) P = ((fun x : ℝ => P.eval (f x)) : UF) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, Polynomial.eval_add]
    rfl
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, algebraMap_complex_UF]
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ]
      rfl

/-- The germ of `x ↦ e^{2πix}` in `UF`. -/
def fourierGerm : UF :=
  ((fun x : ℝ => (Real.fourierChar x : ℂ)) : UF)

lemma fourierChar_injOn_Ioo :
    Set.InjOn (fun x : ℝ => (Real.fourierChar x : ℂ)) (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
  intro x hx y hy hxy
  have hC : Real.fourierChar x = Real.fourierChar y := Circle.coe_injective hxy
  obtain ⟨k, hk⟩ := exists_int_of_fourierChar_eq hC
  have hlt1 : |(k : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hk0 : k = 0 := by
    have h1 : -1 < k ∧ k < 1 := by
      have habs := abs_lt.mp hlt1
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    omega
  rw [hk0] at hk
  simpa using hk

/-- `fourierGerm` is transcendental over `ℂ` in `UF`. -/
lemma transcendental_fourierGerm : Transcendental ℂ fourierGerm := by
  intro ⟨P, hP_ne, hP_eval⟩
  rw [fourierGerm, aeval_germ] at hP_eval
  have hzero : ((fun x : ℝ => P.eval (Real.fourierChar x : ℂ)) : UF) =
      ((fun _ : ℝ => (0 : ℂ)) : UF) := hP_eval
  have hev : {x : ℝ | P.eval (Real.fourierChar x : ℂ) = 0} ∈ (ufZero : Filter ℝ) := by
    exact Filter.Germ.coe_eq.mp hzero
  -- Only finitely many `x ∈ (-1/2, 1/2)` can satisfy `P.eval (fourierChar x) = 0`
  let S : Set ℝ := {x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) | P.eval (Real.fourierChar x : ℂ) = 0}
  have hS_fin : S.Finite := by
    have hroots : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    apply Set.Finite.of_finite_image (f := fun x : ℝ => (Real.fourierChar x : ℂ))
    · refine hroots.subset ?_
      rintro z ⟨x, hx, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
        Polynomial.IsRoot.def]
      exact hx.2
    · exact fourierChar_injOn_Ioo.mono (fun x hx => hx.1)
  -- Remove `0` from `S`; the remaining finite set stays away from `0`
  let T : Set ℝ := S \ {0}
  have hT_fin : T.Finite := hS_fin.subset Set.sdiff_subset
  let δ : ℝ := if h : hT_fin.toFinset.Nonempty then
      min (1 / 2) (hT_fin.toFinset.inf' h (fun x => |x|))
    else 1 / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with h
    · apply lt_min (by norm_num)
      rw [Finset.lt_inf'_iff]
      intro x hx
      have hxT : x ∈ T := hT_fin.mem_toFinset.mp hx
      exact abs_pos.mpr hxT.2
    · norm_num
  have hnhd : (Set.Ioo (-δ) δ \ {0}) ∈ (𝓝[≠] (0 : ℝ)) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioo (-δ) δ, isOpen_Ioo, ⟨by linarith, hδ_pos⟩, ?_⟩
    intro x hx
    exact ⟨hx.1, hx.2⟩
  have hmem_both : ({x : ℝ | P.eval (Real.fourierChar x : ℂ) = 0} ∩ (Set.Ioo (-δ) δ \ {0})) ∈
      (ufZero : Filter ℝ) :=
    Filter.inter_mem hev (ufZero_le hnhd)
  obtain ⟨x, hx_root, hx_Ioo, hx_ne0⟩ := Filter.nonempty_of_mem hmem_both
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hx_S : x ∈ S := ⟨⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩, hx_root⟩
  have hx_T : x ∈ T := ⟨hx_S, hx_ne0⟩
  have hne : hT_fin.toFinset.Nonempty := ⟨x, hT_fin.mem_toFinset.mpr hx_T⟩
  have hinf_le : hT_fin.toFinset.inf' hne (fun y => |y|) ≤ |x| :=
    Finset.inf'_le (fun y => |y|) (hT_fin.mem_toFinset.mpr hx_T)
  have hδ_le_abs : δ ≤ |x| := by
    dsimp [δ]
    simp only [hne, ↓reduceDIte]
    exact le_trans (min_le_right _ _) hinf_le
  have habs_lt : |x| < δ := abs_lt.mpr ⟨hx_Ioo.1, hx_Ioo.2⟩
  linarith

/-- `ufToAlg fourierGerm` is transcendental over `ℂ` in `UFAlg`. -/
lemma transcendental_fourierGerm_alg :
    Transcendental ℂ (ufToAlg fourierGerm) := by
  intro ⟨P, hP_ne, hP_eval⟩
  apply transcendental_fourierGerm
  refine ⟨P, hP_ne, ?_⟩
  apply ufToAlg.injective
  rw [map_zero]
  change ufToAlg (Polynomial.aeval fourierGerm P) = 0
  have hcomm : ufToAlg (Polynomial.aeval fourierGerm P) =
      Polynomial.aeval (ufToAlg fourierGerm) P :=
    (Polynomial.aeval_algHom_apply ufToAlg fourierGerm P).symm
  rw [hcomm]
  exact hP_eval

/-! ### Part 3: Real-analyticity of circle diffeomorphisms & identity principle in `UF` -/

/-- The germ in `UF` associated to `F : DiffOmegaPosCircle`, namely `x ↦ (F(e^{2πix}) : ℂ)`. -/
def circleGerm (F : DiffOmegaPosCircle) : UF :=
  ((fun x : ℝ => (F (Real.fourierChar x) : ℂ)) : UF)

lemma analyticOnNhd_circle_fun (F : DiffOmegaPosCircle) :
    AnalyticOnNhd ℝ (fun x : ℝ => (F (Real.fourierChar x) : ℂ)) Set.univ := by
  rcases F.hasLift with ⟨G, _, hG⟩
  have heq : (fun x : ℝ => (F (Real.fourierChar x) : ℂ)) =
      (fun x : ℝ => (Real.fourierChar (G x) : ℂ)) := by
    funext x; rw [hG x]
  rw [heq]
  intro x _
  have hfourier : AnalyticAt ℝ (fun y : ℝ => (Real.fourierChar y : ℂ)) (G x) := by
    have hlin : AnalyticAt ℝ (fun y : ℝ => ((2 * Real.pi * y : ℝ) : ℂ) * I) (G x) := by
      have h1 : AnalyticAt ℝ (fun y : ℝ => (y : ℂ)) (G x) := Complex.ofRealCLM.analyticAt (G x)
      have h2 : AnalyticAt ℝ (fun y : ℝ => (2 * Real.pi * I : ℂ) * (y : ℂ)) (G x) :=
        analyticAt_const.mul h1
      convert h2 using 1
      ext y; push_cast; ring
    have hexp : AnalyticAt ℝ (fun y : ℝ => Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * I)) (G x) :=
      (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hlin
    convert hexp using 1
    ext y; exact Real.fourierChar_apply y
  exact hfourier.comp (G.analytic x (mem_univ x))

/-- Identity principle: two circle diffeomorphisms with equal germs in `UF` are equal. -/
lemma eq_of_circleGerm_eq {F₁ F₂ : DiffOmegaPosCircle}
    (h : circleGerm F₁ = circleGerm F₂) : F₁ = F₂ := by
  have hev : {x : ℝ | (F₁ (Real.fourierChar x) : ℂ) = (F₂ (Real.fourierChar x) : ℂ)} ∈
      (ufZero : Filter ℝ) := Filter.Germ.coe_eq.mp h
  have hfreq : ∃ᶠ x in 𝓝[≠] (0 : ℝ),
      (F₁ (Real.fourierChar x) : ℂ) = (F₂ (Real.fourierChar x) : ℂ) := by
    rw [Filter.frequently_iff]
    intro U hU
    have hmem : ({x : ℝ | (F₁ (Real.fourierChar x) : ℂ) = (F₂ (Real.fourierChar x) : ℂ)} ∩ U) ∈
        (ufZero : Filter ℝ) := Filter.inter_mem hev (ufZero_le hU)
    obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem hmem
    exact ⟨x, hx2, hx1⟩
  have hfun : (fun x : ℝ => (F₁ (Real.fourierChar x) : ℂ)) =
      (fun x : ℝ => (F₂ (Real.fourierChar x) : ℂ)) :=
    AnalyticOnNhd.eq_of_frequently_eq (analyticOnNhd_circle_fun F₁)
      (analyticOnNhd_circle_fun F₂) hfreq
  apply DiffOmegaPosCircle.ext
  apply Equiv.ext
  intro v
  obtain ⟨x, rfl⟩ := DiffOmegaPosCircle.exists_fourierChar_eq v
  exact Circle.coe_injective (congrFun hfun x)

lemma circleGerm_rotation_mul (ρ : Circle) (F : DiffOmegaPosCircle) :
    circleGerm (DiffOmegaPosCircle.rotation ρ * F) =
      algebraMap ℂ UF (ρ : ℂ) * circleGerm F := by
  change ((fun x : ℝ => ((ρ * F (Real.fourierChar x) : Circle) : ℂ)) : UF) =
    ((fun x : ℝ => (ρ : ℂ) * (F (Real.fourierChar x) : ℂ)) : UF)
  congr 1

lemma circleGerm_evalField_baseLift (m : ℕ+) (M : DiskAut) (F : DiffOmegaPosCircle) :
    (circleGerm (baseLiftDiff m M * F)) ^ (m : ℕ) =
      M.evalField ((circleGerm F) ^ (m : ℕ)) := by
  have hpow : ∀ (G : DiffOmegaPosCircle),
      (circleGerm G) ^ (m : ℕ) = ((fun x : ℝ => ((G (Real.fourierChar x) : ℂ)) ^ (m : ℕ)) : UF) := by
    intro G
    change (((fun x : ℝ => (G (Real.fourierChar x) : ℂ)) : UF)) ^ (m : ℕ) = _
    induction (m : ℕ) with
    | zero => rfl
    | succ k ih => rw [pow_succ, ih]; rfl
  rw [hpow, hpow]
  unfold DiskAut.evalField
  have hden_ne : ∀ x : ℝ,
      1 + conj (M.shift : ℂ) * ((F (Real.fourierChar x) : ℂ)) ^ (m : ℕ) ≠ 0 := by
    intro x
    have hnorm : ‖((F (Real.fourierChar x) : ℂ)) ^ (m : ℕ)‖ ≤ 1 := by
      rw [norm_pow, Circle.norm_coe, one_pow]
    exact DiskAut.denom_ne_zero_of_norm_le_one M.shift hnorm
  have hden_germ_ne :
      (1 : UF) + algebraMap ℂ UF (conj (M.shift : ℂ)) *
        ((fun x : ℝ => ((F (Real.fourierChar x) : ℂ)) ^ (m : ℕ)) : UF) ≠ 0 := by
    intro h0
    have hev : {x : ℝ | 1 + conj (M.shift : ℂ) * ((F (Real.fourierChar x) : ℂ)) ^ (m : ℕ) = 0} ∈
        (ufZero : Filter ℝ) := Filter.Germ.coe_eq.mp h0
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hev
    exact hden_ne x hx
  rw [eq_div_iff hden_germ_ne]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards with x
  have hlift := baseLiftDiff_pow m M (F (Real.fourierChar x))
  have hliftC : (((baseLiftDiff m M (F (Real.fourierChar x)) : Circle) : ℂ)) ^ (m : ℕ) =
      M.evalC (((F (Real.fourierChar x) : ℂ)) ^ (m : ℕ)) := by
    have h1 := congrArg Subtype.val hlift
    simpa [DiskAut.evalCircle] using h1
  change (((baseLiftDiff m M (F (Real.fourierChar x)) : Circle) : ℂ)) ^ (m : ℕ) *
      (1 + conj (M.shift : ℂ) * ((F (Real.fourierChar x) : ℂ)) ^ (m : ℕ)) =
    (M.rot : ℂ) * (((F (Real.fourierChar x) : ℂ)) ^ (m : ℕ) + (M.shift : ℂ))
  rw [hliftC]
  unfold DiskAut.evalC
  exact div_mul_cancel₀ _ (hden_ne x)

/-! ### Part 4: Realization of any chain tuple in `UFAlg` by circle lifts -/

/-- Given a `ℂ`-algebra homomorphism `ι : L →ₐ[ℂ] UFAlg` and a chain tuple `(w, v)` in `L`
whose starting entry maps to `circleGerm F0`, there exist level-`m_j` circle lifts
`fs j ∈ liftGroup (w.levels j)` of `w.maps j` realizing every coordinate `ι (v j)`. -/
lemma realize_chainTuple_in_UFAlg {L : Type*} [Field L] [Algebra ℂ L]
    (ι : L →ₐ[ℂ] UFAlg) (w : ChainWord) (v : Fin (w.len + 1) → L)
    (hv : w.IsChainTuple v) (F0 : DiffOmegaPosCircle)
    (h0 : ι (v 0) = ufToAlg (circleGerm F0)) :
    ∃ (fs : ∀ j : Fin w.len, liftGroup (w.levels j)),
      (∀ j : Fin w.len, ∀ u : Circle,
        ((fs j : DiffOmegaPosCircle) u) ^ (w.levels j : ℕ) =
          (w.maps j).evalCircle (u ^ (w.levels j : ℕ))) ∧
      (∀ j : Fin w.len, (fs j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup) ∧
      (∀ (k : ℕ) (hk : k ≤ w.len),
        ι (v ⟨k, by omega⟩) = ufToAlg (circleGerm
          ((List.ofFn (fun j : Fin k =>
            (fs ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : DiffOmegaPosCircle))).reverse.prod * F0))) := by
  -- Build step-by-step lift diffeomorphisms by induction on `k ≤ w.len`
  have hbuild : ∀ (k : ℕ) (hk : k ≤ w.len),
      ∃ (fs : ∀ j : Fin k, liftGroup (w.levels ⟨j.1, lt_of_lt_of_le j.2 hk⟩)),
        (∀ j : Fin k, ∀ u : Circle,
          ((fs j : DiffOmegaPosCircle) u) ^ (w.levels ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℕ) =
            (w.maps ⟨j.1, lt_of_lt_of_le j.2 hk⟩).evalCircle
              (u ^ (w.levels ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℕ))) ∧
        (∀ (t : ℕ) (ht : t ≤ k),
          ι (v ⟨t, by omega⟩) = ufToAlg (circleGerm
            ((List.ofFn (fun j : Fin t =>
              (fs ⟨j.1, lt_of_lt_of_le j.2 ht⟩ : DiffOmegaPosCircle))).reverse.prod * F0))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
      intro t ht
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      simpa using h0
    | succ k ih =>
      intro hk
      have hkle : k ≤ w.len := Nat.le_of_lt hk
      obtain ⟨fs_prev, hlift_prev, hreal_prev⟩ := ih hkle
      let idx : Fin w.len := ⟨k, hk⟩
      let m : ℕ+ := w.levels idx
      let M : DiskAut := w.maps idx
      let Fk : DiffOmegaPosCircle :=
        (List.ofFn (fun j : Fin k => (fs_prev j : DiffOmegaPosCircle))).reverse.prod * F0
      have hvk : ι (v idx.castSucc) = ufToAlg (circleGerm Fk) := by
        simpa [idx, Fk] using hreal_prev k (le_refl k)
      -- Compare `(ι (v idx.succ))^m` with `(circleGerm (baseLiftDiff m M * Fk))^m`
      let b : UFAlg := ufToAlg (circleGerm (baseLiftDiff m M * Fk))
      have hb_ne : b ≠ 0 := by
        intro hb0
        have hg0 : circleGerm (baseLiftDiff m M * Fk) = 0 :=
          ufToAlg.injective (hb0.trans (map_zero ufToAlg).symm)
        have hev : {x : ℝ | ((baseLiftDiff m M * Fk) (Real.fourierChar x) : ℂ) = 0} ∈
            (ufZero : Filter ℝ) := Filter.Germ.coe_eq.mp hg0
        obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hev
        exact Circle.coe_ne_zero _ hx
      have hpow_eq : (ι (v idx.succ)) ^ (m : ℕ) = b ^ (m : ℕ) := by
        have hstep := (hv.2 idx).2
        have hmap := congrArg ι hstep
        rw [map_pow, DiskAut.map_evalField, map_pow, hvk] at hmap
        rw [hmap]
        have hlift_germ := circleGerm_evalField_baseLift m M Fk
        have hlift_alg := congrArg ufToAlg hlift_germ
        rw [map_pow, DiskAut.map_evalField, map_pow] at hlift_alg
        exact hlift_alg.symm
      have hratio_pow : (ι (v idx.succ) / b) ^ (m : ℕ) = 1 := by
        rw [div_pow, hpow_eq, div_self (pow_ne_zero _ hb_ne)]
      obtain ⟨ζ, hζ_pow, hζ_eq⟩ := eq_algebraMap_root_of_unity m.pos hratio_pow
      let f_new_diff : DiffOmegaPosCircle := DiffOmegaPosCircle.rotation ζ * baseLiftDiff m M
      have hf_new_lift : ∀ u : Circle, (f_new_diff u) ^ (m : ℕ) = M.evalCircle (u ^ (m : ℕ)) := by
        intro u
        change (ζ * baseLiftDiff m M u) ^ (m : ℕ) = M.evalCircle (u ^ (m : ℕ))
        rw [mul_pow, hζ_pow, one_mul]
        exact baseLiftDiff_pow m M u
      let f_new : liftGroup m := ⟨f_new_diff, ⟨M, hf_new_lift⟩⟩
      let fs_next : ∀ j : Fin (k + 1), liftGroup (w.levels ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := fun j =>
        if hjk : j.1 < k then
          fs_prev ⟨j.1, hjk⟩
        else
          have hjeq : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin w.len) = idx := by
            have := j.2; exact Fin.ext (by dsimp [idx]; omega)
          hjeq ▸ f_new
      have hfs_next_lt : ∀ (j : Fin k),
          (fs_next ⟨j.1, Nat.lt_succ_of_lt j.2⟩ : DiffOmegaPosCircle) = (fs_prev j : DiffOmegaPosCircle) := by
        intro j
        dsimp [fs_next]
        simp only [j.2, ↓reduceDIte]
      have hfs_next_last :
          (fs_next ⟨k, Nat.lt_succ_self k⟩ : DiffOmegaPosCircle) = f_new_diff := by
        dsimp [fs_next]
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        rfl
      refine ⟨fs_next, ?_, ?_⟩
      · intro j u
        by_cases hjk : j.1 < k
        · have h1 := hlift_prev ⟨j.1, hjk⟩ u
          have h2 : (fs_next j : DiffOmegaPosCircle) = (fs_prev ⟨j.1, hjk⟩ : DiffOmegaPosCircle) := by
            have := hfs_next_lt ⟨j.1, hjk⟩
            simpa using this
          rw [h2]
          exact h1
        · have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := by have := j.2; exact Fin.ext (by dsimp; omega)
          subst hjeq
          rw [hfs_next_last]
          exact hf_new_lift u
      · intro t ht
        by_cases htk : t ≤ k
        · have hprev := hreal_prev t htk
          have hlist_eq :
              List.ofFn (fun j : Fin t =>
                (fs_next ⟨j.1, lt_of_lt_of_le j.2 ht⟩ : DiffOmegaPosCircle)) =
              List.ofFn (fun j : Fin t =>
                (fs_prev ⟨j.1, lt_of_lt_of_le j.2 htk⟩ : DiffOmegaPosCircle)) := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2
              simp only [List.getElem_ofFn]
              have hi : i < k := lt_of_lt_of_le (by simpa using h1) htk
              exact hfs_next_lt ⟨i, hi⟩
          rw [hlist_eq]
          exact hprev
        · have hteq : t = k + 1 := by omega
          subst hteq
          have hv_eq : ι (v idx.succ) = algebraMap ℂ UFAlg (ζ : ℂ) * b :=
            (div_eq_iff hb_ne).mp hζ_eq
          have hprod_eq :
              (List.ofFn (fun j : Fin (k + 1) => (fs_next j : DiffOmegaPosCircle))).reverse.prod * F0 =
                f_new_diff * Fk := by
            rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
              List.singleton_append, List.prod_cons, mul_assoc]
            have hlast_eq : (fs_next (Fin.last k) : DiffOmegaPosCircle) = f_new_diff := hfs_next_last
            rw [hlast_eq]
            congr 1
            dsimp [Fk]
            have hlist_eq :
                List.ofFn (fun j : Fin k => (fs_next j.castSucc : DiffOmegaPosCircle)) =
                List.ofFn (fun j : Fin k => (fs_prev j : DiffOmegaPosCircle)) := by
              apply List.ext_getElem
              · simp
              · intro i h1 h2
                simp only [List.getElem_ofFn]
                have hi : i < k := by simpa using h1
                exact hfs_next_lt ⟨i, hi⟩
            rw [hlist_eq]
          have hcg : circleGerm (f_new_diff * Fk) =
              algebraMap ℂ UF (ζ : ℂ) * circleGerm (baseLiftDiff m M * Fk) := by
            dsimp [f_new_diff]
            rw [mul_assoc, circleGerm_rotation_mul]
          change ι (v idx.succ) = _
          rw [hprod_eq, hcg, map_mul, AlgHom.commutes]
          exact hv_eq
  obtain ⟨fs, hlift, hreal⟩ := hbuild w.len (le_refl w.len)
  refine ⟨fs, hlift, ?_, hreal⟩
  intro j
  rw [prop_lift_mem_rotation_iff_proved (w.levels j) (w.maps j) (fs j : DiffOmegaPosCircle) (hlift j)]
  exact (DiskAut.isConnector_iff_shift_ne_zero (w.maps j)).mp (w.all_connectors j)

/-! ### Part 5: Algebraic embedding of finite extensions of `ℂ(v_0)` into `UFAlg` -/

/-- Any intermediate field `N` over `ℂ` inside `Ω` that is algebraic over `ℂ(v0)` (with
`Transcendental ℂ v0` and `v0 ∈ N`) embeds into `UFAlg` sending `v0 ↦ fourierGerm`. -/
lemma exists_algHom_to_UFAlg {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    {v0 : Ω} (hv0 : Transcendental ℂ v0)
    (N : IntermediateField ℂ Ω) (hv0_mem : v0 ∈ N)
    (halg : ∀ x ∈ N, IsAlgebraic (IntermediateField.adjoin ℂ ({v0} : Set Ω)) x) :
    ∃ ι : N →ₐ[ℂ] UFAlg,
      ι ⟨v0, hv0_mem⟩ = ufToAlg fourierGerm := by
  let F0 : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ ({v0} : Set Ω)
  have hF0_le : F0 ≤ N := IntermediateField.adjoin_le_iff.mpr (by simpa using hv0_mem)
  have hinj_v0 : Function.Injective (Polynomial.aeval v0 : Polynomial ℂ →ₐ[ℂ] Ω) := by
    intro p q hpq
    by_contra hne
    apply hv0
    refine ⟨p - q, sub_ne_zero.mpr hne, ?_⟩
    rw [map_sub, hpq, sub_self]
  have hinj_z0 : Function.Injective
      (Polynomial.aeval (ufToAlg fourierGerm) : Polynomial ℂ →ₐ[ℂ] UFAlg) := by
    intro p q hpq
    by_contra hne
    apply transcendental_fourierGerm_alg
    refine ⟨p - q, sub_ne_zero.mpr hne, ?_⟩
    rw [map_sub, hpq, sub_self]
  have hnz_v0 : (nonZeroDivisors (Polynomial ℂ)) ≤
      Submonoid.comap (Polynomial.aeval v0 : Polynomial ℂ →ₐ[ℂ] Ω) (nonZeroDivisors Ω) := by
    intro p hp
    have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
    change Polynomial.aeval v0 p ∈ nonZeroDivisors Ω
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    exact hp0 (hinj_v0 (h0.trans (map_zero _).symm))
  have hnz_z0 : (nonZeroDivisors (Polynomial ℂ)) ≤
      Submonoid.comap (Polynomial.aeval (ufToAlg fourierGerm) : Polynomial ℂ →ₐ[ℂ] UFAlg)
        (nonZeroDivisors UFAlg) := by
    intro p hp
    have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
    change Polynomial.aeval (ufToAlg fourierGerm) p ∈ nonZeroDivisors UFAlg
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    exact hp0 (hinj_z0 (h0.trans (map_zero _).symm))
  let ψ1 : RatFunc ℂ →ₐ[ℂ] Ω := RatFunc.liftAlgHom (Polynomial.aeval v0) hnz_v0
  let ψ2 : RatFunc ℂ →ₐ[ℂ] UFAlg := RatFunc.liftAlgHom (Polynomial.aeval (ufToAlg fourierGerm)) hnz_z0
  let Xrat : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X
  have hψ1_X : ψ1 Xrat = v0 := by
    have h1 := RatFunc.liftAlgHom_apply_div (Polynomial.aeval v0) hnz_v0 Polynomial.X 1
    simp only [map_one, div_one, Polynomial.aeval_X] at h1
    exact h1
  have hψ2_X : ψ2 Xrat = ufToAlg fourierGerm := by
    have h1 := RatFunc.liftAlgHom_apply_div (Polynomial.aeval (ufToAlg fourierGerm)) hnz_z0
      Polynomial.X 1
    simp only [map_one, div_one, Polynomial.aeval_X] at h1
    exact h1
  have hrange : ψ1.fieldRange = F0 := by
    apply le_antisymm
    · rintro y ⟨r, rfl⟩
      change ψ1 r ∈ F0
      dsimp only [ψ1]
      rw [RatFunc.liftAlgHom_apply]
      have hpoly_mem : ∀ p : Polynomial ℂ, Polynomial.aeval v0 p ∈ F0 := by
        intro p
        induction p using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add]; exact F0.add_mem ha hb
        | monomial n c =>
          rw [Polynomial.aeval_monomial]
          exact F0.mul_mem (F0.algebraMap_mem c)
            (Subalgebra.pow_mem F0.toSubalgebra (IntermediateField.subset_adjoin ℂ _ rfl) n)
      exact F0.div_mem (hpoly_mem r.num) (hpoly_mem r.denom)
    · rw [IntermediateField.adjoin_le_iff]
      rintro y rfl
      exact ⟨Xrat, hψ1_X⟩
  let e1 : RatFunc ℂ ≃ₐ[ℂ] F0 :=
    (AlgEquiv.ofInjectiveField ψ1).trans (IntermediateField.equivOfEq hrange)
  let φ0 : F0 →ₐ[ℂ] UFAlg := ψ2.comp e1.symm.toAlgHom
  have hφ0_v0 : φ0 ⟨v0, IntermediateField.subset_adjoin ℂ _ rfl⟩ =
      ufToAlg fourierGerm := by
    have he1X : e1 Xrat = ⟨v0, IntermediateField.subset_adjoin ℂ _ rfl⟩ :=
      Subtype.ext hψ1_X
    dsimp [φ0]
    rw [← he1X, AlgEquiv.symm_apply_apply]
    exact hψ2_X
  -- Endow `N` and `UFAlg` with `F0`-algebra structures and lift via `IsAlgClosed.lift`
  let _ : Algebra F0 N := (IntermediateField.inclusion hF0_le).toRingHom.toAlgebra
  have _ : IsScalarTower ℂ F0 N := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower F0 N Ω := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra F0 UFAlg := φ0.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ F0 UFAlg := IsScalarTower.of_algebraMap_eq' (by
    ext c; exact (φ0.commutes c).symm)
  have _ : Algebra.IsAlgebraic F0 N := ⟨fun x => by
    have hx := halg x.1 x.2
    rcases hx with ⟨P, hP_ne, hP_eval⟩
    refine ⟨P, hP_ne, ?_⟩
    apply Subtype.ext
    have hcomm : ((Polynomial.aeval x P : N) : Ω) = Polynomial.aeval (x : Ω) P := by
      have := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F0 N Ω) x P
      exact this.symm
    rw [hcomm]
    exact hP_eval⟩
  have := isTorsionFree_of_field F0 N
  have := isTorsionFree_of_field F0 UFAlg
  let ιF0 : N →ₐ[F0] UFAlg := IsAlgClosed.lift
  let ι : N →ₐ[ℂ] UFAlg := ιF0.restrictScalars ℂ
  refine ⟨ι, ?_⟩
  have hmem0 : (⟨v0, hv0_mem⟩ : N) = algebraMap F0 N ⟨v0, IntermediateField.subset_adjoin ℂ _ rfl⟩ := rfl
  rw [hmem0]
  change ιF0 (algebraMap F0 N ⟨v0, IntermediateField.subset_adjoin ℂ _ rfl⟩) = _
  rw [AlgHom.commutes]
  exact hφ0_v0

/-- Every entry `v j` of a chain tuple `(w, v)` is algebraic over `ℂ(v 0)`. -/
lemma chainTuple_isAlgebraic_over_v0 {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (w : ChainWord) (v : Fin (w.len + 1) → Ω) (hv : w.IsChainTuple v) :
    ∀ j : Fin (w.len + 1), IsAlgebraic (IntermediateField.adjoin ℂ ({v 0} : Set Ω)) (v j) := by
  let F0 : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ ({v 0} : Set Ω)
  have hstep : ∀ (k : ℕ) (hk : k ≤ w.len), IsAlgebraic F0 (v ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      change IsAlgebraic F0 (v 0)
      exact isAlgebraic_algebraMap (⟨v 0, IntermediateField.subset_adjoin ℂ _ rfl⟩ : F0)
    | succ k ih =>
      intro hk
      have hprev : IsAlgebraic F0 (v ⟨k, by omega⟩) := ih (Nat.le_of_lt hk)
      let idx : Fin w.len := ⟨k, hk⟩
      have heq : (v idx.succ) ^ (w.levels idx : ℕ) =
          (w.maps idx).evalField ((v idx.castSucc) ^ (w.levels idx : ℕ)) := (hv.2 idx).2
      have hpow_alg : IsAlgebraic F0 ((v idx.castSucc) ^ (w.levels idx : ℕ)) := hprev.pow _
      have heval_alg : IsAlgebraic F0 ((w.maps idx).evalField ((v idx.castSucc) ^ (w.levels idx : ℕ))) := by
        unfold DiskAut.evalField
        have halgC : ∀ c : ℂ, IsAlgebraic F0 (algebraMap ℂ Ω c) := fun c =>
          isAlgebraic_algebraMap (⟨algebraMap ℂ Ω c, F0.algebraMap_mem c⟩ : F0)
        exact isAlgebraic_div_field
          ((halgC _).mul (hpow_alg.add (halgC _)))
          ((isAlgebraic_one).add ((halgC _).mul hpow_alg))
      rw [← heq] at heval_alg
      exact IsAlgebraic.of_pow (w.levels idx).pos heval_alg
  intro j
  exact hstep j.1 (Nat.lt_succ_iff.mp j.2)

/-! ### Part 6: Shared comparison theorem for two chain tuples with matched powered endpoints -/

/-- Core comparison theorem: under the level-induction hypothesis `hIH` on `S \ {a}`, if
`(w₁, v₁)` and `(w₂, v₂)` are two chain tuples in `Ω` with levels in `S \ {a}` and
`(v₁ 0)^a = (v₂ 0)^a` and `(v₁ r₁)^a = (v₂ r₂)^a`, then there exist `hr : w₂.len = w₁.len`
and rotations `ρ : Fin (w₁.len + 1) → Circle` with `ρ 0 ^ a = 1`, `ρ (Fin.last _) ^ a = 1`,
such that `w₂.levels = w₁.levels`, each `w₂.maps j` is rotation-conjugate to `w₁.maps j` by
`ρ j.succ ^ m_j` and `ρ j.castSucc ^ m_j`, and `v₂ j = ρ j * v₁ j`! -/
theorem compare_two_chainTuples
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (w₁ w₂ : ChainWord)
    (hw₁S : w₁.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (hw₂S : w₂.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (v₁ : Fin (w₁.len + 1) → Ω) (v₂ : Fin (w₂.len + 1) → Ω)
    (hv₁ : w₁.IsChainTuple v₁) (hv₂ : w₂.IsChainTuple v₂)
    (h0_eq : (v₂ 0) ^ (a : ℕ) = (v₁ 0) ^ (a : ℕ))
    (hr_eq : (v₂ (Fin.last w₂.len)) ^ (a : ℕ) = (v₁ (Fin.last w₁.len)) ^ (a : ℕ)) :
    ∃ (hr : w₂.len = w₁.len),
      (∀ j : Fin w₁.len, w₂.levels (j.cast hr.symm) = w₁.levels j) ∧
      ∃ ρ : Fin (w₁.len + 1) → Circle,
        (ρ 0) ^ (a : ℕ) = 1 ∧
        (ρ (Fin.last w₁.len)) ^ (a : ℕ) = 1 ∧
        (∀ j : Fin (w₁.len + 1),
          v₂ ⟨j.1, by omega⟩ = algebraMap ℂ Ω (ρ j : ℂ) * v₁ j) ∧
        (∀ j : Fin w₁.len,
          w₂.maps (j.cast hr.symm) * DiskAut.ofCircle ((ρ j.castSucc) ^ (w₁.levels j : ℕ)) =
            DiskAut.ofCircle ((ρ j.succ) ^ (w₁.levels j : ℕ)) * w₁.maps j) := by
  let F0 : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ ({v₁ 0} : Set Ω)
  have hv1_alg : ∀ j : Fin (w₁.len + 1), IsAlgebraic F0 (v₁ j) :=
    chainTuple_isAlgebraic_over_v0 w₁ v₁ hv₁
  have hv20_alg : IsAlgebraic F0 (v₂ 0) := by
    have hpow : IsAlgebraic F0 ((v₂ 0) ^ (a : ℕ)) := by
      rw [h0_eq]
      exact (hv1_alg 0).pow (a : ℕ)
    exact IsAlgebraic.of_pow a.pos hpow
  have hv2_alg : ∀ j : Fin (w₂.len + 1), IsAlgebraic F0 (v₂ j) := by
    have hstep : ∀ (k : ℕ) (hk : k ≤ w₂.len), IsAlgebraic F0 (v₂ ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; exact hv20_alg
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_lt hk)
        let idx : Fin w₂.len := ⟨k, hk⟩
        have heq := (hv₂.2 idx).2
        have hpow_alg : IsAlgebraic F0 ((v₂ idx.castSucc) ^ (w₂.levels idx : ℕ)) := hprev.pow _
        have heval_alg : IsAlgebraic F0 ((w₂.maps idx).evalField ((v₂ idx.castSucc) ^ (w₂.levels idx : ℕ))) := by
          unfold DiskAut.evalField
          have halgC : ∀ c : ℂ, IsAlgebraic F0 (algebraMap ℂ Ω c) := fun c =>
            isAlgebraic_algebraMap (⟨algebraMap ℂ Ω c, F0.algebraMap_mem c⟩ : F0)
          exact isAlgebraic_div_field
            ((halgC _).mul (hpow_alg.add (halgC _)))
            ((isAlgebraic_one).add ((halgC _).mul hpow_alg))
        rw [← heq] at heval_alg
        exact IsAlgebraic.of_pow (w₂.levels idx).pos heval_alg
    intro j
    exact hstep j.1 (Nat.lt_succ_iff.mp j.2)
  -- Build the common algebraic intermediate field `N = ℂ(range v₁ ∪ range v₂)`
  let N : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ (Set.range v₁ ∪ Set.range v₂)
  have hv1_mem : ∀ j, v₁ j ∈ N := fun j =>
    IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨j, rfl⟩)
  have hv2_mem : ∀ j, v₂ j ∈ N := fun j =>
    IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨j, rfl⟩)
  have hN_alg : ∀ x ∈ N, IsAlgebraic F0 x := by
    let A : IntermediateField ℂ Ω := (algIntermediateField F0 Ω).restrictScalars ℂ
    have hle : N ≤ A := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact hv1_alg j
      · exact hv2_alg j
    intro x hx
    exact hle hx
  obtain ⟨ι, hι0⟩ := exists_algHom_to_UFAlg hv₁.1 N (hv1_mem 0) hN_alg
  -- Restrict `v₁, v₂` to `N`
  let v1N : Fin (w₁.len + 1) → N := fun j => ⟨v₁ j, hv1_mem j⟩
  let v2N : Fin (w₂.len + 1) → N := fun j => ⟨v₂ j, hv2_mem j⟩
  have hv1N : w₁.IsChainTuple v1N := by
    refine ⟨?_, fun j => ?_⟩
    · intro ⟨P, hP_ne, hP_eval⟩
      apply hv₁.1
      refine ⟨P, hP_ne, ?_⟩
      have hcomm : ((Polynomial.aeval (v1N 0) P : N) : Ω) = Polynomial.aeval (v₁ 0) P :=
        (Polynomial.aeval_algHom_apply N.val (v1N 0) P).symm
      rw [← hcomm, hP_eval]; rfl
    · refine ⟨?_, ?_⟩
      · intro h0
        apply (hv₁.2 j).1
        have h1 := congrArg (fun x : N => (x : Ω)) h0
        simpa [v1N] using h1
      · apply Subtype.ext
        have hmap := DiskAut.map_evalField N.val (w₁.maps j) ((v1N j.castSucc) ^ (w₁.levels j : ℕ))
        change (v₁ j.succ) ^ (w₁.levels j : ℕ) = (N.val ((w₁.maps j).evalField _))
        rw [hmap]
        exact (hv₁.2 j).2
  have hv2N : w₂.IsChainTuple v2N := by
    refine ⟨?_, fun j => ?_⟩
    · intro ⟨P, hP_ne, hP_eval⟩
      apply hv₂.1
      refine ⟨P, hP_ne, ?_⟩
      have hcomm : ((Polynomial.aeval (v2N 0) P : N) : Ω) = Polynomial.aeval (v₂ 0) P :=
        (Polynomial.aeval_algHom_apply N.val (v2N 0) P).symm
      rw [← hcomm, hP_eval]; rfl
    · refine ⟨?_, ?_⟩
      · intro h0
        apply (hv₂.2 j).1
        have h1 := congrArg (fun x : N => (x : Ω)) h0
        simpa [v2N] using h1
      · apply Subtype.ext
        have hmap := DiskAut.map_evalField N.val (w₂.maps j) ((v2N j.castSucc) ^ (w₂.levels j : ℕ))
        change (v₂ j.succ) ^ (w₂.levels j : ℕ) = (N.val ((w₂.maps j).evalField _))
        rw [hmap]
        exact (hv₂.2 j).2
  -- Match `v₂ 0` and `v₁ 0` by an `a`-th root of unity `ρ₀`
  have hv10_ne : v₁ 0 ≠ 0 := fun h0 => hv₁.1 (by rw [h0]; exact isAlgebraic_zero)
  have hrat0 : (v₂ 0 / v₁ 0) ^ (a : ℕ) = 1 := by
    rw [div_pow, h0_eq, div_self (pow_ne_zero _ hv10_ne)]
  obtain ⟨ρ₀, hρ0_pow, hρ0_eq⟩ := eq_algebraMap_root_of_unity a.pos hrat0
  have hv20_eq : v₂ 0 = algebraMap ℂ Ω (ρ₀ : ℂ) * v₁ 0 := (div_eq_iff hv10_ne).mp hρ0_eq
  have hι1_0 : ι (v1N 0) = ufToAlg (circleGerm 1) := by
    simpa [v1N, circleGerm, fourierGerm] using hι0
  have hι2_0 : ι (v2N 0) = ufToAlg (circleGerm (DiffOmegaPosCircle.rotation ρ₀)) := by
    have hv2N0 : v2N 0 = algebraMap ℂ N (ρ₀ : ℂ) * v1N 0 := Subtype.ext hv20_eq
    rw [hv2N0, map_mul, AlgHom.commutes, hι1_0]
    have hcg : circleGerm (DiffOmegaPosCircle.rotation ρ₀) =
        algebraMap ℂ UF (ρ₀ : ℂ) * circleGerm 1 := by
      simpa using circleGerm_rotation_mul ρ₀ 1
    rw [hcg, map_mul, AlgHom.commutes]
  -- Realize both chain tuples in `UFAlg`
  obtain ⟨fs₁, hlift₁, hnotrot₁, hreal₁⟩ :=
    realize_chainTuple_in_UFAlg ι w₁ v1N hv1N 1 hι1_0
  obtain ⟨fs₂, hlift₂, hnotrot₂, hreal₂⟩ :=
    realize_chainTuple_in_UFAlg ι w₂ v2N hv2N (DiffOmegaPosCircle.rotation ρ₀) hι2_0
  -- Match the right endpoints by an `a`-th root of unity `ρr`
  have hv1r_ne : v₁ (Fin.last w₁.len) ≠ 0 :=
    fun h0 => hv₁.transcendental_all (Fin.last w₁.len) (by rw [h0]; exact isAlgebraic_zero)
  have hratr : (v₂ (Fin.last w₂.len) / v₁ (Fin.last w₁.len)) ^ (a : ℕ) = 1 := by
    rw [div_pow, hr_eq, div_self (pow_ne_zero _ hv1r_ne)]
  obtain ⟨ρr, hρr_pow, hρr_eq⟩ := eq_algebraMap_root_of_unity a.pos hratr
  have hv2r_eq : v₂ (Fin.last w₂.len) = algebraMap ℂ Ω (ρr : ℂ) * v₁ (Fin.last w₁.len) :=
    (div_eq_iff hv1r_ne).mp hρr_eq
  have hι_last :
      circleGerm ((List.ofFn (fun j : Fin w₂.len => (fs₂ j : DiffOmegaPosCircle))).reverse.prod *
          DiffOmegaPosCircle.rotation ρ₀) =
        circleGerm (DiffOmegaPosCircle.rotation ρr *
          (List.ofFn (fun j : Fin w₁.len => (fs₁ j : DiffOmegaPosCircle))).reverse.prod) := by
    apply ufToAlg.injective
    change ufToAlg _ = ufToAlg _
    have h1 := hreal₁ w₁.len (le_refl w₁.len)
    have h2 := hreal₂ w₂.len (le_refl w₂.len)
    have h1' : ι (v1N (Fin.last w₁.len)) = ufToAlg
        (circleGerm ((List.ofFn (fun j : Fin w₁.len => (fs₁ j : DiffOmegaPosCircle))).reverse.prod)) := by
      simpa only [Fin.last, mul_one] using h1
    have h2' : ι (v2N (Fin.last w₂.len)) = ufToAlg
        (circleGerm ((List.ofFn (fun j : Fin w₂.len => (fs₂ j : DiffOmegaPosCircle))).reverse.prod *
          DiffOmegaPosCircle.rotation ρ₀)) := by
      simpa only [Fin.last] using h2
    have hv2Nr : v2N (Fin.last w₂.len) = algebraMap ℂ N (ρr : ℂ) * v1N (Fin.last w₁.len) :=
      Subtype.ext hv2r_eq
    rw [← h2', hv2Nr, map_mul, AlgHom.commutes, h1', circleGerm_rotation_mul, map_mul, AlgHom.commutes]
  -- Identity principle in `DiffOmegaPosCircle`
  have hdiff_eq :
      (List.ofFn (fun j : Fin w₂.len => (fs₂ j : DiffOmegaPosCircle))).reverse.prod *
        DiffOmegaPosCircle.rotation ρ₀ =
      DiffOmegaPosCircle.rotation ρr *
        (List.ofFn (fun j : Fin w₁.len => (fs₁ j : DiffOmegaPosCircle))).reverse.prod :=
    eq_of_circleGerm_eq hι_last
  -- Apply `AmalgamCore.unique_reduced_word_of_sub_injective`!
  obtain ⟨hr, hms_eq, ρ, hρ_start, hρ_end, hρ_step⟩ :=
    unique_reduced_word_of_sub_injective hIH w₁.len w₂.len w₁.levels w₂.levels
      hw₁S hw₂S w₁.distinct_adj w₂.distinct_adj fs₁ fs₂ hnotrot₁ hnotrot₂ ρ₀ ρr hdiff_eq
  refine ⟨hr, hms_eq, ρ, hρ_start ▸ hρ0_pow, hρ_end ▸ hρr_pow, ?_, ?_⟩
  · -- Show `v₂ j = ρ j * v₁ j` by telescoping `F₂_k * rot ρ₀ = rot (ρ k) * F₁_k`
    have htele : ∀ (k : ℕ) (hk : k ≤ w₁.len),
        (List.ofFn (fun j : Fin k => (fs₂ ⟨j.1, by omega⟩ : DiffOmegaPosCircle))).reverse.prod *
          DiffOmegaPosCircle.rotation ρ₀ =
        DiffOmegaPosCircle.rotation (ρ ⟨k, by omega⟩) *
          (List.ofFn (fun j : Fin k => (fs₁ ⟨j.1, by omega⟩ : DiffOmegaPosCircle))).reverse.prod := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [hρ_start]
      | succ k ih =>
        intro hk
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.prod_cons, mul_assoc]
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.prod_cons]
        have ih' := ih (Nat.le_of_lt hk)
        simp only [Fin.val_castSucc, Fin.val_last] at *
        rw [ih']
        have hfs2_eq : (fs₂ ⟨k, by omega⟩ : DiffOmegaPosCircle) *
            DiffOmegaPosCircle.rotation (ρ ⟨k, by omega⟩) =
            DiffOmegaPosCircle.rotation (ρ ⟨k + 1, by omega⟩) *
            (fs₁ ⟨k, hk⟩ : DiffOmegaPosCircle) := hρ_step ⟨k, hk⟩
        set P1 : DiffOmegaPosCircle :=
          (List.ofFn (fun j : Fin k => (fs₁ ⟨j.1, by omega⟩ : DiffOmegaPosCircle))).reverse.prod
        calc (fs₂ ⟨k, by omega⟩ : DiffOmegaPosCircle) *
              (DiffOmegaPosCircle.rotation (ρ ⟨k, by omega⟩) * P1)
            = ((fs₂ ⟨k, by omega⟩ : DiffOmegaPosCircle) *
                DiffOmegaPosCircle.rotation (ρ ⟨k, by omega⟩)) * P1 := by group
          _ = (DiffOmegaPosCircle.rotation (ρ ⟨k + 1, by omega⟩) *
                (fs₁ ⟨k, hk⟩ : DiffOmegaPosCircle)) * P1 := by rw [hfs2_eq]
          _ = DiffOmegaPosCircle.rotation (ρ ⟨k + 1, by omega⟩) *
                ((fs₁ ⟨k, hk⟩ : DiffOmegaPosCircle) * P1) := by group
    intro j
    have hN_eq : v2N ⟨j.1, by omega⟩ = algebraMap ℂ N (ρ j : ℂ) * v1N j := by
      apply ι.injective
      change ι (v2N ⟨j.1, by omega⟩) = ι (algebraMap ℂ N (ρ j : ℂ) * v1N j)
      rw [map_mul, AlgHom.commutes]
      have h1 := hreal₁ j.1 (Nat.lt_succ_iff.mp j.2)
      have h2 := hreal₂ j.1 (by omega : j.1 ≤ w₂.len)
      have h1' : ι (v1N j) = ufToAlg
          (circleGerm ((List.ofFn (fun k : Fin j.1 =>
            (fs₁ ⟨k.1, by omega⟩ : DiffOmegaPosCircle))).reverse.prod)) := by
        simpa only [mul_one] using h1
      have h2' : ι (v2N ⟨j.1, by omega⟩) = ufToAlg
          (circleGerm ((List.ofFn (fun k : Fin j.1 =>
            (fs₂ ⟨k.1, by omega⟩ : DiffOmegaPosCircle))).reverse.prod *
            DiffOmegaPosCircle.rotation ρ₀)) := h2
      rw [h1', h2', htele j.1 (Nat.lt_succ_iff.mp j.2), circleGerm_rotation_mul, map_mul,
        AlgHom.commutes]
    exact congrArg (fun x : N => (x : Ω)) hN_eq
  · -- Show `w₂.maps j * R(ρ_{j-1}^{m_j}) = R(ρ_j^{m_j}) * w₁.maps j` via `DiskAut.eq_of_evalCircle_eq`
    intro j
    apply DiskAut.eq_of_evalCircle_eq
    intro u
    -- Write `u = v^{m_j}` for some `v : Circle`
    obtain ⟨t, rfl⟩ := DiffOmegaPosCircle.exists_fourierChar_eq u
    let v : Circle := Real.fourierChar (t / (w₁.levels j : ℝ))
    have hv_pow : v ^ (w₁.levels j : ℕ) = Real.fourierChar t := by
      dsimp [v]
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      have hm_ne : ((w₁.levels j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (w₁.levels j).pos.ne'
      simp only [nsmul_eq_mul]
      field_simp [hm_ne]
    have hstep := hρ_step j
    have hv_apply := congrFun (congrArg (fun g : DiffOmegaPosCircle => (g : Circle → Circle)) hstep) v
    simp only [DiffOmegaPosCircle.coe_mul, DiffOmegaPosCircle.rotation_apply] at hv_apply
    have hpow_apply := congrArg (fun c : Circle => c ^ (w₁.levels j : ℕ)) hv_apply
    have hm_eq : w₂.levels (j.cast hr.symm) = w₁.levels j := hms_eq j
    have hL : ((fs₂ (j.cast hr.symm) : DiffOmegaPosCircle) (ρ j.castSucc * v)) ^ (w₁.levels j : ℕ) =
        (w₂.maps (j.cast hr.symm) * DiskAut.ofCircle ((ρ j.castSucc) ^ (w₁.levels j : ℕ))).evalCircle
          (Real.fourierChar t) := by
      rw [← hm_eq, hlift₂ (j.cast hr.symm) (ρ j.castSucc * v), hm_eq, mul_pow, hv_pow]
      apply Circle.coe_injective
      change (w₂.maps (j.cast hr.symm)).evalC (((ρ j.castSucc) ^ (w₁.levels j : ℕ) : Circle) *
          (Real.fourierChar t : ℂ)) =
        ((w₂.maps (j.cast hr.symm)).mul (DiskAut.ofCircle ((ρ j.castSucc) ^ (w₁.levels j : ℕ)))).evalC
          (Real.fourierChar t : ℂ)
      rw [DiskAut.mul_evalC _ _ (le_of_eq (Real.fourierChar t).norm_coe)]
      simp [DiskAut.ofCircle, DiskAut.evalC]
    have hR : (ρ j.succ * (fs₁ j : DiffOmegaPosCircle) v) ^ (w₁.levels j : ℕ) =
        (DiskAut.ofCircle ((ρ j.succ) ^ (w₁.levels j : ℕ)) * w₁.maps j).evalCircle
          (Real.fourierChar t) := by
      rw [mul_pow, hlift₁ j v, hv_pow]
      apply Circle.coe_injective
      change (((ρ j.succ) ^ (w₁.levels j : ℕ) : Circle) : ℂ) *
          (w₁.maps j).evalC (Real.fourierChar t : ℂ) =
        ((DiskAut.ofCircle ((ρ j.succ) ^ (w₁.levels j : ℕ))).mul (w₁.maps j)).evalC
          (Real.fourierChar t : ℂ)
      rw [DiskAut.mul_evalC _ _ (le_of_eq (Real.fourierChar t).norm_coe)]
      simp [DiskAut.ofCircle, DiskAut.evalC]
    rw [← hL, ← hR]
    exact hpow_apply

/-! ### Part 7: Lemma 3.2 and §5.5 Displacement-List Uniqueness -/

/-- Helper: if `ρ^m = 1` and `ρ^n = 1` in `Circle`, then `ρ^(Nat.gcd m n) = 1`. -/
private lemma circle_pow_gcd_eq_one {ρ : Circle} {m n : ℕ}
    (hm : ρ ^ m = 1) (hn : ρ ^ n = 1) : ρ ^ (Nat.gcd m n) = 1 := by
  have hdvd : orderOf ρ ∣ Nat.gcd m n :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  exact orderOf_dvd_iff_pow_eq_one.mp hdvd

/-- Lemma 3.2, intermediate powers. -/
theorem lemma_3_2_intermediate_powers_proved
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (w : ChainWord) (hwS : w.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+)) (_hwa : w.Above a)
    (v : Fin (w.len + 1) → Ω) (hv : w.IsChainTuple v) :
    let K : IntermediateField ℂ Ω :=
      IntermediateField.adjoin ℂ ({(v 0) ^ (a : ℕ), (v (Fin.last w.len)) ^ (a : ℕ)} : Set Ω)
    (∀ j : Fin (w.len + 1), (v j) ^ (w.junctionGcd a j) ∈ K) ∧
    (∀ j : Fin w.len,
      ((v j.succ) ^ (w.junctionGcd a j.succ)) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ) =
        (w.maps j).evalField
          (((v j.castSucc) ^ (w.junctionGcd a j.castSucc)) ^
            ((w.levels j : ℕ) / w.junctionGcd a j.castSucc))) := by
  classical
  intro K
  refine ⟨?_, ?_⟩
  · -- Part 1: `(v j) ^ (w.junctionGcd a j) ∈ K` via finite Galois theory on a splitting field `N / K`
    have hv0_int : IsIntegral K (v 0) := by
      refine ⟨Polynomial.X ^ (a : ℕ) - Polynomial.C
          (⟨(v 0) ^ (a : ℕ), IntermediateField.subset_adjoin ℂ _ (Or.inl rfl)⟩ : K), ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C _ a.pos.ne'
      · simp
    have hv_int : ∀ j : Fin (w.len + 1), IsIntegral K (v j) := by
      have hstep : ∀ (k : ℕ) (hk : k ≤ w.len), IsIntegral K (v ⟨k, by omega⟩) := by
        intro k
        induction k with
        | zero => intro _; exact hv0_int
        | succ k ih =>
          intro hk
          have hprev_alg : IsAlgebraic K (v ⟨k, by omega⟩) :=
            (ih (Nat.le_of_lt hk)).isAlgebraic
          let idx : Fin w.len := ⟨k, hk⟩
          have heq := (hv.2 idx).2
          have hpow_alg : IsAlgebraic K ((v idx.castSucc) ^ (w.levels idx : ℕ)) := hprev_alg.pow _
          have heval_alg : IsAlgebraic K ((w.maps idx).evalField ((v idx.castSucc) ^ (w.levels idx : ℕ))) := by
            unfold DiskAut.evalField
            have halgC : ∀ c : ℂ, IsAlgebraic K (algebraMap ℂ Ω c) := fun c =>
              isAlgebraic_algebraMap (⟨algebraMap ℂ Ω c, K.algebraMap_mem c⟩ : K)
            exact isAlgebraic_div_field
              ((halgC _).mul (hpow_alg.add (halgC _)))
              ((isAlgebraic_one).add ((halgC _).mul hpow_alg))
          rw [← heq] at heval_alg
          exact (IsAlgebraic.of_pow (w.levels idx).pos heval_alg).isIntegral
      intro j
      exact hstep j.1 (Nat.lt_succ_iff.mp j.2)
    -- Build the finite Galois splitting field `N / K` of `P = ∏ j, minpoly K (v j)` inside `Ω`
    let P : Polynomial K := ∏ j : Fin (w.len + 1), minpoly K (v j)
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => minpoly.ne_zero (hv_int j))
    let N : IntermediateField K Ω :=
      IntermediateField.adjoin K ((P.map (algebraMap K Ω)).roots.toFinset : Set Ω)
    have hv_mem_N : ∀ j : Fin (w.len + 1), v j ∈ N := by
      intro j
      apply IntermediateField.subset_adjoin K
      simp only [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_ne_zero hP_ne), Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (minpoly.aeval K (v j))
    have := isTorsionFree_of_field K N
    have hP_splits_N : (P.map (algebraMap K N)).Splits := by
      have hΩ_splits : (P.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
      rw [Polynomial.splits_iff_card_roots] at hΩ_splits ⊢
      have hcard_eq : (P.map (algebraMap K N)).roots.card = (P.map (algebraMap K Ω)).roots.card := by
        have hmap : P.map (algebraMap K Ω) = (P.map (algebraMap K N)).map N.val.toRingHom := by
          rw [Polynomial.map_map]; rfl
        have hsub : ∀ r ∈ (P.map (algebraMap K Ω)).roots, r ∈ N := fun r hr =>
          IntermediateField.subset_adjoin K _ (by simp [hr])
        have hroots_eq : (P.map (algebraMap K Ω)).roots =
            (P.map (algebraMap K N)).roots.map N.val := by
          apply Multiset.ext.mpr
          intro x
          by_cases hx : x ∈ N
          · let xN : N := ⟨x, hx⟩
            have hcnt_map : Multiset.count x ((P.map (algebraMap K N)).roots.map N.val) =
                Multiset.count xN (P.map (algebraMap K N)).roots :=
              Multiset.count_map_eq_count' N.val _ N.val.injective xN
            rw [hcnt_map, Polynomial.count_roots, Polynomial.count_roots, hmap]
            change Polynomial.rootMultiplicity (N.val.toRingHom xN) _ = _
            exact (Polynomial.eq_rootMultiplicity_map N.val.injective xN).symm
          · have h1 : Multiset.count x (P.map (algebraMap K Ω)).roots = 0 :=
              Multiset.count_eq_zero.mpr (fun hmem => hx (hsub x hmem))
            have h2 : Multiset.count x ((P.map (algebraMap K N)).roots.map N.val) = 0 :=
              Multiset.count_eq_zero.mpr (by
                rintro hmem
                rcases Multiset.mem_map.mp hmem with ⟨y, _, rfl⟩
                exact hx y.2)
            rw [h1, h2]
        rw [hroots_eq, Multiset.card_map]
      rw [hcard_eq, hΩ_splits, Polynomial.natDegree_map, Polynomial.natDegree_map]
    have hadjoin_top : Algebra.adjoin K (P.rootSet N) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hrootSet : P.rootSet N =
          { y : N | (y : Ω) ∈ (P.map (algebraMap K Ω)).roots.toFinset } := by
        ext y
        simp only [Polynomial.mem_rootSet_of_ne hP_ne, Set.mem_ofPred_eq,
          Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hP_ne),
          Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
        have heval : ((Polynomial.aeval y P : N) : Ω) = Polynomial.aeval (y : Ω) P :=
          (Polynomial.aeval_algHom_apply N.val y P).symm
        constructor
        · intro hy; rw [← heval, hy]; rfl
        · intro hy; exact Subtype.ext (heval.trans hy)
      have hInt_root : ∀ y ∈ P.rootSet N, IsIntegral K y := by
        intro y hy
        have h0 : Polynomial.aeval y P = 0 := (Polynomial.mem_rootSet_of_ne hP_ne).mp hy
        exact isAlgebraic_iff_isIntegral.mp ⟨P, hP_ne, h0⟩
      have hAdjoin_inv : ∀ y ∈ Algebra.adjoin K (P.rootSet N), y⁻¹ ∈ Algebra.adjoin K (P.rootSet N) :=
        fun _ => (Algebra.IsIntegral.adjoin hInt_root).inv_mem
      have hx_mem : x ∈ IntermediateField.adjoin K (P.rootSet N) := by
        let M : IntermediateField K Ω :=
          (IntermediateField.adjoin K (P.rootSet N)).map N.val
        have hN_le_M : N ≤ M := by
          rw [IntermediateField.adjoin_le_iff]
          intro r hr
          have hrN : r ∈ N := IntermediateField.subset_adjoin K _ hr
          refine ⟨⟨r, hrN⟩, IntermediateField.subset_adjoin K _ ?_, rfl⟩
          rw [hrootSet]
          exact hr
        obtain ⟨y, hy, hyx⟩ := hN_le_M x.2
        have : y = x := Subtype.ext hyx
        rwa [← this]
      have heq_sub : (IntermediateField.adjoin K (P.rootSet N)).toSubalgebra =
          Algebra.adjoin K (P.rootSet N) :=
        IntermediateField.adjoin_eq_algebra_adjoin K (P.rootSet N) hAdjoin_inv
      rw [← heq_sub]
      exact hx_mem
    have hSF : Polynomial.IsSplittingField K N P := ⟨hP_splits_N, hadjoin_top⟩
    have hFD : FiniteDimensional K N := Polynomial.IsSplittingField.finiteDimensional N P
    have hNormal : Normal K N := Normal.of_isSplittingField P
    have hCharZeroK : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    have hGal : IsGalois K N := IsGalois.mk
    -- Now prove each `(v j) ^ (w.junctionGcd a j)` is fixed by every `σ : N ≃ₐ[K] N`
    intro j
    let uN : N := ⟨(v j) ^ (w.junctionGcd a j), pow_mem (hv_mem_N j) (w.junctionGcd a j)⟩
    have hfixed : ∀ σ : N ≃ₐ[K] N, σ uN = uN := by
      intro σ
      let v' : Fin (w.len + 1) → Ω := fun k => (σ ⟨v k, hv_mem_N k⟩ : Ω)
      have hv'_chain : w.IsChainTuple v' := by
        let σC : N →ₐ[ℂ] Ω := (N.val.restrictScalars ℂ).comp (σ.toAlgHom.restrictScalars ℂ)
        refine ⟨?_, fun k => ?_⟩
        · intro ⟨Q, hQ_ne, hQ_eval⟩
          apply hv.1
          refine ⟨Q, hQ_ne, ?_⟩
          have h1 : σC (Polynomial.aeval (⟨v 0, hv_mem_N 0⟩ : N) Q) = 0 := by
            rw [← Polynomial.aeval_algHom_apply]
            exact hQ_eval
          have h2 : Polynomial.aeval (⟨v 0, hv_mem_N 0⟩ : N) Q = 0 :=
            σC.injective (h1.trans (map_zero σC).symm)
          have h3 := congrArg (N.val.restrictScalars ℂ) h2
          rw [map_zero, ← Polynomial.aeval_algHom_apply] at h3
          exact h3
        · refine ⟨?_, ?_⟩
          · intro h0
            apply (hv.2 k).1
            have h1 : σC (1 + algebraMap ℂ N (conj ((w.maps k).shift : ℂ)) *
                (⟨v k.castSucc, hv_mem_N k.castSucc⟩ : N) ^ (w.levels k : ℕ)) = 0 := by
              rw [map_add, map_one, map_mul, map_pow, AlgHom.commutes]
              exact h0
            have h2 := σC.injective (h1.trans (map_zero σC).symm)
            have h3 := congrArg (N.val.restrictScalars ℂ) h2
            rw [map_zero, map_add, map_one, map_mul, map_pow, AlgHom.commutes] at h3
            exact h3
          · have hstep_N : (⟨v k.succ, hv_mem_N k.succ⟩ : N) ^ (w.levels k : ℕ) =
                (w.maps k).evalField ((⟨v k.castSucc, hv_mem_N k.castSucc⟩ : N) ^ (w.levels k : ℕ)) := by
              apply Subtype.ext
              have hmap := DiskAut.map_evalField (N.val.restrictScalars ℂ) (w.maps k)
                ((⟨v k.castSucc, hv_mem_N k.castSucc⟩ : N) ^ (w.levels k : ℕ))
              change (v k.succ) ^ (w.levels k : ℕ) = (N.val.restrictScalars ℂ) ((w.maps k).evalField _)
              rw [hmap, map_pow]
              exact (hv.2 k).2
            have hmap := congrArg σC hstep_N
            rw [map_pow, DiskAut.map_evalField, map_pow] at hmap
            exact hmap
      have h0_eq : (v' 0) ^ (a : ℕ) = (v 0) ^ (a : ℕ) := by
        let yK : K := ⟨(v 0) ^ (a : ℕ), IntermediateField.subset_adjoin ℂ _ (Or.inl rfl)⟩
        have hpow_N : (⟨v 0, hv_mem_N 0⟩ : N) ^ (a : ℕ) = algebraMap K N yK := Subtype.ext rfl
        have hfix := congrArg (fun x : N => (x : Ω)) (by
          rw [← map_pow, hpow_N, AlgEquiv.commutes] :
            (σ ⟨v 0, hv_mem_N 0⟩) ^ (a : ℕ) = algebraMap K N yK)
        simpa [v', yK] using hfix
      have hr_eq : (v' (Fin.last w.len)) ^ (a : ℕ) = (v (Fin.last w.len)) ^ (a : ℕ) := by
        let zK : K := ⟨(v (Fin.last w.len)) ^ (a : ℕ), IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)⟩
        have hpow_N : (⟨v (Fin.last w.len), hv_mem_N (Fin.last w.len)⟩ : N) ^ (a : ℕ) =
            algebraMap K N zK := Subtype.ext rfl
        have hfix := congrArg (fun x : N => (x : Ω)) (by
          rw [← map_pow, hpow_N, AlgEquiv.commutes] :
            (σ ⟨v (Fin.last w.len), hv_mem_N (Fin.last w.len)⟩) ^ (a : ℕ) = algebraMap K N zK)
        simpa [v', zK] using hfix
      -- Compare `v` and `v'` via our core ultrafilter-germ theorem!
      obtain ⟨_, _, ρ, hρ0_pow, hρr_pow, hρ_v, hρ_M⟩ :=
        compare_two_chainTuples S a hIH w w hwS hwS v v' hv hv'_chain h0_eq hr_eq
      -- From `w.maps k * R(ρ_k^{m_k}) = R(ρ_{k+1}^{m_k}) * w.maps k` and `w.all_connectors k`,
      -- deduce `ρ_k^{m_k} = 1` and `ρ_{k+1}^{m_k} = 1`!
      have hρ_left : ∀ k : Fin w.len, (ρ k.castSucc) ^ (w.levels k : ℕ) = 1 := fun k =>
        (connector_conj_rot_eq_one (w.all_connectors k) (by simpa using hρ_M k)).1
      have hρ_right : ∀ k : Fin w.len, (ρ k.succ) ^ (w.levels k : ℕ) = 1 := fun k =>
        (connector_conj_rot_eq_one (w.all_connectors k) (by simpa using hρ_M k)).2
      -- Hence `(ρ j) ^ (w.extLevel a j.castSucc) = 1` and `(ρ j) ^ (w.extLevel a j.succ) = 1`
      have hρ_ext1 : (ρ j) ^ (w.extLevel a j.castSucc : ℕ) = 1 := by
        unfold ChainWord.extLevel
        by_cases h0 : j.1 = 0
        · simp only [Fin.val_castSucc, h0, ↓reduceDIte]
          have hj0 : j = 0 := Fin.ext h0
          rw [hj0]
          exact hρ0_pow
        · have hj_le : j.1 ≤ w.len := Nat.lt_succ_iff.mp j.2
          simp only [Fin.val_castSucc, h0, ↓reduceDIte, hj_le]
          have hj_eq : (⟨j.1 - 1, by omega⟩ : Fin w.len).succ = j := Fin.ext (by simp; omega)
          have h1 := hρ_right ⟨j.1 - 1, by omega⟩
          rwa [hj_eq] at h1
      have hρ_ext2 : (ρ j) ^ (w.extLevel a j.succ : ℕ) = 1 := by
        unfold ChainWord.extLevel
        have hne0 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
        by_cases hle : j.1 + 1 ≤ w.len
        · simp only [Fin.val_succ, hne0, ↓reduceDIte, hle]
          have hj_eq : (⟨j.1, by omega⟩ : Fin w.len).castSucc = j := Fin.ext rfl
          have hsub : (⟨j.1 + 1 - 1, by omega⟩ : Fin w.len) = ⟨j.1, by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel j.1 1)
          rw [hsub]
          have h1 := hρ_left ⟨j.1, by omega⟩
          rwa [hj_eq] at h1
        · simp only [Fin.val_succ, hne0, ↓reduceDIte, hle]
          have hj_last : j = Fin.last w.len := by have := j.2; exact Fin.ext (by dsimp [Fin.last]; omega)
          rw [hj_last]
          exact hρr_pow
      have hρ_gcd : (ρ j) ^ (w.junctionGcd a j) = 1 :=
        circle_pow_gcd_eq_one hρ_ext1 hρ_ext2
      apply Subtype.ext
      have hσu : ((σ uN : N) : Ω) = (v' j) ^ (w.junctionGcd a j) := by
        have h1 : uN = (⟨v j, hv_mem_N j⟩ : N) ^ (w.junctionGcd a j) := Subtype.ext rfl
        rw [h1, map_pow]
        rfl
      rw [hσu, show v' j = algebraMap ℂ Ω (ρ j : ℂ) * v j from hρ_v j, mul_pow,
        ← map_pow, show ((ρ j : ℂ) ^ (w.junctionGcd a j)) = 1 from by
          have := congrArg Subtype.val hρ_gcd
          simpa using this, map_one, one_mul]
    have hmem_range := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := N) uN).mpr hfixed
    rcases hmem_range with ⟨y, hy⟩
    have hy_eq : (y : Ω) = (v j) ^ (w.junctionGcd a j) := congrArg (fun x : N => (x : Ω)) hy
    rw [← hy_eq]
    exact y.2
  · -- Part 2: equation (3.2) follows immediately from `junctionGcd ∣ levels j` and `hv.2 j`
    intro j
    have hdvd_succ : w.junctionGcd a j.succ ∣ (w.levels j : ℕ) := by
      have h1 : w.extLevel a j.succ.castSucc = w.levels j := by
        unfold ChainWord.extLevel
        have hne0 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
        have hle : j.1 + 1 ≤ w.len := j.2
        simp only [Fin.val_castSucc, Fin.val_succ, hne0, ↓reduceDIte, hle, Nat.add_sub_cancel]
      unfold ChainWord.junctionGcd
      rw [h1]
      exact Nat.gcd_dvd_left _ _
    have hdvd_cast : w.junctionGcd a j.castSucc ∣ (w.levels j : ℕ) := by
      have h1 : w.extLevel a j.castSucc.succ = w.levels j := by
        unfold ChainWord.extLevel
        have hne0 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
        have hle : j.1 + 1 ≤ w.len := j.2
        simp only [Fin.val_succ, Fin.val_castSucc, hne0, ↓reduceDIte, hle, Nat.add_sub_cancel]
      unfold ChainWord.junctionGcd
      rw [h1]
      exact Nat.gcd_dvd_right _ _
    rw [← pow_mul, Nat.mul_div_cancel' hdvd_succ, ← pow_mul, Nat.mul_div_cancel' hdvd_cast]
    exact (hv.2 j).2

/-- §5.5 Uniqueness of displacement list for fixed powered endpoints: under `hIH` on `S \ {a}`,
any two `ChainWord`s with levels in `S \ {a}` realized by chain tuples with the SAME powered
endpoints `((v₁ 0)^a, (v₁ r₁)^a) = ((v₂ 0)^a, (v₂ r₂)^a)` have identical `dispList`! -/
theorem chainWord_dispList_eq_of_same_endpoints
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (w₁ w₂ : ChainWord)
    (hw₁S : w₁.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (hw₂S : w₂.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (v₁ : Fin (w₁.len + 1) → Ω) (v₂ : Fin (w₂.len + 1) → Ω)
    (hv₁ : w₁.IsChainTuple v₁) (hv₂ : w₂.IsChainTuple v₂)
    (h0_eq : (v₂ 0) ^ (a : ℕ) = (v₁ 0) ^ (a : ℕ))
    (hr_eq : (v₂ (Fin.last w₂.len)) ^ (a : ℕ) = (v₁ (Fin.last w₁.len)) ^ (a : ℕ)) :
    w₂.dispList = w₁.dispList := by
  obtain ⟨hr, _, ρ, _, _, _, hρ_M⟩ :=
    compare_two_chainTuples S a hIH w₁ w₂ hw₁S hw₂S v₁ v₂ hv₁ hv₂ h0_eq hr_eq
  unfold ChainWord.dispList
  apply List.ext_getElem
  · simp [hr]
  · intro k hk2 hk1
    simp only [List.length_ofFn] at hk2 hk1
    simp only [List.getElem_ofFn]
    let j : Fin w₁.len := ⟨k, hk1⟩
    have hM := hρ_M j
    have hM_eq : w₂.maps ⟨k, hk2⟩ =
        DiskAut.ofCircle ((ρ j.succ) ^ (w₁.levels j : ℕ)) * w₁.maps j *
          DiskAut.ofCircle (((ρ j.castSucc) ^ (w₁.levels j : ℕ))⁻¹) := by
      have hcast : j.cast hr.symm = (⟨k, hk2⟩ : Fin w₂.len) := rfl
      rw [hcast] at hM
      calc w₂.maps ⟨k, hk2⟩
          = (w₂.maps ⟨k, hk2⟩ * DiskAut.ofCircle ((ρ j.castSucc) ^ (w₁.levels j : ℕ))) *
              (DiskAut.ofCircle ((ρ j.castSucc) ^ (w₁.levels j : ℕ)))⁻¹ := by group
        _ = (DiskAut.ofCircle ((ρ j.succ) ^ (w₁.levels j : ℕ)) * w₁.maps j) *
              DiskAut.ofCircle (((ρ j.castSucc) ^ (w₁.levels j : ℕ))⁻¹) := by
            rw [hM, DiskAut.ofCircle_inv]
        _ = _ := rfl
    rw [hM_eq]
    exact (prop_5_5_displacement_cosine_proved (w₁.maps j) (w₁.all_connectors j)
      ((ρ j.succ) ^ (w₁.levels j : ℕ)) (((ρ j.castSucc) ^ (w₁.levels j : ℕ))⁻¹) 0).2.1

/-- §5.5 Finiteness of displacement lists over a finite set of right endpoints `Z`:
for fixed `y ∈ Ω` and finite `Z ⊆ Ω`, the set of displacement lists `w.dispList` of all
`ChainWord`s `w` with levels in `S \ {a}` realized between `y` and some `z ∈ Z` is finite! -/
theorem chainWord_dispList_finite_of_finite_endpoints
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (y : Ω) (Z : Set Ω) (hZ : Z.Finite) :
    { L : List ℝ | ∃ (w : ChainWord) (v : Fin (w.len + 1) → Ω),
      w.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) ∧
      w.IsChainTuple v ∧
      (v 0) ^ (a : ℕ) = y ∧
      (v (Fin.last w.len)) ^ (a : ℕ) ∈ Z ∧
      L = w.dispList }.Finite := by
  classical
  let f : Ω → Set (List ℝ) := fun z =>
    { L : List ℝ | ∃ (w : ChainWord) (v : Fin (w.len + 1) → Ω),
      w.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) ∧
      w.IsChainTuple v ∧
      (v 0) ^ (a : ℕ) = y ∧
      (v (Fin.last w.len)) ^ (a : ℕ) = z ∧
      L = w.dispList }
  have hsub : { L : List ℝ | ∃ (w : ChainWord) (v : Fin (w.len + 1) → Ω),
      w.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) ∧
      w.IsChainTuple v ∧
      (v 0) ^ (a : ℕ) = y ∧
      (v (Fin.last w.len)) ^ (a : ℕ) ∈ Z ∧
      L = w.dispList } ⊆ ⋃ z ∈ Z, f z := by
    rintro L ⟨w, v, hwS, hv, hy, hz, rfl⟩
    exact Set.mem_biUnion hz ⟨w, v, hwS, hv, hy, rfl, rfl⟩
  refine (hZ.biUnion (fun z _ => ?_)).subset hsub
  apply Set.Subsingleton.finite
  rintro L₁ ⟨w₁, v₁, hw₁S, hv₁, hy₁, hz₁, rfl⟩ L₂ ⟨w₂, v₂, hw₂S, hv₂, hy₂, hz₂, rfl⟩
  exact (chainWord_dispList_eq_of_same_endpoints S a hIH w₁ w₂ hw₁S hw₂S v₁ v₂ hv₁ hv₂
    (hy₂.trans hy₁.symm) (hz₂.trans hz₁.symm)).symm

end

end UltrafilterField

end MobiusLifts
