/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import MobiusLifts.Defs.PathDefs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Section 3.3 Peak-Curve Degree via Eisenstein's Criterion

Proves `lemma_3_3_peak_degree` unconditionally from Lean's three standard foundations:
for `A, B ≥ 2`, a connector `M ∈ Aut(𝔻)`, a transcendental element `U` over `ℂ`, and
`V^B = M(U^A)`, the extension `[ℂ(U, V) : ℂ(U)]` has exact degree `B`.

Method:
1. Over `ℂ[X]`, set `P_num = C(M.rot) * (X^A + C(M.shift))` and
   `P_den = 1 + C(conj M.shift) * X^A`, and `Q = P_num * P_den^(B - 1)`.
2. Pick a root `α ∈ ℂ` of `X^A + C(M.shift)` (via algebraic closure of `ℂ`). Since `M.shift ≠ 0`
   and `‖M.shift‖ < 1`, `X - C α` divides `P_num` to exact multiplicity `1` and does not divide
   `P_den`, so `Q ∈ ⟨X - C α⟩ \ ⟨X - C α⟩²`.
3. By Eisenstein's criterion (`Polynomial.irreducible_of_eisenstein_criterion`) and Gauss's
   lemma (`Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`), the monic polynomial
   `T^B - Q` is irreducible over `RatFunc ℂ ≃ₐ[ℂ] ℂ(U)`.
4. The element `W = P_den(U) * V` generates the same extension `ℂ(U, W) = ℂ(U, V)` over `ℂ(U)`
   and satisfies `W^B = Q(U)`, hence `minpoly ℂ(U) W` has degree `B`.
-/

@[expose] public section

namespace MobiusLifts

open Complex Polynomial
open scoped ComplexConjugate

noncomputable section

/-- Eisenstein irreducibility of `T^B - P_num * P_den^(B-1)` over `ℂ[X]` and `RatFunc ℂ`. -/
private lemma peak_poly_irreducible_ratFunc
    (A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (M : DiskAut) (hM : M.IsConnector) :
    let P_num : Polynomial ℂ := Polynomial.C (M.rot : ℂ) * (Polynomial.X ^ A + Polynomial.C (M.shift : ℂ))
    let P_den : Polynomial ℂ := 1 + Polynomial.C (conj (M.shift : ℂ)) * Polynomial.X ^ A
    let Q : Polynomial ℂ := P_num * P_den ^ (B - 1)
    let F : Polynomial (Polynomial ℂ) := Polynomial.X ^ B - Polynomial.C Q
    F.Monic ∧ Irreducible (F.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) := by
  intro P_num P_den Q F
  have hshift_ne : (M.shift : ℂ) ≠ 0 := by
    intro h0
    exact (DiskAut.isConnector_iff_shift_ne_zero M).mp hM (Complex.UnitDisc.coe_injective h0)
  have hF_monic : F.Monic := by
    dsimp only [F]
    have hlt : (Polynomial.C Q).degree < (Polynomial.X ^ B : Polynomial (Polynomial ℂ)).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by omega : 0 < B))
    exact (Polynomial.monic_X_pow B).sub_of_left hlt
  refine ⟨hF_monic, ?_⟩
  rw [← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hF_monic.isPrimitive]
  -- Pick a root α ∈ ℂ of X^A + M.shift:
  have hdeg_XA : (Polynomial.X ^ A + Polynomial.C (M.shift : ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_add_C (by omega : 0 < A)]
    exact_mod_cast (by omega : A ≠ 0)
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ A + Polynomial.C (M.shift : ℂ)) hdeg_XA
  have hα_pow : α ^ A = -(M.shift : ℂ) := by
    have h := Polynomial.IsRoot.def.mp hα_root
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : A ≠ 0)] at hα_pow
    exact hshift_ne (by linear_combination hα_pow)
  -- Prime ideal P_id = Ideal.span {X - C α} in ℂ[X]:
  let lin : Polynomial ℂ := Polynomial.X - Polynomial.C α
  have hlin_irr : Irreducible lin := Polynomial.irreducible_X_sub_C α
  have hlin_prime : Prime lin := UniqueFactorizationMonoid.irreducible_iff_prime.mp hlin_irr
  let P_id : Ideal (Polynomial ℂ) := Ideal.span {lin}
  have hP_prime : P_id.IsPrime := (Ideal.span_singleton_prime hlin_prime.ne_zero).mpr hlin_prime
  -- lin ∣ P_num:
  have hlin_dvd_num : lin ∣ P_num := by
    rw [Polynomial.dvd_iff_isRoot]
    simp only [P_num, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hα_pow, neg_add_cancel, mul_zero]
  -- ¬ lin^2 ∣ P_num (derivative at α is M.rot * A * α^(A-1) ≠ 0):
  have hlin2_ndvd_num : ¬ lin ^ 2 ∣ P_num := by
    intro hdvd
    rcases hdvd with ⟨R, hR⟩
    have hderiv := congrArg Polynomial.derivative hR
    have heval := congrArg (fun p : Polynomial ℂ => p.eval α) hderiv
    have hlhs : (Polynomial.derivative P_num).eval α =
        (M.rot : ℂ) * (A : ℂ) * α ^ (A - 1) := by
      simp only [P_num, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_add, Polynomial.derivative_X_pow, add_zero,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hrhs : (Polynomial.derivative (lin ^ 2 * R)).eval α = 0 := by
      simp only [lin, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, add_zero]
      norm_num
    rw [hlhs, hrhs] at heval
    have hAne : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero M.rot.coe_ne_zero hAne) (pow_ne_zero (A - 1) hα_ne) heval
  -- ¬ lin ∣ P_den (P_den.eval α = 1 - ‖M.shift‖² ≠ 0):
  have hlin_ndvd_den : ¬ lin ∣ P_den := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [P_den, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hα_pow, mul_neg]
    have h1 : (1 : ℂ) + -(conj (M.shift : ℂ) * (M.shift : ℂ)) =
        (1 - Complex.normSq (M.shift : ℂ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]; ring
    rw [h1]
    exact_mod_cast (sub_pos.mpr M.shift.normSq_lt_one).ne'
  -- Hence Q ∈ P_id and Q ∉ P_id^2:
  have hQ_mem : Q ∈ P_id := by
    rw [Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left hlin_dvd_num _
  have hQ_not_sq : Q ∉ P_id ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hdvd
    have hlin2 : lin ^ 2 ∣ P_num * P_den ^ (B - 1) := hdvd
    rcases hlin_dvd_num with ⟨P1, hP1⟩
    rw [hP1, sq, mul_assoc] at hlin2
    have hlin_dvd_rest : lin ∣ P1 * P_den ^ (B - 1) :=
      (mul_dvd_mul_iff_left hlin_prime.ne_zero).mp hlin2
    rcases hlin_prime.dvd_or_dvd hlin_dvd_rest with h1 | h2
    · apply hlin2_ndvd_num
      rcases h1 with ⟨P2, rfl⟩
      exact ⟨P2, by rw [hP1, sq]; ring⟩
    · exact hlin_ndvd_den (hlin_prime.dvd_of_dvd_pow h2)
  -- Apply Eisenstein's criterion to F = X^B - C Q:
  have hF_deg : F.degree = (B : WithBot ℕ) := by
    dsimp only [F]
    have hlt : (Polynomial.C Q).degree < (Polynomial.X ^ B : Polynomial (Polynomial ℂ)).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by omega : 0 < B))
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
  · rw [hF_monic.leadingCoeff]
    exact hP_prime.one_notMem
  · intro n hn
    rw [hF_deg] at hn
    have hnB : n < B := WithBot.coe_lt_coe.mp hn
    dsimp only [F]
    have hne : n ≠ B := ne_of_lt hnB
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    simp only [hne, ↓reduceIte, zero_sub, Ideal.neg_mem_iff]
    cases n with
    | zero => simpa using hQ_mem
    | succ k => simp
  · rw [hF_deg]
    exact WithBot.coe_pos.mpr (by omega : 0 < B)
  · dsimp only [F]
    have h0B : (0 : ℕ) ≠ B := by omega
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    simp only [h0B, ↓reduceIte, zero_sub, Polynomial.coeff_C_zero, Ideal.neg_mem_iff]
    exact hQ_not_sq
  · exact hF_monic.isPrimitive

/-- Proved `lemma_3_3_peak_degree`: for `A, B ≥ 2`, connector `M`, transcendental `U`,
and `V^B = M(U^A)`, we have `[ℂ(U, V) : ℂ(U)] = B`. -/
theorem lemma_3_3_peak_degree_proved
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (M : DiskAut) (hM : M.IsConnector)
    (U V : Ω) (hU : Transcendental ℂ U)
    (hVB : V ^ B = M.evalField (U ^ A)) :
    let L : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ ({U, V} : Set Ω)
    let uL : L := ⟨U, IntermediateField.subset_adjoin ℂ ({U, V} : Set Ω) (Or.inl rfl)⟩
    Module.finrank (IntermediateField.adjoin ℂ ({uL} : Set L)) L = B := by
  intro L uL
  let K : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({uL} : Set L)
  let P_num : Polynomial ℂ := Polynomial.C (M.rot : ℂ) * (Polynomial.X ^ A + Polynomial.C (M.shift : ℂ))
  let P_den : Polynomial ℂ := 1 + Polynomial.C (conj (M.shift : ℂ)) * Polynomial.X ^ A
  let Q : Polynomial ℂ := P_num * P_den ^ (B - 1)
  let F : Polynomial (Polynomial ℂ) := Polynomial.X ^ B - Polynomial.C Q
  have ⟨hF_monic, hF_irr_rf⟩ := peak_poly_irreducible_ratFunc A B hA hB M hM
  -- Construct the ring isomorphism φ : RatFunc ℂ ≃+* K sending X ↦ uK:
  let uK : K := ⟨uL, IntermediateField.subset_adjoin ℂ {uL} rfl⟩
  have huK_trans : Transcendental ℂ uK := by
    rintro ⟨p, hp0, hp⟩
    apply hU
    refine ⟨p, hp0, ?_⟩
    have h1 := congrArg (fun x : K => ((x : L) : Ω)) hp
    have h2 : ((Polynomial.aeval uK p : K) : L) = Polynomial.aeval uL p :=
      (Polynomial.aeval_algHom_apply K.val uK p).symm
    have h3 : ((Polynomial.aeval uL p : L) : Ω) = Polynomial.aeval U p :=
      (Polynomial.aeval_algHom_apply L.val uL p).symm
    simpa [h2, h3] using h1
  let evK : Polynomial ℂ →ₐ[ℂ] K := Polynomial.aeval uK
  have hevK_inj : Function.Injective evK := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact huK_trans ⟨p, hp0, hp⟩
  have hevK_nzd : ∀ y : nonZeroDivisors (Polynomial ℂ), IsUnit (evK y.1) := by
    intro y
    exact isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero y.2 (hevK_inj (by simpa using h0)))
  let φHom : RatFunc ℂ →+* K := IsLocalization.lift (M := nonZeroDivisors (Polynomial ℂ)) hevK_nzd
  have hφ_comp : ∀ p : Polynomial ℂ, φHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = evK p :=
    fun p => IsLocalization.lift_eq hevK_nzd p
  -- φHom is surjective onto K because its range is a subfield of L containing ℂ and uL:
  have hφ_surj : Function.Surjective φHom := by
    intro y
    let S : IntermediateField ℂ L :=
      { carrier := Set.range (fun r : RatFunc ℂ => (φHom r : L))
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩
        zero_mem' := ⟨0, by simp⟩
        inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by simp⟩
        algebraMap_mem' := fun c => ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c), by
          dsimp only; rw [hφ_comp]; simp [evK]⟩ }
    have hK_le_S : K ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X, by
        dsimp only; rw [hφ_comp]; simp [evK, uK]⟩
    rcases hK_le_S y.2 with ⟨r, hr⟩
    exact ⟨r, Subtype.ext hr⟩
  let φ : RatFunc ℂ ≃+* K := RingEquiv.ofBijective φHom ⟨φHom.injective, hφ_surj⟩
  -- Transport irreducibility of F along φ : RatFunc ℂ ≃+* K:
  let FK : Polynomial K := (F.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).map φ.toRingHom
  have hFK_irr : Irreducible FK :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ).toMulEquiv).mpr hF_irr_rf
  have hFK_monic : FK.Monic := (hF_monic.map _).map _
  have hFK_eq : FK = Polynomial.X ^ B - Polynomial.C (evK Q) := by
    dsimp only [FK, F]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    change Polynomial.X ^ B - Polynomial.C (φHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q)) = _
    rw [hφ_comp]
  have hFK_deg : FK.natDegree = B := by
    rw [hFK_eq]
    have hlt : (Polynomial.C (evK Q)).natDegree < (Polynomial.X ^ B : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  -- Define W = P_den(U) * V ∈ L, show W^B = Q(U), and L = K(W):
  have hPden_ne : evK P_den ≠ 0 := by
    intro h0
    have hp0 : P_den = 0 := hevK_inj (by simpa using h0)
    have h0' := congrArg (fun p : Polynomial ℂ => p.eval 0) hp0
    simp [P_den, zero_pow (by omega : A ≠ 0)] at h0'
  have hev_val : ∀ p : Polynomial ℂ, (((evK p : K) : L) : Ω) = Polynomial.aeval U p := by
    intro p
    have h1 : ((evK p : K) : L) = Polynomial.aeval uL p :=
      (Polynomial.aeval_algHom_apply K.val uK p).symm
    have h2 : ((Polynomial.aeval uL p : L) : Ω) = Polynomial.aeval U p :=
      (Polynomial.aeval_algHom_apply L.val uL p).symm
    rw [h1, h2]
  have hPden_val : (((evK P_den : K) : L) : Ω) = 1 + algebraMap ℂ Ω (conj (M.shift : ℂ)) * U ^ A := by
    rw [hev_val]; simp [P_den]
  have hPnum_val : (((evK P_num : K) : L) : Ω) =
      algebraMap ℂ Ω (M.rot : ℂ) * (U ^ A + algebraMap ℂ Ω (M.shift : ℂ)) := by
    rw [hev_val]; simp [P_num]
  let vL : L := ⟨V, IntermediateField.subset_adjoin ℂ ({U, V} : Set Ω) (Or.inr rfl)⟩
  let W : L := (evK P_den : L) * vL
  have hW_pow : (W : Ω) ^ B = (((evK Q : K) : L) : Ω) := by
    change ((((evK P_den : K) : L) : Ω) * V) ^ B = (((evK (P_num * P_den ^ (B - 1)) : K) : L) : Ω)
    rw [mul_pow, hVB, map_mul, map_pow]
    change (((evK P_den : K) : L) : Ω) ^ B * M.evalField (U ^ A) =
      (((evK P_num : K) : L) : Ω) * (((evK P_den : K) : L) : Ω) ^ (B - 1)
    unfold DiskAut.evalField
    rw [← hPnum_val, ← hPden_val]
    have hB1 : B = (B - 1) + 1 := by omega
    conv_lhs => rw [hB1, pow_succ]
    have hne : (((evK P_den : K) : L) : Ω) ≠ 0 := fun h => hPden_ne (Subtype.ext (Subtype.ext h))
    calc (((evK P_den : K) : L) : Ω) ^ (B - 1) * (((evK P_den : K) : L) : Ω) *
          ((((evK P_num : K) : L) : Ω) / (((evK P_den : K) : L) : Ω))
        = (((evK P_den : K) : L) : Ω) ^ (B - 1) *
            ((((evK P_num : K) : L) : Ω) * ((((evK P_den : K) : L) : Ω) / (((evK P_den : K) : L) : Ω))) := by
          ring
      _ = (((evK P_num : K) : L) : Ω) * (((evK P_den : K) : L) : Ω) ^ (B - 1) := by
          rw [div_self hne, mul_one, mul_comm]
  have hW_aeval : Polynomial.aeval W FK = 0 := by
    rw [hFK_eq, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    apply Subtype.ext
    change (W : Ω) ^ B - (((evK Q : K) : L) : Ω) = 0
    rw [hW_pow, sub_self]
  have hW_minpoly : minpoly K W = FK :=
    (minpoly.eq_of_irreducible_of_monic hFK_irr hW_aeval hFK_monic).symm
  have hW_int : IsIntegral K W := ⟨FK, hFK_monic, hW_aeval⟩
  -- Show IntermediateField.adjoin K ({W} : Set L) = ⊤:
  have htop : IntermediateField.adjoin K ({W} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let T : IntermediateField ℂ Ω :=
      { carrier := { z : Ω | ∃ y : L, (y : Ω) = z ∧ y ∈ IntermediateField.adjoin K ({W} : Set L) }
        mul_mem' := by
          rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
          exact ⟨a * b, rfl, mul_mem ha hb⟩
        one_mem' := ⟨1, rfl, one_mem _⟩
        add_mem' := by
          rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
          exact ⟨a + b, rfl, add_mem ha hb⟩
        zero_mem' := ⟨0, rfl, zero_mem _⟩
        inv_mem' := by
          rintro _ ⟨a, rfl, ha⟩
          exact ⟨a⁻¹, rfl, inv_mem ha⟩
        algebraMap_mem' := fun c =>
          ⟨algebraMap ℂ L c, rfl, by
            have h1 : algebraMap ℂ L c = algebraMap K L (algebraMap ℂ K c) := rfl
            rw [h1]
            exact IntermediateField.algebraMap_mem _ _⟩ }
    have hL_le_T : L ≤ T := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with hzU | hzV
      · rw [hzU]
        exact ⟨algebraMap K L uK, rfl, IntermediateField.algebraMap_mem _ uK⟩
      · rw [hzV]
        refine ⟨(algebraMap K L (evK P_den))⁻¹ * W, ?_,
          mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
            (IntermediateField.subset_adjoin K {W} rfl)⟩
        change (((evK P_den : K) : L) : Ω)⁻¹ * ((((evK P_den : K) : L) : Ω) * V) = V
        have hne : (((evK P_den : K) : L) : Ω) ≠ 0 := fun h => hPden_ne (Subtype.ext (Subtype.ext h))
        rw [inv_mul_cancel_left₀ hne]
    rcases hL_le_T x.2 with ⟨y, hy_eq, hy_mem⟩
    have hxy : x = y := Subtype.ext hy_eq.symm
    rwa [hxy]
  have hfin : Module.finrank K (IntermediateField.adjoin K ({W} : Set L)) = B := by
    rw [IntermediateField.adjoin.finrank hW_int, hW_minpoly, hFK_deg]
  rw [htop] at hfin
  exact (LinearEquiv.finrank_eq (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv).symm.trans hfin

end

end MobiusLifts
