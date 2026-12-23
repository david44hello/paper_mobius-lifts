/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.CurveInterface
import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# The facts on curves are true

`CurveFacts.curveTheoryHyp` proves the four textbook facts of `CurveTheory`. The theory of function fields
is the one of Tau Ceti (https://github.com/TauCetiProject/TauCeti): places, the fundamental identity for a
finite extension, the Hurwitz genus formula, and the finiteness of the automorphism group for genus at
least 2. Here a nonconstant function `x` makes the function field a finite extension of the field of
rational functions, with `X` sent to `x`. The place of `k(X)` below a place `P` is the value of `x` at `P`,
and the ramification index of `P` over it is the ramification index of `x`.
-/

open TauCeti Polynomial IntermediateField

namespace MobiusLifts.CurveFacts

/-! ## Values and ramification indices at a place -/

section Values

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open Classical in
/-- The value in `ℙ¹(k) = Option k` of a function at a place: `some c` if the function minus `c` vanishes there. -/
noncomputable def valAt (P : Place k K) (x : K) : Option k :=
  if h : ∃ c : k, 0 < P.ord (x - algebraMap k K c) then some h.choose else none

/-- The ramification index of a function at a place: its pole order, or the order of the function minus its value. -/
noncomputable def ramIdx (P : Place k K) (x : K) : ℕ :=
  match valAt P x with
  | none => (-P.ord x).toNat
  | some c => (P.ord (x - algebraMap k K c)).toNat

theorem sub_const_ne_zero {x : K} (hx : Transcendental k x) (c : k) : x - algebraMap k K c ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  exact hx (h ▸ isAlgebraic_algebraMap c)

theorem valAt_eq_some_iff (P : Place k K) {x : K} (hx : Transcendental k x) (c : k) :
    valAt P x = some c ↔ 0 < P.ord (x - algebraMap k K c) := by
  unfold valAt
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hc
      exact P.eq_of_valuation_sub_lt_one
        ((P.valuation_lt_one_iff_ord_pos (sub_const_ne_zero hx _)).2 h.choose_spec)
        ((P.valuation_lt_one_iff_ord_pos (sub_const_ne_zero hx _)).2 hc)
  · simp only [false_iff]
    exact fun hc => h ⟨c, hc⟩

theorem exists_const (P : Place k K) (hP : P.degree = 1) (x : K) (h0 : 0 ≤ P.ord x) :
    ∃ c : k, P.valuation (x - algebraMap k K c) < 1 :=
  P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.1 hP x (P.mem_integers_iff_ord_nonneg.2 h0)

theorem valAt_eq_none_iff (P : Place k K) (hP : P.degree = 1) {x : K} (hx : Transcendental k x) :
    valAt P x = none ↔ P.ord x < 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, hc⟩ := exists_const P hP x (not_lt.1 hn)
    have hs := (valAt_eq_some_iff P hx c).2 ((P.valuation_lt_one_iff_ord_pos (sub_const_ne_zero hx c)).1 hc)
    rw [h] at hs
    cases hs
  · intro h
    rcases hv : valAt P x with _ | c
    · rfl
    · exfalso
      have hc := (valAt_eq_some_iff P hx c).1 hv
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hx isAlgebraic_zero
      have hmin := P.min_ord_le_ord_add (f := x - algebraMap k K c) (g := algebraMap k K c)
        (by rwa [sub_add_cancel])
      rw [sub_add_cancel, P.ord_algebraMap] at hmin
      have h0 : (0 : ℤ) ≤ min (P.ord (x - algebraMap k K c)) 0 := le_min hc.le le_rfl
      omega

theorem exists_unique_val (P : Place k K) (hP : P.degree = 1) (x : K) (h0 : 0 ≤ P.ord x) :
    ∃! c : k, x = algebraMap k K c ∨ 0 < P.ord (x - algebraMap k K c) := by
  have key : ∀ c : k, (x = algebraMap k K c ∨ 0 < P.ord (x - algebraMap k K c)) ↔
      P.valuation (x - algebraMap k K c) < 1 := by
    intro c
    by_cases h : x = algebraMap k K c
    · simp [h]
    · rw [P.valuation_lt_one_iff_ord_pos (sub_ne_zero.2 h)]
      simp [h]
  obtain ⟨c, hc⟩ := exists_const P hP x h0
  exact ⟨c, (key c).2 hc, fun d hd => P.eq_of_valuation_sub_lt_one ((key d).1 hd) hc⟩

theorem ramIdx_at_none (P : Place k K) (hP : P.degree = 1) {x : K} (hx : Transcendental k x)
    (h : valAt P x = none) : (ramIdx P x : ℤ) = -P.ord x := by
  have := (valAt_eq_none_iff P hP hx).1 h
  simp only [ramIdx, h]
  omega

theorem ramIdx_at_some (P : Place k K) {x : K} {c : k} (hx : Transcendental k x)
    (h : valAt P x = some c) : (ramIdx P x : ℤ) = P.ord (x - algebraMap k K c) := by
  have := (valAt_eq_some_iff P hx c).1 h
  simp only [ramIdx, h]
  omega

variable (k K) in
/-- An algebraically closed field is integrally closed in every larger field. -/
theorem isIntegrallyClosedIn [IsAlgClosed k] : IsIntegrallyClosedIn k K := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap k K).injective, fun {x} hx => ?_⟩
  exact minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))

end Values

/-! ## A function field over the field of rational functions -/

section Cover

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The place of `k(X)` at a point of `ℙ¹(k)`. -/
noncomputable def point (α : Option k) : Place k (RatFunc k) := Place.ratFuncDegreeOneEquiv k α

theorem point_injective : Function.Injective (point (k := k)) :=
  Subtype.val_injective.comp (Place.ratFuncDegreeOneEquiv k).injective

variable [IsAlgClosed k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]

omit [IsAlgClosed k] in
variable (k K) in
theorem isFunctionField : IsFunctionField k K := isFunctionField_iff_functionField.mpr inferInstance

theorem degree_eq_one (P : Place k K) : P.degree = 1 :=
  P.degree_eq_one_of_isAlgClosed_of_isFunctionField (isFunctionField k K)

variable (k K) in
/-- The image of `X`. -/
noncomputable def gen : K := algebraMap (RatFunc k) K RatFunc.X

omit [IsAlgClosed k] in
variable (k K) in
theorem transcendental_gen : Transcendental k (gen k K) :=
  (transcendental_algebraMap_iff (R := k) (FaithfulSMul.algebraMap_injective (RatFunc k) K)).mpr
    RatFunc.transcendental_X

omit [IsAlgClosed k] [FiniteDimensional (RatFunc k) K] in
theorem gen_sub (c : k) : gen k K - algebraMap k K c =
    algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) (X - C c)) := by
  rw [map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    ← IsScalarTower.algebraMap_apply]
  rfl

/-- Over the point `α` the function `X` has the value `α`, and its ramification index is that of the extension. -/
theorem restrict_eq_point (P : Place k K) :
    ∃ α, P.restrict k (RatFunc k) = point α ∧ valAt P (gen k K) = α ∧
      ramIdx P (gen k K) = Place.ramificationIdx (RatFunc k) P := by
  have hx := transcendental_gen k K
  have hP := degree_eq_one P
  have hpos := Place.ramificationIdx_pos (RatFunc k) P
  have hQ : (P.restrict k (RatFunc k)).degree = 1 :=
    Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ (IsFunctionField.ratFunc k)
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hQ with h | ⟨a, h⟩
  · have ho : P.ord (gen k K) = -(Place.ramificationIdx (RatFunc k) P : ℤ) := by
      have := P.ord_algebraMap_restrict k (RatFunc k) RatFunc.X
      rw [h, Place.ord_infty, RatFunc.intDegree_X] at this
      rw [gen, this]
      ring
    have hv : valAt P (gen k K) = none := (valAt_eq_none_iff P hP hx).2 (by omega)
    refine ⟨none, by simpa [point] using h, hv, ?_⟩
    have := ramIdx_at_none P hP hx hv
    omega
  · have ho : P.ord (gen k K - algebraMap k K a) = (Place.ramificationIdx (RatFunc k) P : ℤ) := by
      have := P.ord_algebraMap_restrict k (RatFunc k) (algebraMap k[X] (RatFunc k) (X - C a))
      rw [h, (Place.isUniformizer_iff_ord_eq_one _).1
        (Place.isUniformizer_adicOfIrreducible (irreducible_X_sub_C a))] at this
      rw [gen_sub, this]
      ring
    have hv : valAt P (gen k K) = some a := (valAt_eq_some_iff P hx a).2 (by omega)
    refine ⟨some a, by simpa [point] using h, hv, ?_⟩
    have := ramIdx_at_some P hx hv
    omega

theorem valAt_gen_iff (P : Place k K) (α : Option k) :
    valAt P (gen k K) = α ↔ P.restrict k (RatFunc k) = point α := by
  obtain ⟨β, h1, h2, -⟩ := restrict_eq_point P
  rw [h1, h2]
  exact point_injective.eq_iff.symm

theorem ramIdx_gen (P : Place k K) : ramIdx P (gen k K) = Place.ramificationIdx (RatFunc k) P := by
  obtain ⟨β, -, -, h⟩ := restrict_eq_point P
  exact h

variable (k K) in
theorem fiber_finite_gen (α : Option k) : {P : Place k K | valAt P (gen k K) = α}.Finite := by
  simp only [valAt_gen_iff]
  exact Place.finite_setOf_restrict_eq k (RatFunc k) (point α)

theorem fiber_sum_gen (α : Option k) (s : Finset (Place k K)) (hs : ∀ P, P ∈ s ↔ valAt P (gen k K) = α) :
    ∑ P ∈ s, ramIdx P (gen k K) = Module.finrank (RatFunc k) K := by
  rw [← Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField k (RatFunc k)
    (IsFunctionField.ratFunc k) (point α) (s := s) fun P => by rw [hs, valAt_gen_iff]]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hQ : (P.restrict k (RatFunc k)).degree = 1 :=
    Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ (IsFunctionField.ratFunc k)
  have h := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k (RatFunc k) P
  rw [Module.finrank_self, degree_eq_one P, hQ, mul_one, mul_one] at h
  rw [ramIdx_gen, ← h, mul_one]

variable [CharZero k]

omit [Algebra k K] [IsAlgClosed k] [IsScalarTower k (RatFunc k) K] in
variable (k K) in
theorem isSeparable : Algebra.IsSeparable (RatFunc k) K := by
  have : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  infer_instance

variable (k K) in
theorem ramSupport_finite_gen : {P : Place k K | 1 < ramIdx P (gen k K)}.Finite := by
  have := isSeparable k K
  refine (Divisor.different k K (IsFunctionField.ratFunc k)).support.finite_toSet.subset fun P hP => ?_
  rw [Set.mem_ofPred_eq, ramIdx_gen] at hP
  exact Divisor.mem_support_different_of_one_lt_ramificationIdx k K _ hP

theorem riemann_hurwitz_gen (s : Finset (Place k K)) (hs : ∀ P, P ∈ s ↔ 1 < ramIdx P (gen k K)) :
    2 * (genus k K : ℤ) - 2 = -2 * (Module.finrank (RatFunc k) K : ℤ) + ∑ P ∈ s, ((ramIdx P (gen k K) : ℤ) - 1) := by
  have := isSeparable k K
  rw [hurwitz_genus_formula_ratFunc (isIntegrallyClosedIn k K),
    ← (Divisor.tameDifferent_eq_different_iff k K (IsFunctionField.ratFunc k)).2
      fun P => Place.isTame_of_charZero k (RatFunc k) P, Divisor.degree_eq_sum_support]
  congr 1
  have hc : ∀ P : Place k K, Divisor.tameDifferent k K (IsFunctionField.ratFunc k) P =
      (ramIdx P (gen k K) : ℤ) - 1 := fun P => by
    rw [ramIdx_gen]
    exact Divisor.coeff_tameDifferent k K (IsFunctionField.ratFunc k) P
  have hsupp : (Divisor.tameDifferent k K (IsFunctionField.ratFunc k)).support = s := by
    ext P
    rw [Finsupp.mem_support_iff, hs, hc]
    have := Place.ramificationIdx_pos (RatFunc k) P
    rw [← ramIdx_gen] at this
    omega
  rw [hsupp]
  exact Finset.sum_congr rfl fun P _ => by rw [hc, degree_eq_one P, Nat.cast_one, mul_one]

end Cover

/-! ## Every nonconstant function -/

section Every

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]

/-- What a nonconstant function `x` gives: the four facts on the cover `x : K → ℙ¹`. -/
theorem cover_facts (hK : IsFunctionField k K) {x : K} (hx : Transcendental k x) :
    (∀ α : Option k, {P : Place k K | valAt P x = α}.Finite) ∧
    (∀ (α : Option k) (s : Finset (Place k K)), (∀ P, P ∈ s ↔ valAt P x = α) →
      ∑ P ∈ s, ramIdx P x = Module.finrank k⟮x⟯ K) ∧
    {P : Place k K | 1 < ramIdx P x}.Finite ∧
    ∀ s : Finset (Place k K), (∀ P, P ∈ s ↔ 1 < ramIdx P x) →
      2 * (genus k K : ℤ) - 2 = -2 * (Module.finrank k⟮x⟯ K : ℤ) + ∑ P ∈ s, ((ramIdx P x : ℤ) - 1) := by
  let e : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
  let : Algebra (RatFunc k) K := ((algebraMap k⟮x⟯ K).comp e.toAlgHom.toRingHom).toAlgebra
  have he : ∀ r : RatFunc k, algebraMap (RatFunc k) K r = algebraMap k⟮x⟯ K (e r) := fun _ => rfl
  have : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [he, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional (RatFunc k) K := isFunctionField_iff_functionField.mp hK
  have hgen : gen k K = x := by
    rw [gen, he]
    simp [e, RatFunc.algEquivOfTranscendental_X]
  have hrank : Module.finrank (RatFunc k) K = Module.finrank k⟮x⟯ K :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl K) (by ext r; exact (he r).symm)
  have h1 := fiber_finite_gen k K
  have h2 := fiber_sum_gen (k := k) (K := K)
  have h3 := ramSupport_finite_gen k K
  have h4 := riemann_hurwitz_gen (k := k) (K := K)
  rw [hgen] at h3
  simp only [hgen, hrank] at h1 h2 h4
  exact ⟨h1, h2, h3, h4⟩

theorem finite_automorphisms (hK : IsFunctionField k K) (hg : 2 ≤ genus k K) : Finite (K ≃ₐ[k] K) :=
  finite_algEquiv_of_two_le_genus hK (isIntegrallyClosedIn k K) (fun _ => Nat.cast_injective.injOn) hg

end Every

/-! ## The curve theory -/

/-- A function field in the sense of `IsFunctionField1` is one in the sense of Tau Ceti. -/
theorem IsFunctionField1.isFunctionField {Ω : Type*} [Field Ω] [Algebra ℂ Ω] {L : IntermediateField ℂ Ω}
    (hL : IsFunctionField1 L) : IsFunctionField ℂ L := by
  obtain ⟨x, hx, hfinite⟩ := hL
  have : FiniteDimensional ℂ⟮x⟯ L := hfinite
  exact hx.isFunctionField_adjoin.finite_extension

theorem degree_eq_one_of_isFunctionField1 {Ω : Type*} [Field Ω] [Algebra ℂ Ω] {L : IntermediateField ℂ Ω}
    (hL : IsFunctionField1 L) (P : Place ℂ L) : P.degree = 1 :=
  P.degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField1.isFunctionField hL)

/-- The curve theory: places, orders, values, ramification indices and the genus are those of Tau Ceti. -/
noncomputable def curveTheory (Ω : Type) [Field Ω] [Algebra ℂ Ω] : CurveTheory Ω where
  Place L _ := TauCeti.Place ℂ L
  genus L _ := TauCeti.genus ℂ L
  ord _ P x := P.ord x
  ord_mul := by
    intro L hL P a b ha hb
    exact P.ord_mul ha hb
  ord_add_ge := by
    intro L hL P a b _ _ hab
    exact P.min_ord_le_ord_add hab
  ord_algebraMap := by
    intro L hL P c _
    exact P.ord_algebraMap c
  exists_unique_val hL P x h0 := exists_unique_val P (degree_eq_one_of_isFunctionField1 hL P) x h0
  valAt _ P x := valAt P x
  valAt_eq_none_iff hL P _ hx := valAt_eq_none_iff P (degree_eq_one_of_isFunctionField1 hL P) hx
  valAt_eq_some_iff _ P _ c hx := valAt_eq_some_iff P hx c
  ramIdx _ P x := ramIdx P x
  ramIdx_at_none hL P _ hx h := ramIdx_at_none P (degree_eq_one_of_isFunctionField1 hL P) hx h
  ramIdx_at_some _ P _ _ hx h := ramIdx_at_some P hx h
  fiber_finite hL _ hx α := (cover_facts (IsFunctionField1.isFunctionField hL) hx).1 α
  fiber_sum_ramIdx hL _ hx α := (cover_facts (IsFunctionField1.isFunctionField hL) hx).2.1 α _ fun P => by simp
  ramSupport_finite hL _ hx := (cover_facts (IsFunctionField1.isFunctionField hL) hx).2.2.1
  riemann_hurwitz hL _ hx := (cover_facts (IsFunctionField1.isFunctionField hL) hx).2.2.2 _ fun P => by simp
  hurwitz_finite hL hg := finite_automorphisms (IsFunctionField1.isFunctionField hL) hg

/-- The curve theory exists for every algebraically closed field that contains `ℂ`. -/
public noncomputable def curveTheoryHyp : CurveTheoryHyp := fun Ω _ _ _ => curveTheory Ω

end MobiusLifts.CurveFacts
