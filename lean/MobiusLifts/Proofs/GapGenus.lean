/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.CurveInterface
public import MobiusLifts.Defs.PathDefs
public import MobiusLifts.Proofs.DiskEngines
public import MobiusLifts.Proofs.KummerEndAction
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Section 3.3–3.4: Gap Genus, Genus-One Branch Values, and Adjacent Gaps

Built on `CurveTheory`, `DiskEngines`, and `KummerEndAction`. The field finiteness results
(`IsFunctionField1.finite_over_transcendental`, `finrank_pos_of_transcendental`) use ordinary
field theory; the genus, branch-locus, and endpoint results assume the explicit `CT : CurveTheory Ω`
data (with only Lean's three standard foundations `[propext, Classical.choice, Quot.sound]`):

1. `IsFunctionField1.finite_over_transcendental`: any transcendental element `x ∈ L` of a
   one-variable function field `L / ℂ` has `[L : ℂ(x)] < ∞` and `0 < [L : ℂ(x)]`.
2. Valuation and ramification-index laws on `CurveTheory`: `ramIdx_pow` for `x ↦ x^e` and
   `ramIdx_evalField` for `x ↦ M(x)` (`M ∈ Aut(𝔻)`).
3. `rational_field_genus_zero`: if `L = ℂ(x)` for a transcendental `x`, then `CT.genus L hL = 0`.
4. `lemma_3_3_gap_genus_and_branch_values_proved`: any function field containing a gap's
   intermediate powers has `1 ≤ CT.genus L hL`, and when `CT.genus L hL = 1`, both endpoint
   projections `y` and `z` have branch locus `{b, -b, b*, -b*}` (`b ∈ 𝔻 \ {0}`) with constant
   ramification index `2` over those four fibers and `1` elsewhere.
5. `corollary_3_4_adjacent_gaps_proved`: two gaps joined by a connector `J` in a common function
   field `L` force `2 ≤ CT.genus L hL`.
6. `corollary_3_4_gap_strict_gt_endpoint_proved`: a function field containing a gap strictly
   contains both endpoint rational fields `ℂ(y)` and `ℂ(z)`.
-/

@[expose] public section

namespace MobiusLifts

open Complex Polynomial
open scoped ComplexConjugate BigOperators

noncomputable section

/-! ### Part 1: Function-field finiteness over any transcendental element -/

/-- Transcendence in an intermediate field `L ≤ Ω` agrees with transcendence in `Ω`. -/
lemma transcendental_coe_iff {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {L : IntermediateField ℂ Ω} {x : L} :
    Transcendental ℂ (x : Ω) ↔ Transcendental ℂ x := by
  constructor
  · intro hx halg
    apply hx
    rcases halg with ⟨p, hp, hpe⟩
    refine ⟨p, hp, ?_⟩
    have hmap := Polynomial.aeval_algHom_apply L.val x p
    change Polynomial.aeval (L.val x) p = 0
    rw [hmap, hpe, map_zero]
  · intro hx halg
    apply hx
    rcases halg with ⟨p, hp, hpe⟩
    refine ⟨p, hp, ?_⟩
    apply L.val.injective
    rw [map_zero]
    have hmap := Polynomial.aeval_algHom_apply L.val x p
    change L.val ((Polynomial.aeval x) p) = 0
    rw [← hmap]
    exact hpe

/-- Transcendence is preserved and reflected by positive powers `x ↦ x^n` (`n ≥ 1`). -/
lemma transcendental_pow_iff {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {x : Ω} {n : ℕ} (hn : 0 < n) :
    Transcendental ℂ (x ^ n) ↔ Transcendental ℂ x := by
  constructor
  · intro hxn halg
    apply hxn
    exact (isAlgebraic_iff_isIntegral.mpr ((isAlgebraic_iff_isIntegral.mp halg).pow n))
  · intro hx halg
    apply hx
    rcases halg with ⟨p, hp, hpe⟩
    refine ⟨p.comp (Polynomial.X ^ n), ?_, ?_⟩
    · intro hcomp
      have hdeg : (Polynomial.X ^ n : Polynomial ℂ).natDegree ≠ 0 := by
        rw [Polynomial.natDegree_X_pow]; omega
      exact hp ((Polynomial.comp_eq_zero_iff.mp hcomp).resolve_right (by
        intro hC
        have := congrArg Polynomial.natDegree hC.2
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at this
        omega))
    · rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow]
      exact hpe

/-- For a transcendental `x`, the Möbius denominator `1 + conj a * x` is always nonzero. -/
lemma DiskAut.denom_evalField_ne_zero {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (M : DiskAut) {x : Ω} (hx : Transcendental ℂ x) :
    (1 : Ω) + algebraMap ℂ Ω (conj (M.shift : ℂ)) * x ≠ 0 := by
  intro h0
  by_cases ha : (M.shift : ℂ) = 0
  · simp [ha] at h0
  · have hca : conj (M.shift : ℂ) ≠ 0 := (_root_.map_ne_zero conj).mpr ha
    have hx_eq : x = algebraMap ℂ Ω (-(conj (M.shift : ℂ))⁻¹) := by
      have hcaΩ : algebraMap ℂ Ω (conj (M.shift : ℂ)) ≠ 0 :=
        (_root_.map_ne_zero (algebraMap ℂ Ω)).mpr hca
      apply mul_left_cancel₀ hcaΩ
      rw [← map_mul, mul_neg, mul_inv_cancel₀ hca, map_neg, map_one]
      linear_combination h0
    apply hx
    rw [hx_eq]
    exact isAlgebraic_algebraMap _

/-- A disk automorphism preserves transcendence over `ℂ`. -/
lemma transcendental_evalField {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (M : DiskAut) {x : Ω} (hx : Transcendental ℂ x) :
    Transcendental ℂ (M.evalField x) := by
  intro halg
  apply hx
  have hden := M.denom_evalField_ne_zero hx
  have hinv := (DiskAut.inv_evalField_evalField M hden).2
  rw [← hinv]
  unfold DiskAut.evalField
  rw [div_eq_mul_inv]
  exact ((isAlgebraic_algebraMap _).mul (halg.add (isAlgebraic_algebraMap _))).mul
    ((isAlgebraic_one (R := ℂ)).add ((isAlgebraic_algebraMap _).mul halg)).inv

/-- Every element of `ℂ(t)` is a ratio `p(t) / q(t)` of polynomials in `t` with `q(t) ≠ 0`. -/
private lemma mem_adjoin_singleton_eq_div {L : Type*} [Field L] [Algebra ℂ L] (t : L)
    {z : L} (hz : z ∈ IntermediateField.adjoin ℂ ({t} : Set L)) :
    ∃ p q : Polynomial ℂ, Polynomial.aeval t q ≠ 0 ∧
      z = Polynomial.aeval t p / Polynomial.aeval t q := by
  let S : IntermediateField ℂ L :=
    { carrier := { y : L | ∃ p q : Polynomial ℂ, Polynomial.aeval t q ≠ 0 ∧
        y = Polynomial.aeval t p / Polynomial.aeval t q }
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : Polynomial.aeval t p = 0
        · refine ⟨0, 1, by simp, ?_⟩
          rw [hp, zero_div, inv_zero, map_zero, map_one, zero_div]
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin ℂ ({t} : Set L) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact ⟨Polynomial.X, 1, by simp, by simp⟩
  exact hle hz

/-- In a function field `L` of transcendence degree `1` over `ℂ`, `L` is finite-dimensional
over `ℂ(x)` for EVERY transcendental element `x ∈ L`. -/
lemma IsFunctionField1.finite_over_transcendental {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {L : IntermediateField ℂ Ω} (hL : IsFunctionField1 L)
    {x : L} (hx : Transcendental ℂ x) :
    Module.Finite (IntermediateField.adjoin ℂ ({x} : Set L)) L := by
  classical
  rcases hL with ⟨t, _ht, hfin_t⟩
  let K : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({t} : Set L)
  let F : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({x} : Set L)
  have : Module.Finite K L := hfin_t
  -- `x` is algebraic over `K = ℂ(t)` because `L / K` is finite:
  have hx_algK : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  rcases hx_algK with ⟨P, hP_ne, hP_eval⟩
  -- Write each nonzero coefficient of `P` as `p_i(t) / q_i(t)`:
  have hcoeff : ∀ i : ℕ, ∃ p q : Polynomial ℂ, Polynomial.aeval t q ≠ 0 ∧
      ((P.coeff i : K) : L) = Polynomial.aeval t p / Polynomial.aeval t q := fun i =>
    mem_adjoin_singleton_eq_div t (P.coeff i).2
  choose p q hq_ne hcoeff_eq using hcoeff
  let Q : Polynomial ℂ := ∏ i ∈ P.support, q i
  have hQ_ne : Polynomial.aeval t Q ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq_ne i
  let r : ℕ → Polynomial ℂ := fun i =>
    if i ∈ P.support then p i * ∏ j ∈ P.support.erase i, q j else 0
  have hr_eval : ∀ i ∈ P.support,
      Polynomial.aeval t (r i) = Polynomial.aeval t Q * ((P.coeff i : K) : L) := by
    intro i hi
    simp only [r, hi, ↓reduceIte, map_mul, map_prod]
    rw [hcoeff_eq i]
    have hQ_split : Polynomial.aeval t Q =
        Polynomial.aeval t (q i) * ∏ j ∈ P.support.erase i, Polynomial.aeval t (q j) := by
      simp only [Q, map_prod]
      exact (Finset.mul_prod_erase P.support (fun j => Polynomial.aeval t (q j)) hi).symm
    rw [hQ_split]
    have hqi := hq_ne i
    field_simp [hqi]
  -- Pick `i₀ ∈ P.support`; then `r i₀ ≠ 0`:
  have hsupp_nonempty : P.support.Nonempty := Polynomial.support_nonempty.mpr hP_ne
  rcases hsupp_nonempty with ⟨i₀, hi₀⟩
  have hri₀_ne : r i₀ ≠ 0 := by
    intro h0
    have h1 := hr_eval i₀ hi₀
    rw [h0, map_zero] at h1
    have hPi₀ : ((P.coeff i₀ : K) : L) ≠ 0 := by
      intro hc
      exact (Polynomial.mem_support_iff.mp hi₀) (Subtype.ext hc)
    exact mul_ne_zero hQ_ne hPi₀ h1.symm
  -- Build a nonzero polynomial `G ∈ F[T]` vanishing at `t`:
  let N : ℕ := (P.support.sup fun i => (r i).natDegree) + 1
  have hmemF : ∀ j : ℕ, (∑ i ∈ P.support, algebraMap ℂ L ((r i).coeff j) * x ^ i) ∈ F := by
    intro j
    exact F.sum_mem fun i _ =>
      F.mul_mem (F.algebraMap_mem _)
        (Subalgebra.pow_mem F.toSubalgebra (IntermediateField.subset_adjoin ℂ _ rfl) i)
  let cF : ℕ → F := fun j => ⟨∑ i ∈ P.support, algebraMap ℂ L ((r i).coeff j) * x ^ i, hmemF j⟩
  let G : Polynomial F := ∑ j ∈ Finset.range N, Polynomial.C (cF j) * Polynomial.X ^ j
  have hG_eval : Polynomial.aeval t G = 0 := by
    have hsum1 : Polynomial.aeval t G =
        ∑ j ∈ Finset.range N, (cF j : L) * t ^ j := by
      simp only [G, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      rfl
    rw [hsum1]
    have hswap : (∑ j ∈ Finset.range N, (∑ i ∈ P.support, algebraMap ℂ L ((r i).coeff j) * x ^ i) * t ^ j) =
        ∑ i ∈ P.support, (∑ j ∈ Finset.range N, algebraMap ℂ L ((r i).coeff j) * t ^ j) * x ^ i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    change (∑ j ∈ Finset.range N, (∑ i ∈ P.support, algebraMap ℂ L ((r i).coeff j) * x ^ i) * t ^ j) = 0
    rw [hswap]
    have hinner : ∀ i ∈ P.support,
        (∑ j ∈ Finset.range N, algebraMap ℂ L ((r i).coeff j) * t ^ j) = Polynomial.aeval t (r i) := by
      intro i hi
      rw [Polynomial.aeval_eq_sum_range' (n := N) (by
        have hle : (r i).natDegree ≤ P.support.sup fun k => (r k).natDegree :=
          Finset.le_sup (f := fun k => (r k).natDegree) hi
        omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
    calc ∑ i ∈ P.support, (∑ j ∈ Finset.range N, algebraMap ℂ L ((r i).coeff j) * t ^ j) * x ^ i
        = ∑ i ∈ P.support, Polynomial.aeval t (r i) * x ^ i :=
          Finset.sum_congr rfl fun i hi => by rw [hinner i hi]
      _ = ∑ i ∈ P.support, (Polynomial.aeval t Q * ((P.coeff i : K) : L)) * x ^ i :=
          Finset.sum_congr rfl fun i hi => by rw [hr_eval i hi]
      _ = Polynomial.aeval t Q * ∑ i ∈ P.support, ((P.coeff i : K) : L) * x ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = Polynomial.aeval t Q * Polynomial.aeval x P := by
          congr 1
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
          rfl
      _ = 0 := by rw [hP_eval, mul_zero]
  have hG_ne : G ≠ 0 := by
    have hj₀_ex : ∃ j₀ < N, (r i₀).coeff j₀ ≠ 0 := by
      refine ⟨(r i₀).natDegree, ?_, Polynomial.leadingCoeff_ne_zero.mpr hri₀_ne⟩
      have hle : (r i₀).natDegree ≤ P.support.sup fun k => (r k).natDegree :=
        Finset.le_sup (f := fun k => (r k).natDegree) hi₀
      omega
    rcases hj₀_ex with ⟨j₀, hj₀_lt, hj₀_ne⟩
    intro hG0
    have hcoeff0 : G.coeff j₀ = 0 := by rw [hG0, Polynomial.coeff_zero]
    have hG_coeff : G.coeff j₀ = cF j₀ := by
      simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (Finset.range N) j₀ cF]
      simp [Finset.mem_range.mpr hj₀_lt]
    rw [hG_coeff] at hcoeff0
    have hval0 : (cF j₀ : L) = 0 := congrArg Subtype.val hcoeff0
    let hpoly : Polynomial ℂ := ∑ i ∈ P.support, Polynomial.C ((r i).coeff j₀) * Polynomial.X ^ i
    have hh_ne : hpoly ≠ 0 := by
      intro hh0
      have hc0 : hpoly.coeff i₀ = 0 := by rw [hh0, Polynomial.coeff_zero]
      have hhc : hpoly.coeff i₀ = (r i₀).coeff j₀ := by
        simp only [hpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq P.support i₀ (fun i => (r i).coeff j₀)]
        simp [hi₀]
      rw [hhc] at hc0
      exact hj₀_ne hc0
    have hh_eval : Polynomial.aeval x hpoly = 0 := by
      simp only [hpoly, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      exact hval0
    exact hx ⟨hpoly, hh_ne, hh_eval⟩
  -- Hence `t` is algebraic over `F`, so `M = F(t)` is finite over `F`, and `L` is finite over `M`:
  have ht_algF : IsAlgebraic F t := ⟨G, hG_ne, hG_eval⟩
  have ht_intF : IsIntegral F t := isAlgebraic_iff_isIntegral.mp ht_algF
  let M : IntermediateField F L := IntermediateField.adjoin F ({t} : Set L)
  have : Module.Finite F M := IntermediateField.adjoin.finiteDimensional ht_intF
  -- `K ≤ M` as subsets of `L`, so any finite `K`-spanning set of `L` also spans `L` over `M`:
  have hKM : ∀ k : K, (k : L) ∈ M := by
    let M_C : IntermediateField ℂ L :=
      { carrier := (M : Set L)
        mul_mem' := M.mul_mem
        one_mem' := M.one_mem
        add_mem' := M.add_mem
        zero_mem' := M.zero_mem
        algebraMap_mem' := fun c => by
          have hc : algebraMap ℂ L c = algebraMap F L (algebraMap ℂ F c) := rfl
          rw [hc]
          exact M.algebraMap_mem _
        inv_mem' := fun _ hx => M.inv_mem hx }
    have hle : K ≤ M_C := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact IntermediateField.subset_adjoin F ({t} : Set L) rfl
    exact fun k => hle k.2
  have : Module.Finite M L := by
    rcases (Module.finite_def (R := K) (M := L)).mp hfin_t with ⟨s, hs⟩
    rw [Module.finite_def]
    refine ⟨s, ?_⟩
    rw [eq_top_iff]
    intro y _
    have hyK : y ∈ Submodule.span K (s : Set L) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ => z ∈ Submodule.span M (s : Set L))
      (fun z hz => Submodule.subset_span hz) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun k z _ hz => ?_) hyK
    have hsmul : k • z = (⟨(k : L), hKM k⟩ : M) • z := rfl
    rw [hsmul]
    exact Submodule.smul_mem _ _ hz
  exact Module.Finite.trans M L

lemma IsFunctionField1.finrank_pos_of_transcendental {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {L : IntermediateField ℂ Ω} (hL : IsFunctionField1 L)
    {x : L} (hx : Transcendental ℂ x) :
    0 < Module.finrank (IntermediateField.adjoin ℂ ({x} : Set L)) L := by
  have : Module.Finite (IntermediateField.adjoin ℂ ({x} : Set L)) L :=
    hL.finite_over_transcendental hx
  exact Module.finrank_pos

/-! ### Part 2: Valuation, `valAt`, and `ramIdx` rules on `CurveTheory` -/

namespace CurveTheory

variable {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
variable (CT : CurveTheory Ω) {L : IntermediateField ℂ Ω} (hL : IsFunctionField1 L)

lemma ord_one (P : CT.Place L hL) : CT.ord hL P 1 = 0 := by
  have h : (1 : L) = algebraMap ℂ L 1 := (map_one _).symm
  rw [h]
  exact CT.ord_algebraMap hL P one_ne_zero

lemma ord_neg (P : CT.Place L hL) {a : L} (ha : a ≠ 0) :
    CT.ord hL P (-a) = CT.ord hL P a := by
  have h : -a = algebraMap ℂ L (-1) * a := by simp
  rw [h, CT.ord_mul hL P (by simp) ha, CT.ord_algebraMap hL P (by norm_num), zero_add]

lemma ord_inv (P : CT.Place L hL) {a : L} (ha : a ≠ 0) :
    CT.ord hL P a⁻¹ = -CT.ord hL P a := by
  have h := CT.ord_mul hL P ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, CT.ord_one hL P] at h
  omega

lemma ord_div (P : CT.Place L hL) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    CT.ord hL P (a / b) = CT.ord hL P a - CT.ord hL P b := by
  rw [div_eq_mul_inv, CT.ord_mul hL P ha (inv_ne_zero hb), CT.ord_inv hL P hb]
  ring

lemma ord_pow (P : CT.Place L hL) {a : L} (ha : a ≠ 0) :
    ∀ n : ℕ, CT.ord hL P (a ^ n) = (n : ℤ) * CT.ord hL P a
  | 0 => by simp [CT.ord_one hL P]
  | n + 1 => by
      rw [pow_succ, CT.ord_mul hL P (pow_ne_zero n ha) ha, ord_pow P ha n]
      push_cast; ring

lemma ord_add_eq_left (P : CT.Place L hL) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : CT.ord hL P a < CT.ord hL P b) :
    a + b ≠ 0 ∧ CT.ord hL P (a + b) = CT.ord hL P a := by
  have hab : a + b ≠ 0 := by
    intro h0
    have heq : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [heq, CT.ord_neg hL P hb] at hlt
    omega
  refine ⟨hab, ?_⟩
  have hge := CT.ord_add_ge hL P ha hb hab
  have hle : CT.ord hL P (a + b) ≤ CT.ord hL P a := by
    have hback := CT.ord_add_ge hL P hab (neg_ne_zero.mpr hb) (by simpa using ha)
    rw [add_neg_cancel_right, CT.ord_neg hL P hb] at hback
    omega
  omega

lemma ord_add_eq_right (P : CT.Place L hL) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : CT.ord hL P b < CT.ord hL P a) :
    a + b ≠ 0 ∧ CT.ord hL P (a + b) = CT.ord hL P b := by
  rw [add_comm]
  exact CT.ord_add_eq_left hL P hb ha hlt

/-- Filtration `a = 0 ∨ n ≤ ord_P(a)` for smooth ultrametric inequalities. -/
def HasOrdGe (P : CT.Place L hL) (n : ℤ) (a : L) : Prop :=
  a = 0 ∨ n ≤ CT.ord hL P a

lemma hasOrdGe_zero (P : CT.Place L hL) (n : ℤ) : CT.HasOrdGe hL P n 0 :=
  Or.inl rfl

lemma hasOrdGe_add (P : CT.Place L hL) {n : ℤ} {a b : L}
    (ha : CT.HasOrdGe hL P n a) (hb : CT.HasOrdGe hL P n b) :
    CT.HasOrdGe hL P n (a + b) := by
  by_cases ha0 : a = 0
  · simpa [ha0] using hb
  by_cases hb0 : b = 0
  · simpa [hb0] using ha
  by_cases hab0 : a + b = 0
  · exact Or.inl hab0
  right
  have ha' : n ≤ CT.ord hL P a := ha.resolve_left ha0
  have hb' : n ≤ CT.ord hL P b := hb.resolve_left hb0
  exact le_trans (le_min ha' hb') (CT.ord_add_ge hL P ha0 hb0 hab0)

lemma hasOrdGe_mul (P : CT.Place L hL) {n m : ℤ} {a b : L}
    (ha : CT.HasOrdGe hL P n a) (hb : CT.HasOrdGe hL P m b) :
    CT.HasOrdGe hL P (n + m) (a * b) := by
  by_cases ha0 : a = 0
  · exact Or.inl (by simp [ha0])
  by_cases hb0 : b = 0
  · exact Or.inl (by simp [hb0])
  right
  rw [CT.ord_mul hL P ha0 hb0]
  exact add_le_add (ha.resolve_left ha0) (hb.resolve_left hb0)

lemma hasOrdGe_sum {ι : Type*} (P : CT.Place L hL) (n : ℤ) (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, CT.HasOrdGe hL P n (f i)) :
    CT.HasOrdGe hL P n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact CT.hasOrdGe_zero hL P n
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact CT.hasOrdGe_add hL P (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma transcendental_sub_algebraMap_ne_zero {x : L} (hx : Transcendental ℂ x) (c : ℂ) :
    x - algebraMap ℂ L c ≠ 0 := by
  intro h0
  apply hx
  rw [sub_eq_zero.mp h0]
  exact isAlgebraic_algebraMap c

lemma transcendental_ne_zero {x : L} (hx : Transcendental ℂ x) : x ≠ 0 := by
  simpa using transcendental_sub_algebraMap_ne_zero hx 0

lemma ramIdx_pos (P : CT.Place L hL) {x : L} (hx : Transcendental ℂ x) :
    1 ≤ CT.ramIdx hL P x := by
  cases hval : CT.valAt hL P x with
  | none =>
      have hneg : CT.ord hL P x < 0 := (CT.valAt_eq_none_iff hL P hx).mp hval
      have hram := CT.ramIdx_at_none hL P hx hval
      omega
  | some c =>
      have hpos : 0 < CT.ord hL P (x - algebraMap ℂ L c) :=
        (CT.valAt_eq_some_iff hL P c hx).mp hval
      have hram := CT.ramIdx_at_some hL P hx hval
      omega

lemma exists_place_valAt {x : L} (hx : Transcendental ℂ x) (α : Option ℂ) :
    ∃ P : CT.Place L hL, CT.valAt hL P x = α := by
  have hsum := CT.fiber_sum_ramIdx hL hx α
  have hpos : 0 < Module.finrank (IntermediateField.adjoin ℂ ({x} : Set L)) L :=
    hL.finrank_pos_of_transcendental hx
  have hne : (CT.fiber_finite hL hx α).toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    omega
  rcases hne with ⟨P, hP⟩
  exact ⟨P, (CT.fiber_finite hL hx α).mem_toFinset.mp hP⟩

lemma ord_sub_of_valAt_some_ne (P : CT.Place L hL) {x : L} (hx : Transcendental ℂ x)
    {c d : ℂ} (hc : CT.valAt hL P x = some c) (hne : d ≠ c) :
    CT.ord hL P (x - algebraMap ℂ L d) = 0 := by
  have hxc_pos : 0 < CT.ord hL P (x - algebraMap ℂ L c) :=
    (CT.valAt_eq_some_iff hL P c hx).mp hc
  have hcd_ne : c - d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hcd_ord : CT.ord hL P (algebraMap ℂ L (c - d)) = 0 := CT.ord_algebraMap hL P hcd_ne
  have hsplit : x - algebraMap ℂ L d = (x - algebraMap ℂ L c) + algebraMap ℂ L (c - d) := by
    rw [map_sub]; ring
  rw [hsplit]
  have h := CT.ord_add_eq_right hL P
    (transcendental_sub_algebraMap_ne_zero hx c)
    ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hcd_ne)
    (by omega)
  omega

lemma ord_of_valAt_some_ne_zero (P : CT.Place L hL) {x : L} (hx : Transcendental ℂ x)
    {c : ℂ} (hc : CT.valAt hL P x = some c) (hc0 : c ≠ 0) :
    CT.ord hL P x = 0 := by
  simpa using CT.ord_sub_of_valAt_some_ne hL P hx hc hc0.symm

/-! #### Ramification index under `x ↦ x ^ e` (`e ≥ 1`) -/

lemma valAt_and_ramIdx_pow_none (P : CT.Place L hL) {x : L} (hx : Transcendental ℂ x)
    {e : ℕ} (he : 1 ≤ e) (hval : CT.valAt hL P x = none) :
    CT.valAt hL P (x ^ e) = none ∧ CT.ramIdx hL P (x ^ e) = e * CT.ramIdx hL P x := by
  have hxe : Transcendental ℂ (x ^ e) := (transcendental_pow_iff (by omega)).mpr hx
  have hx0 : x ≠ 0 := transcendental_ne_zero hx
  have hneg : CT.ord hL P x < 0 := (CT.valAt_eq_none_iff hL P hx).mp hval
  have hord : CT.ord hL P (x ^ e) = (e : ℤ) * CT.ord hL P x := CT.ord_pow hL P hx0 e
  have hneg_e : CT.ord hL P (x ^ e) < 0 := by nlinarith
  have hval_e : CT.valAt hL P (x ^ e) = none := (CT.valAt_eq_none_iff hL P hxe).mpr hneg_e
  refine ⟨hval_e, ?_⟩
  have hr1 := CT.ramIdx_at_none hL P hx hval
  have hr2 := CT.ramIdx_at_none hL P hxe hval_e
  have hZ : (CT.ramIdx hL P (x ^ e) : ℤ) = (e : ℤ) * (CT.ramIdx hL P x : ℤ) := by
    rw [hr2, hord, hr1]; ring
  exact_mod_cast hZ

lemma valAt_and_ramIdx_pow_zero (P : CT.Place L hL) {x : L} (hx : Transcendental ℂ x)
    {e : ℕ} (he : 1 ≤ e) (hval : CT.valAt hL P x = some 0) :
    CT.valAt hL P (x ^ e) = some 0 ∧ CT.ramIdx hL P (x ^ e) = e * CT.ramIdx hL P x := by
  have hxe : Transcendental ℂ (x ^ e) := (transcendental_pow_iff (by omega)).mpr hx
  have hx0 : x ≠ 0 := transcendental_ne_zero hx
  have hpos : 0 < CT.ord hL P x := by
    simpa using (CT.valAt_eq_some_iff hL P 0 hx).mp hval
  have hord : CT.ord hL P (x ^ e) = (e : ℤ) * CT.ord hL P x := CT.ord_pow hL P hx0 e
  have hpos_e : 0 < CT.ord hL P (x ^ e - algebraMap ℂ L 0) := by
    simp only [map_zero, sub_zero, hord]; nlinarith
  have hval_e : CT.valAt hL P (x ^ e) = some 0 := (CT.valAt_eq_some_iff hL P 0 hxe).mpr hpos_e
  refine ⟨hval_e, ?_⟩
  have hr1 : (CT.ramIdx hL P x : ℤ) = CT.ord hL P x := by
    simpa using CT.ramIdx_at_some hL P hx hval
  have hr2 : (CT.ramIdx hL P (x ^ e) : ℤ) = CT.ord hL P (x ^ e) := by
    simpa using CT.ramIdx_at_some hL P hxe hval_e
  have hZ : (CT.ramIdx hL P (x ^ e) : ℤ) = (e : ℤ) * (CT.ramIdx hL P x : ℤ) := by
    rw [hr2, hord, hr1]
  exact_mod_cast hZ

lemma valAt_and_ramIdx_pow_some_ne_zero (P : CT.Place L hL) {x : L} (hx : Transcendental ℂ x)
    {e : ℕ} (he : 1 ≤ e) {c : ℂ} (hval : CT.valAt hL P x = some c) (hc : c ≠ 0) :
    CT.valAt hL P (x ^ e) = some (c ^ e) ∧ CT.ramIdx hL P (x ^ e) = CT.ramIdx hL P x := by
  have hxe : Transcendental ℂ (x ^ e) := (transcendental_pow_iff (by omega)).mpr hx
  have hx0 : x ≠ 0 := transcendental_ne_zero hx
  have hord_x : CT.ord hL P x = 0 := CT.ord_of_valAt_some_ne_zero hL P hx hval hc
  have hord_xc : 0 < CT.ord hL P (x - algebraMap ℂ L c) :=
    (CT.valAt_eq_some_iff hL P c hx).mp hval
  let S : L := ∑ k ∈ Finset.range e, x ^ k * algebraMap ℂ L (c ^ (e - 1 - k))
  have hfac : x ^ e - algebraMap ℂ L (c ^ e) = (x - algebraMap ℂ L c) * S := by
    rw [map_pow, mul_comm, ← geom_sum₂_mul x (algebraMap ℂ L c) e]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [map_pow]
  -- Write `S = algebraMap ℂ L (e * c^(e-1)) + R` where `HasOrdGe P 1 R`:
  let c₀ : ℂ := (e : ℂ) * c ^ (e - 1)
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hc)
  let R : L := ∑ k ∈ Finset.range e,
    (x ^ k - algebraMap ℂ L (c ^ k)) * algebraMap ℂ L (c ^ (e - 1 - k))
  have hS_split : S = algebraMap ℂ L c₀ + R := by
    have hsum_const : ∑ k ∈ Finset.range e, algebraMap ℂ L (c ^ k) * algebraMap ℂ L (c ^ (e - 1 - k)) =
        algebraMap ℂ L c₀ := by
      have hterm : ∀ k ∈ Finset.range e,
          algebraMap ℂ L (c ^ k) * algebraMap ℂ L (c ^ (e - 1 - k)) = algebraMap ℂ L (c ^ (e - 1)) := by
        intro k hk
        rw [← map_mul, ← pow_add, show k + (e - 1 - k) = e - 1 by
          have := Finset.mem_range.mp hk; omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show c₀ = (e : ℂ) * c ^ (e - 1) from rfl, map_mul, map_natCast]
    calc S = ∑ k ∈ Finset.range e,
          (algebraMap ℂ L (c ^ k) * algebraMap ℂ L (c ^ (e - 1 - k)) +
           (x ^ k - algebraMap ℂ L (c ^ k)) * algebraMap ℂ L (c ^ (e - 1 - k))) := by
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k ∈ Finset.range e, algebraMap ℂ L (c ^ k) * algebraMap ℂ L (c ^ (e - 1 - k))) + R :=
          Finset.sum_add_distrib
      _ = algebraMap ℂ L c₀ + R := by rw [hsum_const]
  have hR_ge1 : CT.HasOrdGe hL P 1 R := by
    apply CT.hasOrdGe_sum hL P 1
    intro k _
    have hpow_ge1 : CT.HasOrdGe hL P 1 (x ^ k - algebraMap ℂ L (c ^ k)) := by
      have hfac_k : x ^ k - algebraMap ℂ L (c ^ k) =
          (x - algebraMap ℂ L c) * ∑ m ∈ Finset.range k, x ^ m * algebraMap ℂ L (c ^ (k - 1 - m)) := by
        rw [map_pow, mul_comm, ← geom_sum₂_mul x (algebraMap ℂ L c) k]
        congr 1
        refine Finset.sum_congr rfl fun m _ => by rw [map_pow]
      rw [hfac_k]
      have h1 : CT.HasOrdGe hL P 1 (x - algebraMap ℂ L c) := Or.inr (by omega)
      have h2 : CT.HasOrdGe hL P 0 (∑ m ∈ Finset.range k, x ^ m * algebraMap ℂ L (c ^ (k - 1 - m))) := by
        apply CT.hasOrdGe_sum hL P 0
        intro m _
        have hm1 : CT.HasOrdGe hL P 0 (x ^ m) := by
          right; rw [CT.ord_pow hL P hx0 m, hord_x, mul_zero]
        have hm2 : CT.HasOrdGe hL P 0 (algebraMap ℂ L (c ^ (k - 1 - m))) := by
          right; rw [CT.ord_algebraMap hL P (pow_ne_zero _ hc)]
        simpa using CT.hasOrdGe_mul hL P hm1 hm2
      simpa using CT.hasOrdGe_mul hL P h1 h2
    have hc_ge0 : CT.HasOrdGe hL P 0 (algebraMap ℂ L (c ^ (e - 1 - k))) := by
      right; rw [CT.ord_algebraMap hL P (pow_ne_zero _ hc)]
    simpa using CT.hasOrdGe_mul hL P hpow_ge1 hc_ge0
  have hS_ne_and_ord : S ≠ 0 ∧ CT.ord hL P S = 0 := by
    rw [hS_split]
    by_cases hR0 : R = 0
    · rw [hR0, add_zero]
      exact ⟨(_root_.map_ne_zero (algebraMap ℂ L)).mpr hc₀_ne, CT.ord_algebraMap hL P hc₀_ne⟩
    · have hR1 : 1 ≤ CT.ord hL P R := hR_ge1.resolve_left hR0
      have hc0_ord : CT.ord hL P (algebraMap ℂ L c₀) = 0 := CT.ord_algebraMap hL P hc₀_ne
      have h := CT.ord_add_eq_left hL P
        ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hc₀_ne) hR0 (by omega)
      exact ⟨h.1, by omega⟩
  have hord_eq : CT.ord hL P (x ^ e - algebraMap ℂ L (c ^ e)) =
      CT.ord hL P (x - algebraMap ℂ L c) := by
    rw [hfac, CT.ord_mul hL P (transcendental_sub_algebraMap_ne_zero hx c) hS_ne_and_ord.1,
      hS_ne_and_ord.2, add_zero]
  have hval_e : CT.valAt hL P (x ^ e) = some (c ^ e) := by
    rw [CT.valAt_eq_some_iff hL P (c ^ e) hxe, hord_eq]
    exact hord_xc
  refine ⟨hval_e, ?_⟩
  have hr1 := CT.ramIdx_at_some hL P hx hval
  have hr2 := CT.ramIdx_at_some hL P hxe hval_e
  have hZ : (CT.ramIdx hL P (x ^ e) : ℤ) = (CT.ramIdx hL P x : ℤ) := by
    rw [hr2, hord_eq, hr1]
  exact_mod_cast hZ

end CurveTheory

/-! #### Action of `DiskAut` on `ℙ¹(ℂ) = Option ℂ` and `ramIdx_evalField` -/

/-- Fractional linear action of `M ∈ Aut(𝔻)` on `ℙ¹(ℂ) = Option ℂ`. -/
def DiskAut.evalP1 (M : DiskAut) : Option ℂ → Option ℂ
  | none =>
      if (M.shift : ℂ) = 0 then none
      else some ((M.rot : ℂ) / conj (M.shift : ℂ))
  | some c =>
      if 1 + conj (M.shift : ℂ) * c = 0 then none
      else some (M.evalC c)

lemma DiskAut.evalP1_none_of_connector (M : DiskAut) (hM : M.IsConnector) :
    M.evalP1 none = some (DiskAut.reflect (M.evalC 0)) := by
  have ha : (M.shift : ℂ) ≠ 0 := by
    intro h0
    exact (DiskAut.isConnector_iff_shift_ne_zero M).mp hM (Complex.UnitDisc.coe_injective h0)
  simp only [DiskAut.evalP1, ha, ↓reduceIte, DiskAut.reflect, DiskAut.evalC_zero, map_mul]
  have hcr : conj (M.rot : ℂ) = (M.rot : ℂ)⁻¹ := (Circle.coe_inv_eq_conj M.rot).symm
  rw [hcr, mul_inv, inv_inv, div_eq_mul_inv]

lemma DiskAut.evalP1_some_of_norm_lt_one (M : DiskAut) (z : Complex.UnitDisc) :
    M.evalP1 (some (z : ℂ)) = some (M.evalDisc z : ℂ) := by
  have hd : 1 + conj (M.shift : ℂ) * (z : ℂ) ≠ 0 :=
    DiskAut.denom_ne_zero_of_norm_le_one M.shift (le_of_lt z.norm_lt_one)
  simp [DiskAut.evalP1, hd]

lemma DiskAut.evalP1_injective (M : DiskAut) : Function.Injective M.evalP1 := by
  have hr : (M.rot : ℂ) ≠ 0 := Circle.coe_ne_zero M.rot
  have hdet : (1 : ℂ) - conj (M.shift : ℂ) * (M.shift : ℂ) ≠ 0 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast (sub_pos.mpr M.shift.normSq_lt_one).ne'
  intro α β h
  cases α with
  | none =>
    cases β with
    | none => rfl
    | some c =>
      simp only [DiskAut.evalP1] at h
      by_cases ha : (M.shift : ℂ) = 0
      · simp only [ha, ↓reduceIte, map_zero, zero_mul, add_zero, one_ne_zero] at h
        exact absurd h (by simp)
      · have hca : conj (M.shift : ℂ) ≠ 0 := (_root_.map_ne_zero conj).mpr ha
        simp only [ha, ↓reduceIte] at h
        by_cases hd : 1 + conj (M.shift : ℂ) * c = 0
        · simp [hd] at h
        · simp only [hd, ↓reduceIte, Option.some.injEq, DiskAut.evalC] at h
          have hcross : (M.rot : ℂ) * (1 + conj (M.shift : ℂ) * c) =
              ((M.rot : ℂ) * (c + (M.shift : ℂ))) * conj (M.shift : ℂ) :=
            (div_eq_div_iff hca hd).mp h
          have h0 : (M.rot : ℂ) * (1 - conj (M.shift : ℂ) * (M.shift : ℂ)) = 0 := by
            linear_combination hcross
          exact absurd h0 (mul_ne_zero hr hdet)
  | some c =>
    cases β with
    | none =>
      simp only [DiskAut.evalP1] at h
      by_cases ha : (M.shift : ℂ) = 0
      · simp only [ha, ↓reduceIte, map_zero, zero_mul, add_zero, one_ne_zero] at h
        exact absurd h (by simp)
      · have hca : conj (M.shift : ℂ) ≠ 0 := (_root_.map_ne_zero conj).mpr ha
        simp only [ha, ↓reduceIte] at h
        by_cases hd : 1 + conj (M.shift : ℂ) * c = 0
        · simp [hd] at h
        · simp only [hd, ↓reduceIte, Option.some.injEq, DiskAut.evalC] at h
          have hcross : ((M.rot : ℂ) * (c + (M.shift : ℂ))) * conj (M.shift : ℂ) =
              (M.rot : ℂ) * (1 + conj (M.shift : ℂ) * c) :=
            (div_eq_div_iff hd hca).mp h
          have h0 : (M.rot : ℂ) * (1 - conj (M.shift : ℂ) * (M.shift : ℂ)) = 0 := by
            linear_combination -hcross
          exact absurd h0 (mul_ne_zero hr hdet)
    | some d =>
      simp only [DiskAut.evalP1] at h
      by_cases hdc : 1 + conj (M.shift : ℂ) * c = 0
      · by_cases hdd : 1 + conj (M.shift : ℂ) * d = 0
        · have hca : conj (M.shift : ℂ) ≠ 0 := by
            intro hc0; rw [hc0, zero_mul, add_zero] at hdc; exact one_ne_zero hdc
          have hcd : conj (M.shift : ℂ) * (c - d) = 0 := by linear_combination hdc - hdd
          have := (mul_eq_zero.mp hcd).resolve_left hca
          exact congrArg some (sub_eq_zero.mp this)
        · simp [hdc, hdd] at h
      · by_cases hdd : 1 + conj (M.shift : ℂ) * d = 0
        · simp [hdc, hdd] at h
        · simp only [hdc, hdd, ↓reduceIte, Option.some.injEq, DiskAut.evalC] at h
          have hcross : (M.rot : ℂ) * (c + (M.shift : ℂ)) * (1 + conj (M.shift : ℂ) * d) =
              (M.rot : ℂ) * (d + (M.shift : ℂ)) * (1 + conj (M.shift : ℂ) * c) :=
            (div_eq_div_iff hdc hdd).mp h
          have h0 : (M.rot : ℂ) * (1 - conj (M.shift : ℂ) * (M.shift : ℂ)) * (c - d) = 0 := by
            linear_combination hcross
          have := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hr hdet)
          exact congrArg some (sub_eq_zero.mp this)

lemma CurveTheory.valAt_and_ramIdx_evalField {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (CT : CurveTheory Ω) {L : IntermediateField ℂ Ω} (hL : IsFunctionField1 L)
    (P : CT.Place L hL) (M : DiskAut) {x : L} (hx : Transcendental ℂ x) :
    CT.valAt hL P (M.evalField x) = M.evalP1 (CT.valAt hL P x) ∧
    CT.ramIdx hL P (M.evalField x) = CT.ramIdx hL P x := by
  have hy : Transcendental ℂ (M.evalField x) := transcendental_evalField M hx
  set a : ℂ := (M.shift : ℂ)
  set r : ℂ := (M.rot : ℂ)
  have hr : r ≠ 0 := Circle.coe_ne_zero M.rot
  have hdet : (1 : ℂ) - conj a * a ≠ 0 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast (sub_pos.mpr M.shift.normSq_lt_one).ne'
  have hden_ne : (1 : L) + algebraMap ℂ L (conj a) * x ≠ 0 := M.denom_evalField_ne_zero hx
  have hnum_ne : algebraMap ℂ L r * (x + algebraMap ℂ L a) ≠ 0 := by
    refine mul_ne_zero ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hr) ?_
    have h := CurveTheory.transcendental_sub_algebraMap_ne_zero hx (-a)
    simpa [map_neg, sub_neg_eq_add] using h
  cases hval : CT.valAt hL P x with
  | none =>
      have hx_neg : CT.ord hL P x < 0 := (CT.valAt_eq_none_iff hL P hx).mp hval
      have hx0 : x ≠ 0 := CurveTheory.transcendental_ne_zero hx
      by_cases ha : a = 0
      · have hy_eq : M.evalField x = algebraMap ℂ L r * x := by
          unfold DiskAut.evalField
          change algebraMap ℂ L r * (x + algebraMap ℂ L a) / (1 + algebraMap ℂ L (conj a) * x) = _
          simp [ha]
        have hord_y : CT.ord hL P (M.evalField x) = CT.ord hL P x := by
          rw [hy_eq, CT.ord_mul hL P ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hr) hx0,
            CT.ord_algebraMap hL P hr, zero_add]
        have hval_y : CT.valAt hL P (M.evalField x) = none :=
          (CT.valAt_eq_none_iff hL P hy).mpr (by omega)
        have hP1 : M.evalP1 none = none := by simp [DiskAut.evalP1, a, ha]
        refine ⟨by rw [hval_y, hP1], ?_⟩
        have hr1 := CT.ramIdx_at_none hL P hx hval
        have hr2 := CT.ramIdx_at_none hL P hy hval_y
        have hZ : (CT.ramIdx hL P (M.evalField x) : ℤ) = (CT.ramIdx hL P x : ℤ) := by omega
        exact_mod_cast hZ
      · have hca : conj a ≠ 0 := (_root_.map_ne_zero conj).mpr ha
        set w : ℂ := r / conj a
        have hsub : M.evalField x - algebraMap ℂ L w =
            algebraMap ℂ L (-(r / conj a) * (1 - conj a * a)) /
              (1 + algebraMap ℂ L (conj a) * x) := by
          unfold DiskAut.evalField
          change algebraMap ℂ L r * (x + algebraMap ℂ L a) / (1 + algebraMap ℂ L (conj a) * x) -
            algebraMap ℂ L w = _
          rw [div_sub' hden_ne]
          congr 1
          have hw_mul : algebraMap ℂ L w * algebraMap ℂ L (conj a) = algebraMap ℂ L r := by
            rw [← map_mul, div_mul_cancel₀ r hca]
          simp only [map_mul, map_neg, map_sub, map_one]
          have h1 : algebraMap ℂ L w = algebraMap ℂ L (r / conj a) := rfl
          rw [← h1]
          linear_combination -(x + algebraMap ℂ L a) * hw_mul
        have hC_ne : -(r / conj a) * (1 - conj a * a) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hr hca)) hdet
        have hord_cax : CT.ord hL P (algebraMap ℂ L (conj a) * x) = CT.ord hL P x := by
          rw [CT.ord_mul hL P ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hca) hx0,
            CT.ord_algebraMap hL P hca, zero_add]
        have hord_den : CT.ord hL P (1 + algebraMap ℂ L (conj a) * x) = CT.ord hL P x := by
          have h := CT.ord_add_eq_right hL P one_ne_zero
            (mul_ne_zero ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hca) hx0)
            (by rw [CT.ord_one hL P, hord_cax]; omega)
          omega
        have hord_sub : CT.ord hL P (M.evalField x - algebraMap ℂ L w) = -CT.ord hL P x := by
          rw [hsub, CT.ord_div hL P ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hC_ne) hden_ne,
            CT.ord_algebraMap hL P hC_ne, hord_den]
          ring
        have hval_y : CT.valAt hL P (M.evalField x) = some w :=
          (CT.valAt_eq_some_iff hL P w hy).mpr (by omega)
        have hP1 : M.evalP1 none = some w := by simp [DiskAut.evalP1, a, r, w, ha]
        refine ⟨by rw [hval_y, hP1], ?_⟩
        have hr1 := CT.ramIdx_at_none hL P hx hval
        have hr2 := CT.ramIdx_at_some hL P hy hval_y
        have hZ : (CT.ramIdx hL P (M.evalField x) : ℤ) = (CT.ramIdx hL P x : ℤ) := by omega
        exact_mod_cast hZ
  | some c =>
      have hxc_pos : 0 < CT.ord hL P (x - algebraMap ℂ L c) :=
        (CT.valAt_eq_some_iff hL P c hx).mp hval
      have hxc_ne : x - algebraMap ℂ L c ≠ 0 := CurveTheory.transcendental_sub_algebraMap_ne_zero hx c
      by_cases hd0 : 1 + conj a * c = 0
      · have hca : conj a ≠ 0 := by
          intro h0; rw [h0, zero_mul, add_zero] at hd0; exact one_ne_zero hd0
        have hD_eq : (1 : L) + algebraMap ℂ L (conj a) * x =
            algebraMap ℂ L (conj a) * (x - algebraMap ℂ L c) := by
          have h1c : (1 : L) = -(algebraMap ℂ L (conj a) * algebraMap ℂ L c) := by
            rw [← map_mul, ← map_neg]
            have : (1 : ℂ) = -(conj a * c) := eq_neg_of_add_eq_zero_left hd0
            rw [← map_one (algebraMap ℂ L), this]
          linear_combination h1c
        have hord_den : CT.ord hL P (1 + algebraMap ℂ L (conj a) * x) =
            CT.ord hL P (x - algebraMap ℂ L c) := by
          rw [hD_eq, CT.ord_mul hL P ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hca) hxc_ne,
            CT.ord_algebraMap hL P hca, zero_add]
        have hca_ne : c + a ≠ 0 := by
          intro h0
          have hc_eq : c = -a := eq_neg_of_add_eq_zero_left h0
          rw [hc_eq, mul_neg, ← sub_eq_add_neg] at hd0
          exact hdet hd0
        have hN_split : algebraMap ℂ L r * (x + algebraMap ℂ L a) =
            algebraMap ℂ L r * ((x - algebraMap ℂ L c) + algebraMap ℂ L (c + a)) := by
          rw [map_add]; ring
        have hord_sum : CT.ord hL P ((x - algebraMap ℂ L c) + algebraMap ℂ L (c + a)) = 0 := by
          have h := CT.ord_add_eq_right hL P hxc_ne
            ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hca_ne)
            (by rw [CT.ord_algebraMap hL P hca_ne]; omega)
          rw [h.2, CT.ord_algebraMap hL P hca_ne]
        have hord_num : CT.ord hL P (algebraMap ℂ L r * (x + algebraMap ℂ L a)) = 0 := by
          have hsum_ne : (x - algebraMap ℂ L c) + algebraMap ℂ L (c + a) ≠ 0 := by
            intro h0
            have := mul_eq_zero_of_right (algebraMap ℂ L r) h0
            rw [← hN_split] at this
            exact hnum_ne this
          rw [hN_split, CT.ord_mul hL P ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hr) hsum_ne,
            CT.ord_algebraMap hL P hr, hord_sum, zero_add]
        have hord_y : CT.ord hL P (M.evalField x) = -CT.ord hL P (x - algebraMap ℂ L c) := by
          change CT.ord hL P (algebraMap ℂ L r * (x + algebraMap ℂ L a) /
            (1 + algebraMap ℂ L (conj a) * x)) = _
          rw [CT.ord_div hL P hnum_ne hden_ne, hord_num, hord_den]
          ring
        have hval_y : CT.valAt hL P (M.evalField x) = none :=
          (CT.valAt_eq_none_iff hL P hy).mpr (by omega)
        have hP1 : M.evalP1 (some c) = none := by simp [DiskAut.evalP1, a, hd0]
        refine ⟨by rw [hval_y, hP1], ?_⟩
        have hr1 := CT.ramIdx_at_some hL P hx hval
        have hr2 := CT.ramIdx_at_none hL P hy hval_y
        have hZ : (CT.ramIdx hL P (M.evalField x) : ℤ) = (CT.ramIdx hL P x : ℤ) := by omega
        exact_mod_cast hZ
      · set d : ℂ := 1 + conj a * c
        set w : ℂ := M.evalC c
        have hdL : algebraMap ℂ L d ≠ 0 := (_root_.map_ne_zero (algebraMap ℂ L)).mpr hd0
        have hsub : M.evalField x - algebraMap ℂ L w =
            (algebraMap ℂ L (r * (1 - conj a * a)) * (x - algebraMap ℂ L c)) /
              ((1 + algebraMap ℂ L (conj a) * x) * algebraMap ℂ L d) := by
          unfold DiskAut.evalField
          change algebraMap ℂ L r * (x + algebraMap ℂ L a) / (1 + algebraMap ℂ L (conj a) * x) -
            algebraMap ℂ L (r * (c + a) / d) = _
          rw [map_div₀, div_sub_div _ _ hden_ne hdL]
          congr 1
          simp only [d, map_add, map_one, map_mul, map_sub]
          ring
        have hord_den : CT.ord hL P (1 + algebraMap ℂ L (conj a) * x) = 0 := by
          have hsplit : (1 : L) + algebraMap ℂ L (conj a) * x =
              algebraMap ℂ L d + algebraMap ℂ L (conj a) * (x - algebraMap ℂ L c) := by
            simp only [d, map_add, map_one, map_mul]; ring
          rw [hsplit]
          by_cases ha : a = 0
          · simp [ha, d, CT.ord_one hL P]
          · have hca : conj a ≠ 0 := (_root_.map_ne_zero conj).mpr ha
            have hord_t : CT.ord hL P (algebraMap ℂ L (conj a) * (x - algebraMap ℂ L c)) =
                CT.ord hL P (x - algebraMap ℂ L c) := by
              rw [CT.ord_mul hL P ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hca) hxc_ne,
                CT.ord_algebraMap hL P hca, zero_add]
            have h := CT.ord_add_eq_left hL P hdL
              (mul_ne_zero ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hca) hxc_ne)
              (by rw [CT.ord_algebraMap hL P hd0, hord_t]; omega)
            rw [h.2, CT.ord_algebraMap hL P hd0]
        have hord_sub : CT.ord hL P (M.evalField x - algebraMap ℂ L w) =
            CT.ord hL P (x - algebraMap ℂ L c) := by
          have hC_ne : r * (1 - conj a * a) ≠ 0 := mul_ne_zero hr hdet
          rw [hsub, CT.ord_div hL P
            (mul_ne_zero ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hC_ne) hxc_ne)
            (mul_ne_zero hden_ne hdL),
            CT.ord_mul hL P ((_root_.map_ne_zero (algebraMap ℂ L)).mpr hC_ne) hxc_ne,
            CT.ord_algebraMap hL P hC_ne, zero_add,
            CT.ord_mul hL P hden_ne hdL, hord_den, CT.ord_algebraMap hL P hd0, add_zero, sub_zero]
        have hval_y : CT.valAt hL P (M.evalField x) = some w :=
          (CT.valAt_eq_some_iff hL P w hy).mpr (by omega)
        have hP1 : M.evalP1 (some c) = some w := by
          unfold DiskAut.evalP1
          have hd0' : ¬ (1 + conj (M.shift : ℂ) * c = 0) := hd0
          simp [hd0', w]
        refine ⟨by rw [hval_y, hP1], ?_⟩
        have hr1 := CT.ramIdx_at_some hL P hx hval
        have hr2 := CT.ramIdx_at_some hL P hy hval_y
        have hZ : (CT.ramIdx hL P (M.evalField x) : ℤ) = (CT.ramIdx hL P x : ℤ) := by omega
        exact_mod_cast hZ

/-! ### Part 3: Rational-field consequence of `CurveTheory` (`genus = 0`) -/

/-- If `L = ℂ(x)` is a rational function field (`Transcendental ℂ x`), then `CT.genus L hL = 0`. -/
theorem rational_field_genus_zero {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (CT : CurveTheory Ω) (L : IntermediateField ℂ Ω) (hL : IsFunctionField1 L)
    (x : L) (hx : Transcendental ℂ x)
    (hEq : IntermediateField.adjoin ℂ ({(x : Ω)} : Set Ω) = L) :
    CT.genus L hL = 0 := by
  -- Show `IntermediateField.adjoin ℂ ({x} : Set L) = ⊤`:
  let F : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({x} : Set L)
  have hF_top : F = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hyΩ : (y : Ω) ∈ IntermediateField.adjoin ℂ ({(x : Ω)} : Set Ω) := hEq.symm ▸ y.2
    let S : IntermediateField ℂ Ω :=
      { carrier := { z : Ω | ∃ w : F, ((w : L) : Ω) = z }
        mul_mem' := by rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ * w₂, rfl⟩
        one_mem' := ⟨1, rfl⟩
        add_mem' := by rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, rfl⟩
        zero_mem' := ⟨0, rfl⟩
        algebraMap_mem' := fun c => ⟨algebraMap ℂ F c, rfl⟩
        inv_mem' := by rintro _ ⟨w, rfl⟩; exact ⟨w⁻¹, rfl⟩ }
    have hle : IntermediateField.adjoin ℂ ({(x : Ω)} : Set Ω) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact ⟨⟨x, IntermediateField.subset_adjoin ℂ ({x} : Set L) rfl⟩, rfl⟩
    rcases hle hyΩ with ⟨w, hw⟩
    have hwy : (w : L) = y := Subtype.ext hw
    exact hwy ▸ w.2
  have hfin1 : Module.finrank F L = 1 := by
    let e : F ≃ₗ[F] L :=
      { toFun := fun a => (a : L)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨y, hF_top.symm ▸ IntermediateField.mem_top⟩
        left_inv := fun a => Subtype.ext rfl
        right_inv := fun _ => rfl }
    rw [← LinearEquiv.finrank_eq e]
    exact Module.finrank_self F
  -- Every place has `ramIdx = 1` over `x`:
  have hram1 : ∀ P : CT.Place L hL, CT.ramIdx hL P x = 1 := by
    intro P
    have hge := CT.ramIdx_pos hL P hx
    have hsum := CT.fiber_sum_ramIdx hL hx (CT.valAt hL P x)
    rw [hfin1] at hsum
    have hmem : P ∈ (CT.fiber_finite hL hx (CT.valAt hL P x)).toFinset :=
      (CT.fiber_finite hL hx (CT.valAt hL P x)).mem_toFinset.mpr rfl
    have hle : CT.ramIdx hL P x ≤ ∑ Q ∈ (CT.fiber_finite hL hx (CT.valAt hL P x)).toFinset,
        CT.ramIdx hL Q x :=
      Finset.single_le_sum (f := fun Q => CT.ramIdx hL Q x) (fun _ _ => Nat.zero_le _) hmem
    omega
  -- Therefore the ramification support is empty and Riemann–Hurwitz gives `g = 0`:
  have hemp : (CT.ramSupport_finite hL hx).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    have hgt : 1 < CT.ramIdx hL P x := (CT.ramSupport_finite hL hx).mem_toFinset.mp hP
    have := hram1 P
    omega
  have hrh := CT.riemann_hurwitz hL hx
  rw [hfin1, hemp, Finset.sum_empty] at hrh
  omega

/-! ### Part 4: Genus-one branch-locus predicate, peak lemma, and descent step -/

/-- The genus-one endpoint branch-locus property from Lemma 3.3: `b ∈ 𝔻 \ {0}` and `x`
ramifies to exact order `2` over `{b, -b, b*, -b*}` and is unramified elsewhere. -/
def HasGenusOneBranchSet {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (CT : CurveTheory Ω) {L : IntermediateField ℂ Ω} (hL : IsFunctionField1 L)
    (x : L) (b : Complex.UnitDisc) : Prop :=
  b ≠ 0 ∧
  ∀ P : CT.Place L hL,
    (CT.ramIdx hL P x = 2 ↔
      CT.valAt hL P x = some (b : ℂ) ∨ CT.valAt hL P x = some (-(b : ℂ)) ∨
      CT.valAt hL P x = some (DiskAut.reflect (b : ℂ)) ∨
      CT.valAt hL P x = some (-DiskAut.reflect (b : ℂ))) ∧
    (CT.ramIdx hL P x = 1 ∨ CT.ramIdx hL P x = 2)

/-- `A` distinct `A`-th roots of unity in `ℂ`. -/
private lemma circle_roots_injective {A : ℕ} (hA : 0 < A) :
    Function.Injective (fun k : Fin A =>
      ((Circle.exp (2 * Real.pi * (k.1 : ℝ) / (A : ℝ)) : Circle) : ℂ)) := by
  intro k₁ k₂ h
  simp only [Circle.coe_exp] at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨m, hm⟩
  have hR : 2 * Real.pi * (k₁.1 : ℝ) / (A : ℝ) =
      2 * Real.pi * (k₂.1 : ℝ) / (A : ℝ) + m * (2 * Real.pi) := by
    have hmul : ((2 * Real.pi * (k₁.1 : ℝ) / (A : ℝ) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (k₂.1 : ℝ) / (A : ℝ) + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simpa [add_mul, mul_assoc] using hm
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hAR : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : (k₁.1 : ℝ) - (k₂.1 : ℝ) = (m : ℝ) * (A : ℝ) := by
    have h1 : (2 * Real.pi) * (((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (A : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
      have : 2 * Real.pi * (k₁.1 : ℝ) / (A : ℝ) - 2 * Real.pi * (k₂.1 : ℝ) / (A : ℝ) =
          (2 * Real.pi) * (((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (A : ℝ)) := by ring
      linarith
    exact (div_eq_iff hAR).mp (mul_left_cancel₀ h2pi h1)
  have hdiffZ : (k₁.1 : ℤ) - (k₂.1 : ℤ) = m * (A : ℤ) := by exact_mod_cast hdiff
  have hm0 : m = 0 := by nlinarith [k₁.2, k₂.2]
  rw [hm0, zero_mul] at hdiffZ
  exact Fin.ext (by omega)

private lemma circle_root_pow_eq_one {A : ℕ} (hA : 0 < A) (k : Fin A) :
    ((Circle.exp (2 * Real.pi * (k.1 : ℝ) / (A : ℝ)) : Circle) : ℂ) ^ A = 1 := by
  rw [Circle.coe_exp, ← Complex.exp_nat_mul]
  have hAR : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR : (A : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (A : ℝ)) = (k.1 : ℝ) * (2 * Real.pi) := by
    field_simp [hAR]
  have hmul : (A : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (A : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
    calc (A : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (A : ℝ) : ℝ) : ℂ) * Complex.I)
        = (((A : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (A : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
      _ = (((k.1 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hR]
      _ = (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [hmul, Complex.exp_nat_mul_two_pi_mul_I]

/-- Peak-curve Riemann–Hurwitz bound: for `V^B = M(U^A)` with `A, B ≥ 2` and connector `M`,
`1 ≤ CT.genus L hL`; and if `CT.genus L hL = 1`, then `A = 2`, `B = 2`, and `U` has a
genus-one branch set `{b, -b, b*, -b*}` (`b ∈ 𝔻 \ {0}`). -/
private lemma peak_genus_and_branch_set {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (CT : CurveTheory Ω) {L : IntermediateField ℂ Ω} (hL : IsFunctionField1 L)
    (A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (M : DiskAut) (hM : M.IsConnector)
    (U V : L) (hU : Transcendental ℂ U)
    (hVB : V ^ B = M.evalField (U ^ A)) :
    1 ≤ CT.genus L hL ∧
    (CT.genus L hL = 1 →
      A = 2 ∧ B = 2 ∧ ∃ b : Complex.UnitDisc, HasGenusOneBranchSet CT hL U b) := by
  classical
  have hUA : Transcendental ℂ (U ^ A) := (transcendental_pow_iff (by omega)).mpr hU
  have hV : Transcendental ℂ V :=
    (transcendental_pow_iff (by omega)).mp (hVB ▸ transcendental_evalField M hUA)
  set a : ℂ := (M.shift : ℂ)
  have ha_ne : a ≠ 0 := by
    intro h0
    exact (DiskAut.isConnector_iff_shift_ne_zero M).mp hM (Complex.UnitDisc.coe_injective h0)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have ha_lt : ‖a‖ < 1 := M.shift.norm_lt_one
  -- Pick one `A`-th root `α₀` of `-a`:
  have hdeg_XA : (Polynomial.X ^ A + Polynomial.C a).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_add_C (by omega : 0 < A)]
    exact_mod_cast (by omega : A ≠ 0)
  obtain ⟨α₀, hα₀_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ A + Polynomial.C a) hdeg_XA
  have hα₀_pow : α₀ ^ A = -a := by
    have h := Polynomial.IsRoot.def.mp hα₀_root
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have hα₀_norm_pow : ‖α₀‖ ^ A = ‖a‖ := by
    rw [← norm_pow, hα₀_pow, norm_neg]
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : A ≠ 0)] at hα₀_pow
    exact ha_ne (by linear_combination hα₀_pow)
  have hα₀_pos : 0 < ‖α₀‖ := norm_pos_iff.mpr hα₀_ne
  have hα₀_lt : ‖α₀‖ < 1 := by
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ ‖α₀‖ ^ A := one_le_pow₀ hge
    linarith
  let b₀ : Complex.UnitDisc := Complex.UnitDisc.mk α₀ hα₀_lt
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0; exact hα₀_ne (congrArg Complex.UnitDisc.coe h0)
  let α₀s : ℂ := DiskAut.reflect α₀
  have hα₀s_norm : ‖α₀s‖ = ‖α₀‖⁻¹ := by
    simp [α₀s, DiskAut.reflect, norm_inv]
  have hα₀s_gt : 1 < ‖α₀s‖ := by
    rw [hα₀s_norm, one_lt_inv₀ hα₀_pos]; exact hα₀_lt
  have hα₀s_ne : α₀s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hα₀s_gt; linarith
  have hα₀s_pow : α₀s ^ A = -(conj a)⁻¹ := by
    simp only [α₀s, DiskAut.reflect, inv_pow, ← map_pow, hα₀_pow, map_neg, inv_neg]
  -- Build the `2 * A` distinct critical values `S = S₁ ∪ S₂`:
  let ζ : Fin A → ℂ := fun k => ((Circle.exp (2 * Real.pi * (k.1 : ℝ) / (A : ℝ)) : Circle) : ℂ)
  let S₁ : Finset ℂ := Finset.univ.image (fun k : Fin A => ζ k * α₀)
  let S₂ : Finset ℂ := Finset.univ.image (fun k : Fin A => ζ k * α₀s)
  have hS₁_card : S₁.card = A := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h =>
      circle_roots_injective (by omega) (mul_right_cancel₀ hα₀_ne h)), Finset.card_fin]
  have hS₂_card : S₂.card = A := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h =>
      circle_roots_injective (by omega) (mul_right_cancel₀ hα₀s_ne h)), Finset.card_fin]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases Finset.mem_image.mp hc₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨k₂, _, hk₂⟩
    have hn1 : ‖ζ k₁ * α₀‖ < 1 := by
      rw [norm_mul, Circle.norm_coe, one_mul]; exact hα₀_lt
    have hn2 : 1 < ‖ζ k₂ * α₀s‖ := by
      rw [norm_mul, Circle.norm_coe, one_mul]; exact hα₀s_gt
    rw [hk₂] at hn2
    linarith
  let S : Finset ℂ := S₁ ∪ S₂
  have hS_card : S.card = 2 * A := by
    rw [Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card]; omega
  -- Every `P` over `c ∈ S` has `B ∣ ramIdx P U` and `B ≤ ramIdx P U`:
  have hS_ram : ∀ c ∈ S, ∀ P : CT.Place L hL, CT.valAt hL P U = some c →
      B ≤ CT.ramIdx hL P U := by
    intro c hc P hPU
    have hc_cases : (c ≠ 0 ∧ c ^ A = -a) ∨ (c ≠ 0 ∧ c ^ A = -(conj a)⁻¹) := by
      rcases Finset.mem_union.mp hc with hc₁ | hc₂
      · left
        rcases Finset.mem_image.mp hc₁ with ⟨k, _, rfl⟩
        refine ⟨mul_ne_zero (Circle.coe_ne_zero _) hα₀_ne, ?_⟩
        rw [mul_pow, circle_root_pow_eq_one (by omega) k, one_mul, hα₀_pow]
      · right
        rcases Finset.mem_image.mp hc₂ with ⟨k, _, rfl⟩
        refine ⟨mul_ne_zero (Circle.coe_ne_zero _) hα₀s_ne, ?_⟩
        rw [mul_pow, circle_root_pow_eq_one (by omega) k, one_mul, hα₀s_pow]
    have hc_ne : c ≠ 0 := hc_cases.elim And.left And.left
    have hpow := CT.valAt_and_ramIdx_pow_some_ne_zero hL P hU (by omega : 1 ≤ A) hPU hc_ne
    have hev := CT.valAt_and_ramIdx_evalField hL P M hUA
    rw [← hVB] at hev
    have hVB_val : CT.valAt hL P (V ^ B) = some 0 ∨ CT.valAt hL P (V ^ B) = none := by
      rw [hev.1, hpow.1]
      rcases hc_cases with ⟨_, hca⟩ | ⟨_, hca⟩
      · left
        have hd : 1 + conj (M.shift : ℂ) * (-a) ≠ 0 := by
          change 1 + conj a * (-a) ≠ 0
          rw [mul_neg, ← sub_eq_add_neg, ← Complex.normSq_eq_conj_mul_self]
          exact_mod_cast (sub_pos.mpr M.shift.normSq_lt_one).ne'
        rw [hca]
        simp only [DiskAut.evalP1, hd, ↓reduceIte, DiskAut.evalC]
        change some ((M.rot : ℂ) * (-a + a) / (1 + conj a * (-a))) = some 0
        simp
      · right
        have hca_ne : conj a ≠ 0 := (_root_.map_ne_zero conj).mpr ha_ne
        have hd : 1 + conj (M.shift : ℂ) * (-(conj a)⁻¹) = 0 := by
          change 1 + conj a * (-(conj a)⁻¹) = 0
          rw [mul_neg, mul_inv_cancel₀ hca_ne, add_neg_cancel]
        rw [hca]
        simp only [DiskAut.evalP1, hd, ↓reduceIte]
    have hVB_ram : CT.ramIdx hL P (V ^ B) = B * CT.ramIdx hL P V := by
      cases hPV : CT.valAt hL P V with
      | none => exact (CT.valAt_and_ramIdx_pow_none hL P hV (e := B) (by omega) hPV).2
      | some v =>
          by_cases hv0 : v = 0
          · subst hv0
            exact (CT.valAt_and_ramIdx_pow_zero hL P hV (e := B) (by omega) hPV).2
          · have h1 := (CT.valAt_and_ramIdx_pow_some_ne_zero hL P hV (e := B) (by omega) hPV hv0).1
            rcases hVB_val with h0 | hn
            · rw [h0] at h1
              exact absurd (Option.some.inj h1).symm (pow_ne_zero B hv0)
            · rw [hn] at h1
              exact absurd h1 (by simp)
    have hram_eq : CT.ramIdx hL P U = B * CT.ramIdx hL P V := by
      rw [← hpow.2, ← hev.2, hVB_ram]
    have hposV := CT.ramIdx_pos hL P hV
    nlinarith
  -- Apply Riemann–Hurwitz to `U`:
  let D : ℕ := Module.finrank (IntermediateField.adjoin ℂ ({U} : Set L)) L
  have hD_pos : 0 < D := hL.finrank_pos_of_transcendental hU
  let R : Finset (CT.Place L hL) := (CT.ramSupport_finite hL hU).toFinset
  let F_fib : ℂ → Finset (CT.Place L hL) := fun c => (CT.fiber_finite hL hU (some c)).toFinset
  let F_S : Finset (CT.Place L hL) := S.biUnion F_fib
  have hF_disj : Set.PairwiseDisjoint (S : Set ℂ) F_fib := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP₁ hP₂
    have h1 : CT.valAt hL P U = some c₁ := (CT.fiber_finite hL hU (some c₁)).mem_toFinset.mp hP₁
    have h2 : CT.valAt hL P U = some c₂ := (CT.fiber_finite hL hU (some c₂)).mem_toFinset.mp hP₂
    exact hne (Option.some.inj (h1.symm.trans h2))
  have hFS_sub : F_S ⊆ R := by
    intro P hP
    rcases Finset.mem_biUnion.mp hP with ⟨c, hc, hPc⟩
    have hPU : CT.valAt hL P U = some c := (CT.fiber_finite hL hU (some c)).mem_toFinset.mp hPc
    have hge := hS_ram c hc P hPU
    exact (CT.ramSupport_finite hL hU).mem_toFinset.mpr (by omega : 1 < CT.ramIdx hL P U)
  have hsplit_R :
      ∑ P ∈ R, ((CT.ramIdx hL P U : ℤ) - 1) =
        ∑ P ∈ F_S, ((CT.ramIdx hL P U : ℤ) - 1) +
        ∑ P ∈ R \ F_S, ((CT.ramIdx hL P U : ℤ) - 1) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFS_sub]
  have hrest_nonneg : 0 ≤ ∑ P ∈ R \ F_S, ((CT.ramIdx hL P U : ℤ) - 1) := by
    refine Finset.sum_nonneg fun P hP => ?_
    have hgt : 1 < CT.ramIdx hL P U :=
      (CT.ramSupport_finite hL hU).mem_toFinset.mp (Finset.mem_sdiff.mp hP).1
    omega
  have hFS_bound :
      (2 * A : ℤ) * ((B : ℤ) - 1) * (D : ℤ) ≤
        (B : ℤ) * ∑ P ∈ F_S, ((CT.ramIdx hL P U : ℤ) - 1) := by
    rw [Finset.mul_sum, Finset.sum_biUnion hF_disj]
    have hstep : ∀ c ∈ S,
        ((B : ℤ) - 1) * (D : ℤ) ≤
          ∑ P ∈ F_fib c, (B : ℤ) * ((CT.ramIdx hL P U : ℤ) - 1) := by
      intro c hc
      have hfib_D : ∑ P ∈ F_fib c, (CT.ramIdx hL P U : ℤ) = (D : ℤ) := by
        exact_mod_cast CT.fiber_sum_ramIdx hL hU (some c)
      rw [← hfib_D, Finset.mul_sum]
      refine Finset.sum_le_sum fun P hP => ?_
      have hPU : CT.valAt hL P U = some c := (CT.fiber_finite hL hU (some c)).mem_toFinset.mp hP
      have hge : B ≤ CT.ramIdx hL P U := hS_ram c hc P hPU
      have hgeZ : (B : ℤ) ≤ (CT.ramIdx hL P U : ℤ) := by exact_mod_cast hge
      nlinarith
    calc (2 * A : ℤ) * ((B : ℤ) - 1) * (D : ℤ)
        = ∑ _c ∈ S, ((B : ℤ) - 1) * (D : ℤ) := by
          rw [Finset.sum_const, hS_card, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ c ∈ S, ∑ P ∈ F_fib c, (B : ℤ) * ((CT.ramIdx hL P U : ℤ) - 1) :=
          Finset.sum_le_sum hstep
  have hrh := CT.riemann_hurwitz hL hU
  have hB_rh :
      (B : ℤ) * (2 * (CT.genus L hL : ℤ) - 2) =
        -2 * (B : ℤ) * (D : ℤ) +
        (B : ℤ) * ∑ P ∈ F_S, ((CT.ramIdx hL P U : ℤ) - 1) +
        (B : ℤ) * ∑ P ∈ R \ F_S, ((CT.ramIdx hL P U : ℤ) - 1) := by
    have h1 := congrArg (fun z : ℤ => (B : ℤ) * z) hrh
    change (B : ℤ) * (2 * (CT.genus L hL : ℤ) - 2) =
      (B : ℤ) * (-2 * (D : ℤ) + ∑ P ∈ R, ((CT.ramIdx hL P U : ℤ) - 1)) at h1
    rw [hsplit_R] at h1
    linear_combination h1
  have hab_nonneg : (0 : ℤ) ≤ 2 * (((A : ℤ) - 1) * ((B : ℤ) - 1) - 1) * (D : ℤ) := by
    have h1 : (1 : ℤ) ≤ (A : ℤ) - 1 := by omega
    have h2 : (1 : ℤ) ≤ (B : ℤ) - 1 := by omega
    have hprod : (1 : ℤ) ≤ ((A : ℤ) - 1) * ((B : ℤ) - 1) := by nlinarith
    have hDZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
    nlinarith
  have hB_ge : (B : ℤ) * (2 * (CT.genus L hL : ℤ) - 2) ≥
      2 * (((A : ℤ) - 1) * ((B : ℤ) - 1) - 1) * (D : ℤ) := by
    have hB_rest : 0 ≤ (B : ℤ) * ∑ P ∈ R \ F_S, ((CT.ramIdx hL P U : ℤ) - 1) :=
      mul_nonneg (by omega) hrest_nonneg
    linarith
  have hg1 : 1 ≤ CT.genus L hL := by
    have hposB : (0 : ℤ) < (B : ℤ) := by omega
    have h2g : (0 : ℤ) ≤ 2 * (CT.genus L hL : ℤ) - 2 := by nlinarith
    omega
  refine ⟨hg1, ?_⟩
  intro hg_eq
  have hB_zero : (B : ℤ) * (2 * (CT.genus L hL : ℤ) - 2) = 0 := by
    rw [hg_eq]; norm_num
  -- 1. Force `A = 2` and `B = 2`:
  have hab_zero : (((A : ℤ) - 1) * ((B : ℤ) - 1) - 1) = 0 := by
    have hDZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
    nlinarith
  have hAB : A = 2 ∧ B = 2 := by
    have h1Z : ((A - 1 : ℕ) : ℤ) * ((B - 1 : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; linarith
    have h1 : (A - 1) * (B - 1) = 1 := by exact_mod_cast h1Z
    rcases mul_eq_one.mp h1 with ⟨hA1, hB1⟩
    omega
  -- 2. Force `R \ F_S = ∅`:
  have hrest_zero : ∑ P ∈ R \ F_S, ((CT.ramIdx hL P U : ℤ) - 1) = 0 := by
    have hB_rest_ge : 0 ≤ (B : ℤ) * ∑ P ∈ R \ F_S, ((CT.ramIdx hL P U : ℤ) - 1) :=
      mul_nonneg (by omega) hrest_nonneg
    have hB_rest_zero : (B : ℤ) * ∑ P ∈ R \ F_S, ((CT.ramIdx hL P U : ℤ) - 1) = 0 := by
      have hdiff_eq : (2 * A : ℤ) * ((B : ℤ) - 1) * (D : ℤ) - 2 * (B : ℤ) * (D : ℤ) = 0 := by
        have : (2 * A : ℤ) * ((B : ℤ) - 1) * (D : ℤ) - 2 * (B : ℤ) * (D : ℤ) =
            2 * (((A : ℤ) - 1) * ((B : ℤ) - 1) - 1) * (D : ℤ) := by ring
        rw [this, hab_zero, mul_zero, zero_mul]
      linarith
    exact (mul_eq_zero.mp hB_rest_zero).resolve_left (by omega)
  have hR_eq_FS : R \ F_S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    have hterm : ((CT.ramIdx hL P U : ℤ) - 1) = 0 := by
      have hle : ((CT.ramIdx hL P U : ℤ) - 1) ≤ ∑ Q ∈ R \ F_S, ((CT.ramIdx hL Q U : ℤ) - 1) :=
        Finset.single_le_sum (f := fun Q => ((CT.ramIdx hL Q U : ℤ) - 1))
          (fun Q hQ => by
            have hgt : 1 < CT.ramIdx hL Q U :=
              (CT.ramSupport_finite hL hU).mem_toFinset.mp (Finset.mem_sdiff.mp hQ).1
            omega) hP
      have hgt : 1 < CT.ramIdx hL P U :=
        (CT.ramSupport_finite hL hU).mem_toFinset.mp (Finset.mem_sdiff.mp hP).1
      omega
    have hgt : 1 < CT.ramIdx hL P U :=
      (CT.ramSupport_finite hL hU).mem_toFinset.mp (Finset.mem_sdiff.mp hP).1
    omega
  -- 3. Force `ramIdx hL P U = 2` on every `P ∈ F_S`:
  have hFS_eq : (B : ℤ) * ∑ P ∈ F_S, ((CT.ramIdx hL P U : ℤ) - 1) =
      (2 * A : ℤ) * ((B : ℤ) - 1) * (D : ℤ) := by
    rw [hrest_zero, mul_zero, add_zero] at hB_rh
    linarith
  have hFS_all_eq : ∀ c ∈ S, ∀ P ∈ F_fib c, CT.ramIdx hL P U = B := by
    -- Rewrite `hFS_eq` as a sum of nonnegative discrepancies `(ramIdx P U - B)`:
    have hdiff_sum : ∑ c ∈ S, ∑ P ∈ F_fib c, ((CT.ramIdx hL P U : ℤ) - (B : ℤ)) = 0 := by
      have h1 : ∑ c ∈ S, ∑ P ∈ F_fib c, (B : ℤ) * ((CT.ramIdx hL P U : ℤ) - 1) =
          (2 * A : ℤ) * ((B : ℤ) - 1) * (D : ℤ) := by
        rw [← Finset.sum_biUnion hF_disj, ← Finset.mul_sum]; exact hFS_eq
      have h2 : ∑ c ∈ S, ∑ P ∈ F_fib c, ((B : ℤ) - 1) * (CT.ramIdx hL P U : ℤ) =
          (2 * A : ℤ) * ((B : ℤ) - 1) * (D : ℤ) := by
        calc ∑ c ∈ S, ∑ P ∈ F_fib c, ((B : ℤ) - 1) * (CT.ramIdx hL P U : ℤ)
            = ∑ c ∈ S, ((B : ℤ) - 1) * ∑ P ∈ F_fib c, (CT.ramIdx hL P U : ℤ) :=
              Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ _c ∈ S, ((B : ℤ) - 1) * (D : ℤ) :=
              Finset.sum_congr rfl fun c _ => by
                have hfib_D : ∑ P ∈ F_fib c, (CT.ramIdx hL P U : ℤ) = (D : ℤ) := by
                  exact_mod_cast CT.fiber_sum_ramIdx hL hU (some c)
                rw [hfib_D]
          _ = (2 * A : ℤ) * ((B : ℤ) - 1) * (D : ℤ) := by
              rw [Finset.sum_const, hS_card, nsmul_eq_mul]; push_cast; ring
      have hterm : ∀ P : CT.Place L hL,
          (B : ℤ) * ((CT.ramIdx hL P U : ℤ) - 1) - ((B : ℤ) - 1) * (CT.ramIdx hL P U : ℤ) =
            (CT.ramIdx hL P U : ℤ) - (B : ℤ) := fun _ => by ring
      calc ∑ c ∈ S, ∑ P ∈ F_fib c, ((CT.ramIdx hL P U : ℤ) - (B : ℤ))
          = ∑ c ∈ S, ∑ P ∈ F_fib c,
              ((B : ℤ) * ((CT.ramIdx hL P U : ℤ) - 1) - ((B : ℤ) - 1) * (CT.ramIdx hL P U : ℤ)) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun P _ => (hterm P).symm
        _ = (∑ c ∈ S, ∑ P ∈ F_fib c, (B : ℤ) * ((CT.ramIdx hL P U : ℤ) - 1)) -
            (∑ c ∈ S, ∑ P ∈ F_fib c, ((B : ℤ) - 1) * (CT.ramIdx hL P U : ℤ)) := by
            simp_rw [Finset.sum_sub_distrib]
        _ = 0 := by rw [h1, h2, sub_self]
    intro c hc P hP
    have hnonneg_c : ∀ c' ∈ S, 0 ≤ ∑ Q ∈ F_fib c', ((CT.ramIdx hL Q U : ℤ) - (B : ℤ)) := by
      intro c' hc'
      refine Finset.sum_nonneg fun Q hQ => ?_
      have hge := hS_ram c' hc' Q ((CT.fiber_finite hL hU (some c')).mem_toFinset.mp hQ)
      omega
    have hc_zero : ∑ Q ∈ F_fib c, ((CT.ramIdx hL Q U : ℤ) - (B : ℤ)) = 0 := by
      have hle := Finset.single_le_sum hnonneg_c hc
      have hge := hnonneg_c c hc
      omega
    have hnonneg_Q : ∀ Q ∈ F_fib c, 0 ≤ ((CT.ramIdx hL Q U : ℤ) - (B : ℤ)) := by
      intro Q hQ
      have hge := hS_ram c hc Q ((CT.fiber_finite hL hU (some c)).mem_toFinset.mp hQ)
      omega
    have hP_zero : ((CT.ramIdx hL P U : ℤ) - (B : ℤ)) = 0 := by
      have hle := Finset.single_le_sum hnonneg_Q hP
      have hge := hnonneg_Q P hP
      omega
    omega
  -- 4. Identify `S` with `{b₀, -b₀, reflect b₀, -reflect b₀}` when `A = 2`:
  refine ⟨hAB.1, hAB.2, b₀, hb₀_ne, ?_⟩
  have hS_iff : ∀ c : ℂ, c ∈ S ↔
      c = (b₀ : ℂ) ∨ c = -(b₀ : ℂ) ∨ c = DiskAut.reflect (b₀ : ℂ) ∨ c = -DiskAut.reflect (b₀ : ℂ) := by
    have hA2 : A = 2 := hAB.1
    -- Any element of `S` satisfies `c^2 = α₀^2` or `c^2 = α₀s^2`; conversely all 4 lie in `S`:
    have hsub_4 : ∀ c ∈ S,
        c = α₀ ∨ c = -α₀ ∨ c = α₀s ∨ c = -α₀s := by
      intro c hc
      rcases Finset.mem_union.mp hc with hc₁ | hc₂
      · rcases Finset.mem_image.mp hc₁ with ⟨k, _, rfl⟩
        have hsq : (ζ k * α₀) ^ 2 = α₀ ^ 2 := by
          rw [← hA2, mul_pow, circle_root_pow_eq_one (by omega) k, one_mul]
        have hfac : (ζ k * α₀ - α₀) * (ζ k * α₀ + α₀) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
      · rcases Finset.mem_image.mp hc₂ with ⟨k, _, rfl⟩
        have hsq : (ζ k * α₀s) ^ 2 = α₀s ^ 2 := by
          rw [← hA2, mul_pow, circle_root_pow_eq_one (by omega) k, one_mul]
        have hfac : (ζ k * α₀s - α₀s) * (ζ k * α₀s + α₀s) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h1)))
        · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2)))
    -- The 4 elements `α₀, -α₀, α₀s, -α₀s` are pairwise distinct and `S.card = 4`:
    let T4 : Finset ℂ := {α₀, -α₀, α₀s, -α₀s}
    have hT4_card : T4.card = 4 := by
      have h1 : α₀ ≠ -α₀ := by
        intro h; exact hα₀_ne (by linear_combination (1 / 2 : ℂ) * h)
      have h2 : α₀ ≠ α₀s := by intro h; rw [h] at hα₀_lt; linarith
      have h3 : α₀ ≠ -α₀s := by intro h; rw [h, norm_neg] at hα₀_lt; linarith
      have h4 : -α₀ ≠ α₀s := by
        intro h; have := congrArg norm h; rw [norm_neg] at this; linarith
      have h5 : -α₀ ≠ -α₀s := by
        intro h; have := congrArg norm h; rw [norm_neg, norm_neg] at this; linarith
      have h6 : α₀s ≠ -α₀s := by
        intro h; exact hα₀s_ne (by linear_combination (1 / 2 : ℂ) * h)
      simp [T4, h1, h2, h3, h4, h5, h6]
    have hS_sub_T4 : S ⊆ T4 := by
      intro c hc
      rcases hsub_4 c hc with rfl | rfl | rfl | rfl <;> simp [T4]
    have hS_eq_T4 : S = T4 :=
      Finset.eq_of_subset_of_card_le hS_sub_T4 (by rw [hT4_card, hS_card, hA2])
    intro c
    rw [hS_eq_T4]
    simp [T4, b₀, α₀s]
  intro P
  constructor
  · constructor
    · intro hram2
      have hPR : P ∈ R := (CT.ramSupport_finite hL hU).mem_toFinset.mpr (by omega : 1 < CT.ramIdx hL P U)
      have hPFS : P ∈ F_S := by
        by_contra hnot
        have hmem : P ∈ R \ F_S := Finset.mem_sdiff.mpr ⟨hPR, hnot⟩
        rw [hR_eq_FS] at hmem
        exact Finset.notMem_empty P hmem
      rcases Finset.mem_biUnion.mp hPFS with ⟨c, hc, hPc⟩
      have hPU : CT.valAt hL P U = some c := (CT.fiber_finite hL hU (some c)).mem_toFinset.mp hPc
      rw [hPU]
      rcases (hS_iff c).mp hc with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · intro hval
      have hex : ∃ c ∈ S, CT.valAt hL P U = some c := by
        rcases hval with h | h | h | h
        · exact ⟨(b₀ : ℂ), (hS_iff _).mpr (Or.inl rfl), h⟩
        · exact ⟨-(b₀ : ℂ), (hS_iff _).mpr (Or.inr (Or.inl rfl)), h⟩
        · exact ⟨DiskAut.reflect (b₀ : ℂ), (hS_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), h⟩
        · exact ⟨-DiskAut.reflect (b₀ : ℂ), (hS_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))), h⟩
      rcases hex with ⟨c, hc, hPU⟩
      have hPc : P ∈ F_fib c := (CT.fiber_finite hL hU (some c)).mem_toFinset.mpr hPU
      rw [hFS_all_eq c hc P hPc, hAB.2]
  · by_cases hPFS : P ∈ F_S
    · right
      rcases Finset.mem_biUnion.mp hPFS with ⟨c, hc, hPc⟩
      rw [hFS_all_eq c hc P hPc, hAB.2]
    · left
      have hge := CT.ramIdx_pos hL P hU
      have hnotR : P ∉ R := by
        intro hPR
        have hmem : P ∈ R \ F_S := Finset.mem_sdiff.mpr ⟨hPR, hPFS⟩
        rw [hR_eq_FS] at hmem
        exact Finset.notMem_empty P hmem
      have hle : ¬ (1 < CT.ramIdx hL P U) := fun hlt =>
        hnotR ((CT.ramSupport_finite hL hU).mem_toFinset.mpr hlt)
      omega

/-- Descent step for genus-one gaps: if `V = M(U^e)` with `e ≥ 2`, `M` a connector, and `V`
has a genus-one branch set, then `e = 2` and `U` also has a genus-one branch set. -/
private lemma genus_one_descent_step {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (CT : CurveTheory Ω) {L : IntermediateField ℂ Ω} (hL : IsFunctionField1 L)
    (e : ℕ) (he : 2 ≤ e) (M : DiskAut) (hM : M.IsConnector)
    (U V : L) (hU : Transcendental ℂ U)
    (hV_eq : V = M.evalField (U ^ e))
    {b : Complex.UnitDisc} (hb : HasGenusOneBranchSet CT hL V b) :
    e = 2 ∧ ∃ d : Complex.UnitDisc, HasGenusOneBranchSet CT hL U d := by
  have hUe : Transcendental ℂ (U ^ e) := (transcendental_pow_iff (by omega)).mpr hU
  have hM0_ne : M.evalC 0 ≠ 0 := hM
  -- 1. Pick a place `P₀` with `valAt P₀ U = some 0` to force `e = 2` and `M(0) ∈ {±b}`:
  obtain ⟨P₀, hP₀U⟩ := CT.exists_place_valAt hL hU (some 0)
  have hpow0 := CT.valAt_and_ramIdx_pow_zero hL P₀ hU (by omega : 1 ≤ e) hP₀U
  have hev0 := CT.valAt_and_ramIdx_evalField hL P₀ M hUe
  rw [← hV_eq] at hev0
  have hP₀V_ram : CT.ramIdx hL P₀ V = e * CT.ramIdx hL P₀ U := by
    rw [hev0.2, hpow0.2]
  have hP₀U_pos : 1 ≤ CT.ramIdx hL P₀ U := CT.ramIdx_pos hL P₀ hU
  have hP₀V_eq2 : CT.ramIdx hL P₀ V = 2 := by
    rcases (hb.2 P₀).2 with h1 | h2
    · nlinarith
    · exact h2
  have he2 : e = 2 := by nlinarith
  have hP₀V_val : CT.valAt hL P₀ V = some (M.evalC 0) := by
    rw [hev0.1, hpow0.1]
    simp [DiskAut.evalP1]
  have hM0_in : M.evalC 0 = (b : ℂ) ∨ M.evalC 0 = -(b : ℂ) := by
    have hbr := ((hb.2 P₀).1.mp hP₀V_eq2)
    rw [hP₀V_val] at hbr
    have hM0_lt : ‖M.evalC 0‖ < 1 := M.norm_evalC_lt_one 0
    have hb_pos : 0 < ‖(b : ℂ)‖ := norm_pos_iff.mpr (by
      intro h0; exact hb.1 (Complex.UnitDisc.coe_injective h0))
    have href_gt : 1 < ‖DiskAut.reflect (b : ℂ)‖ := by
      simp only [DiskAut.reflect, norm_inv, Complex.norm_conj]
      rw [one_lt_inv₀ hb_pos]
      exact b.norm_lt_one
    rcases hbr with h | h | h | h
    · exact Or.inl (Option.some.inj h)
    · exact Or.inr (Option.some.inj h)
    · exfalso; rw [Option.some.inj h] at hM0_lt; linarith
    · exfalso; rw [Option.some.inj h, norm_neg] at hM0_lt; linarith
  -- Rewrite `hb` in terms of `m₀ := M.evalDisc 0`:
  let m₀ : Complex.UnitDisc := M.evalDisc 0
  have href_neg : ∀ z : ℂ, DiskAut.reflect (-z) = -DiskAut.reflect z := fun z => by
    simp [DiskAut.reflect]
  have hbr_m₀ : ∀ α : Option ℂ,
      (α = some (b : ℂ) ∨ α = some (-(b : ℂ)) ∨
        α = some (DiskAut.reflect (b : ℂ)) ∨ α = some (-DiskAut.reflect (b : ℂ))) ↔
      (α = some (m₀ : ℂ) ∨ α = some (-(m₀ : ℂ)) ∨
        α = some (DiskAut.reflect (m₀ : ℂ)) ∨ α = some (-DiskAut.reflect (m₀ : ℂ))) := by
    intro α
    rcases hM0_in with h | h
    · have hm : (m₀ : ℂ) = (b : ℂ) := h
      simp [hm]
    · have hm : (m₀ : ℂ) = -(b : ℂ) := h
      have hbm : (b : ℂ) = -(m₀ : ℂ) := by linear_combination hm
      simp only [hbm, neg_neg, href_neg]
      tauto
  -- 2. Define `w₀ = M⁻¹(-m₀) ∈ 𝔻 \ {0}` and pick a square root `d ∈ 𝔻 \ {0}` of `w₀`:
  let w₀ : Complex.UnitDisc := M⁻¹.evalDisc (-m₀)
  have hw₀_ne : (w₀ : ℂ) ≠ 0 := by
    intro h0
    have hw0 : w₀ = 0 := Complex.UnitDisc.coe_injective h0
    have h1 := congrArg M.evalDisc hw0
    simp only [w₀, DiskAut.evalDisc_evalDisc_inv] at h1
    have h2 := congrArg Complex.UnitDisc.coe h1
    simp only [Complex.UnitDisc.coe_neg] at h2
    exact hM0_ne (by change (m₀ : ℂ) = 0; linear_combination -(1 / 2 : ℂ) * h2)
  have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C (w₀ : ℂ)).degree ≠ 0 := by
    have h : Polynomial.X ^ 2 - Polynomial.C (w₀ : ℂ) = Polynomial.X ^ 2 + Polynomial.C (-(w₀ : ℂ)) := by
      rw [map_neg, sub_eq_add_neg]
    rw [h, Polynomial.degree_X_pow_add_C (by omega : 0 < 2)]
    norm_num
  obtain ⟨dC, hdC_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (w₀ : ℂ)) hdeg2
  have hdC_sq : dC ^ 2 = (w₀ : ℂ) := by
    have h := Polynomial.IsRoot.def.mp hdC_root
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    exact sub_eq_zero.mp h
  have hdC_ne : dC ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hdC_sq; exact hw₀_ne hdC_sq.symm
  have hdC_lt : ‖dC‖ < 1 := by
    have hsq : ‖dC‖ ^ 2 = ‖(w₀ : ℂ)‖ := by rw [← norm_pow, hdC_sq]
    nlinarith [w₀.norm_lt_one, norm_nonneg dC]
  let d : Complex.UnitDisc := Complex.UnitDisc.mk dC hdC_lt
  have hd_ne : d ≠ 0 := fun h0 => hdC_ne (congrArg Complex.UnitDisc.coe h0)
  -- Check `M.evalP1` on `0`, `none`, `d^2`, `(reflect d)^2`:
  have hP1_0 : M.evalP1 (some 0) = some (m₀ : ℂ) := by
    simpa [m₀] using M.evalP1_some_of_norm_lt_one 0
  have hP1_none : M.evalP1 none = some (DiskAut.reflect (m₀ : ℂ)) :=
    M.evalP1_none_of_connector hM
  have hP1_d2 : M.evalP1 (some ((d : ℂ) ^ 2)) = some (-(m₀ : ℂ)) := by
    change M.evalP1 (some (dC ^ 2)) = _
    rw [hdC_sq, M.evalP1_some_of_norm_lt_one w₀]
    simp [w₀, DiskAut.evalDisc_evalDisc_inv]
  have hP1_ds2 : M.evalP1 (some ((DiskAut.reflect (d : ℂ)) ^ 2)) =
      some (-DiskAut.reflect (m₀ : ℂ)) := by
    have hsq : (DiskAut.reflect (d : ℂ)) ^ 2 = DiskAut.reflect (w₀ : ℂ) := by
      change (DiskAut.reflect dC) ^ 2 = DiskAut.reflect (w₀ : ℂ)
      simp only [DiskAut.reflect, inv_pow, ← map_pow, hdC_sq]
    rw [hsq]
    have hMw₀ : M.evalC (w₀ : ℂ) = -(m₀ : ℂ) := by
      have h := DiskAut.evalDisc_evalDisc_inv M (-m₀)
      simpa [w₀] using congrArg Complex.UnitDisc.coe h
    have hden1 : 1 + conj (M.shift : ℂ) * (w₀ : ℂ) ≠ 0 :=
      DiskAut.denom_ne_zero_of_norm_le_one M.shift (le_of_lt w₀.norm_lt_one)
    have hden2 : 1 + conj (M.shift : ℂ) * DiskAut.reflect (w₀ : ℂ) ≠ 0 := by
      intro h0
      have hcw0 : conj (w₀ : ℂ) ≠ 0 := (_root_.map_ne_zero conj).mpr hw₀_ne
      have hw_eq : (w₀ : ℂ) = -(M.shift : ℂ) := by
        have h1 : conj (w₀ : ℂ) + conj (M.shift : ℂ) = 0 := by
          have := congrArg (fun z => z * conj (w₀ : ℂ)) h0
          simp only [DiskAut.reflect, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hcw0,
            mul_one, zero_mul] at this
          exact this
        have h2 : conj ((w₀ : ℂ) + (M.shift : ℂ)) = 0 := by rwa [map_add]
        have h3 : (w₀ : ℂ) + (M.shift : ℂ) = 0 := (map_eq_zero conj).mp h2
        exact eq_neg_of_add_eq_zero_left h3
      have hM_zero : M.evalC (w₀ : ℂ) = 0 := by
        simp [DiskAut.evalC, hw_eq]
      rw [hMw₀] at hM_zero
      exact hM0_ne (neg_eq_zero.mp hM_zero)
    have hcomm := prop_diskAut_commutes_reflect_proved M (w₀ : ℂ) hw₀_ne hden1 hden2
      (by rw [hMw₀]; exact neg_ne_zero.mpr hM0_ne)
    simp only [DiskAut.evalP1, hden2, ↓reduceIte, hcomm, hMw₀, href_neg]
  -- 3. Verify `HasGenusOneBranchSet CT hL U d`:
  refine ⟨he2, d, hd_ne, ?_⟩
  subst he2
  intro P
  have hevP := CT.valAt_and_ramIdx_evalField hL P M hUe
  rw [← hV_eq] at hevP
  cases hPU : CT.valAt hL P U with
  | none =>
      have hpowP := CT.valAt_and_ramIdx_pow_none hL P hU (by omega : 1 ≤ 2) hPU
      have hPV_val : CT.valAt hL P V = some (DiskAut.reflect (m₀ : ℂ)) := by
        rw [hevP.1, hpowP.1, hP1_none]
      have hPV_ram2 : CT.ramIdx hL P V = 2 :=
        (hb.2 P).1.mpr ((hbr_m₀ _).mpr (Or.inr (Or.inr (Or.inl hPV_val))))
      have hPU_ram1 : CT.ramIdx hL P U = 1 := by
        have h1 : CT.ramIdx hL P V = 2 * CT.ramIdx hL P U := by rw [hevP.2, hpowP.2]
        omega
      refine ⟨⟨fun h => by omega, ?_⟩, Or.inl hPU_ram1⟩
      rintro (h | h | h | h) <;> simp at h
  | some c =>
      by_cases hc0 : c = 0
      · subst hc0
        have hpowP := CT.valAt_and_ramIdx_pow_zero hL P hU (by omega : 1 ≤ 2) hPU
        have hPV_val : CT.valAt hL P V = some (m₀ : ℂ) := by
          rw [hevP.1, hpowP.1, hP1_0]
        have hPV_ram2 : CT.ramIdx hL P V = 2 :=
          (hb.2 P).1.mpr ((hbr_m₀ _).mpr (Or.inl hPV_val))
        have hPU_ram1 : CT.ramIdx hL P U = 1 := by
          have h1 : CT.ramIdx hL P V = 2 * CT.ramIdx hL P U := by rw [hevP.2, hpowP.2]
          omega
        have href_ne : DiskAut.reflect (d : ℂ) ≠ 0 :=
          inv_ne_zero ((_root_.map_ne_zero conj).mpr hdC_ne)
        refine ⟨⟨fun h => by omega, ?_⟩, Or.inl hPU_ram1⟩
        rintro (h | h | h | h)
        · exact absurd (Option.some.inj h).symm hdC_ne
        · exact absurd (Option.some.inj h).symm (neg_ne_zero.mpr hdC_ne)
        · exact absurd (Option.some.inj h).symm href_ne
        · exact absurd (Option.some.inj h).symm (neg_ne_zero.mpr href_ne)
      · have hpowP := CT.valAt_and_ramIdx_pow_some_ne_zero hL P hU (by omega : 1 ≤ 2) hPU hc0
        have hram_eq : CT.ramIdx hL P U = CT.ramIdx hL P V := by
          rw [hevP.2, hpowP.2]
        refine ⟨?_, by rw [hram_eq]; exact (hb.2 P).2⟩
        rw [hram_eq, (hb.2 P).1, hbr_m₀, hevP.1, hpowP.1]
        have hinj := M.evalP1_injective
        constructor
        · rintro (h | h | h | h)
          · exfalso
            have := Option.some.inj (hinj (h.trans hP1_0.symm))
            exact pow_ne_zero 2 hc0 this
          · have hsq : c ^ 2 = (d : ℂ) ^ 2 := Option.some.inj (hinj (h.trans hP1_d2.symm))
            have hfac : (c - (d : ℂ)) * (c + (d : ℂ)) = 0 := by linear_combination hsq
            rcases mul_eq_zero.mp hfac with h1 | h2
            · exact Or.inl (congrArg some (sub_eq_zero.mp h1))
            · exact Or.inr (Or.inl (congrArg some (eq_neg_of_add_eq_zero_left h2)))
          · exfalso
            have := hinj (h.trans hP1_none.symm)
            exact absurd this (by simp)
          · have hsq : c ^ 2 = (DiskAut.reflect (d : ℂ)) ^ 2 :=
              Option.some.inj (hinj (h.trans hP1_ds2.symm))
            have hfac : (c - DiskAut.reflect (d : ℂ)) * (c + DiskAut.reflect (d : ℂ)) = 0 := by
              linear_combination hsq
            rcases mul_eq_zero.mp hfac with h1 | h2
            · exact Or.inr (Or.inr (Or.inl (congrArg some (sub_eq_zero.mp h1))))
            · exact Or.inr (Or.inr (Or.inr (congrArg some (eq_neg_of_add_eq_zero_left h2))))
        · rintro (h | h | h | h)
          · rw [Option.some.inj h]; exact Or.inr (Or.inl hP1_d2)
          · rw [Option.some.inj h, neg_sq]; exact Or.inr (Or.inl hP1_d2)
          · rw [Option.some.inj h]; exact Or.inr (Or.inr (Or.inr hP1_ds2))
          · rw [Option.some.inj h, neg_sq]; exact Or.inr (Or.inr (Or.inr hP1_ds2))

/-! ### Part 5: Left-endpoint proof of Lemma 3.3, word reversal, and full Lemma 3.3 -/

/-- `junctionGcd a j` divides both adjacent extended levels and is positive. -/
private lemma junctionGcd_pos (w : ChainWord) (a : ℕ+) (j : Fin (w.len + 1)) :
    0 < w.junctionGcd a j :=
  Nat.gcd_pos_of_pos_left _ (w.extLevel a j.castSucc).pos

private lemma extLevel_succ_castSucc (w : ChainWord) (a : ℕ+) (j : Fin w.len) :
    w.extLevel a ⟨j.1 + 1, by omega⟩ = w.levels j := by
  unfold ChainWord.extLevel
  have h2 : j.1 + 1 ≤ w.len := by omega
  simp [h2]

private lemma junctionGcd_dvd_left_level (w : ChainWord) (a : ℕ+) (j : Fin w.len) :
    w.junctionGcd a j.castSucc ∣ (w.levels j : ℕ) := by
  have h : w.extLevel a j.castSucc.succ = w.levels j := extLevel_succ_castSucc w a j
  unfold ChainWord.junctionGcd
  rw [h]
  exact Nat.gcd_dvd_right _ _

private lemma junctionGcd_dvd_right_level (w : ChainWord) (a : ℕ+) (j : Fin w.len) :
    w.junctionGcd a j.succ ∣ (w.levels j : ℕ) := by
  have h : w.extLevel a j.succ.castSucc = w.levels j := extLevel_succ_castSucc w a j
  unfold ChainWord.junctionGcd
  rw [h]
  exact Nat.gcd_dvd_left _ _

private lemma junctionGcd_zero_dvd_a (w : ChainWord) (a : ℕ+) :
    w.junctionGcd a 0 ∣ (a : ℕ) := by
  unfold ChainWord.junctionGcd ChainWord.extLevel
  simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceDIte]
  exact Nat.gcd_dvd_left _ _

private lemma junctionGcd_last_dvd_a (w : ChainWord) (a : ℕ+) :
    w.junctionGcd a (Fin.last w.len) ∣ (a : ℕ) := by
  unfold ChainWord.junctionGcd ChainWord.extLevel
  have h1 : ¬ (w.len + 1 = 0) := by omega
  have h2 : ¬ (w.len + 1 ≤ w.len) := by omega
  simp only [Fin.val_succ, Fin.val_last, h1, h2, ↓reduceDIte]
  exact Nat.gcd_dvd_right _ _

/-- Rewrite `hpower` inside `L` itself (via injectivity of `L.val`). -/
private lemma hpower_in_L {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {L : IntermediateField ℂ Ω} {a : ℕ+} {w : ChainWord}
    {u : Fin (w.len + 1) → L}
    (hpower : ∀ j : Fin w.len,
      ((u j.succ : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ)) =
        (w.maps j).evalField ((u j.castSucc : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.castSucc)))
    (j : Fin w.len) :
    (u j.succ) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ) =
      (w.maps j).evalField ((u j.castSucc) ^ ((w.levels j : ℕ) / w.junctionGcd a j.castSucc)) := by
  apply L.val.injective
  change L.val _ = L.val _
  rw [DiskAut.map_evalField L.val, map_pow, map_pow]
  exact hpower j

/-- Transcendence propagates to every `u k` along a gap's intermediate powers. -/
private lemma u_transcendental_all {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {L : IntermediateField ℂ Ω} {a : ℕ+} {w : ChainWord}
    {u : Fin (w.len + 1) → L} (hu_trans : Transcendental ℂ (u 0))
    (hpower : ∀ j : Fin w.len,
      ((u j.succ : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ)) =
        (w.maps j).evalField ((u j.castSucc : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.castSucc))) :
    ∀ k : Fin (w.len + 1), Transcendental ℂ (u k) := by
  intro k
  induction k using Fin.induction with
  | zero => exact hu_trans
  | succ j ih =>
      have hL_eq := hpower_in_L hpower j
      have hdL := junctionGcd_dvd_left_level w a j
      have hdR := junctionGcd_dvd_right_level w a j
      have hgL := junctionGcd_pos w a j.castSucc
      have hgR := junctionGcd_pos w a j.succ
      have heL : 0 < (w.levels j : ℕ) / w.junctionGcd a j.castSucc :=
        Nat.div_pos (Nat.le_of_dvd (w.levels j).pos hdL) hgL
      have heR : 0 < (w.levels j : ℕ) / w.junctionGcd a j.succ :=
        Nat.div_pos (Nat.le_of_dvd (w.levels j).pos hdR) hgR
      have hpowL : Transcendental ℂ ((u j.castSucc) ^ ((w.levels j : ℕ) / w.junctionGcd a j.castSucc)) :=
        (transcendental_pow_iff heL).mpr ih
      have hpowR : Transcendental ℂ ((u j.succ) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ)) :=
        hL_eq ▸ transcendental_evalField (w.maps j) hpowL
      exact (transcendental_pow_iff heR).mp hpowR

/-- Adjacent entries of `extLevel` are distinct for a gap `w.Above a`. -/
private lemma extLevel_adj_ne (w : ChainWord) (a : ℕ+) (hwa : w.Above a)
    (k : ℕ) (hk : k + 1 < w.len + 2) :
    w.extLevel a ⟨k, by omega⟩ ≠ w.extLevel a ⟨k + 1, hk⟩ := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : w.extLevel a ⟨0, by omega⟩ = a := by simp [ChainWord.extLevel]
    have h1 : w.extLevel a ⟨1, hk⟩ = w.levels ⟨0, w.len_pos⟩ :=
      extLevel_succ_castSucc w a ⟨0, w.len_pos⟩
    rw [h0, h1]
    exact ne_of_lt (hwa ⟨0, w.len_pos⟩)
  · by_cases hkl : k = w.len
    · subst hkl
      have h0 : w.extLevel a ⟨w.len, by omega⟩ = w.levels ⟨w.len - 1, by omega⟩ := by
        have := extLevel_succ_castSucc w a ⟨w.len - 1, by omega⟩
        simpa [show w.len - 1 + 1 = w.len by omega] using this
      have h1 : w.extLevel a ⟨w.len + 1, hk⟩ = a := by
        unfold ChainWord.extLevel
        have ha2 : ¬ (w.len + 1 ≤ w.len) := by omega
        simp [ha2]
      rw [h0, h1]
      exact ne_of_gt (hwa ⟨w.len - 1, by omega⟩)
    · have hk1 : k - 1 < w.len := by omega
      have hk2 : (k - 1) + 1 < w.len := by omega
      have h0 : w.extLevel a ⟨k, by omega⟩ = w.levels ⟨k - 1, hk1⟩ := by
        have := extLevel_succ_castSucc w a ⟨k - 1, hk1⟩
        simpa [show k - 1 + 1 = k by omega] using this
      have h1 : w.extLevel a ⟨k + 1, hk⟩ = w.levels ⟨(k - 1) + 1, hk2⟩ := by
        have := extLevel_succ_castSucc w a ⟨(k - 1) + 1, hk2⟩
        simpa [show k - 1 + 1 + 1 = k + 1 by omega] using this
      rw [h0, h1]
      exact w.distinct_adj ⟨k - 1, hk1⟩ hk2

/-- Left-endpoint half of Lemma 3.3: `1 ≤ CT.genus L hL`, and if `CT.genus L hL = 1`, then
the left endpoint `y = u_0^(a / g_0)` has a genus-one branch set. -/
private lemma lemma_3_3_left_endpoint {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (CT : CurveTheory Ω) (L : IntermediateField ℂ Ω) (hL : IsFunctionField1 L)
    (a : ℕ+) (w : ChainWord) (hwa : w.Above a)
    (u : Fin (w.len + 1) → L) (hu_trans : Transcendental ℂ (u 0))
    (hpower : ∀ j : Fin w.len,
      ((u j.succ : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ)) =
        (w.maps j).evalField ((u j.castSucc : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.castSucc))) :
    1 ≤ CT.genus L hL ∧
    (CT.genus L hL = 1 →
      ∃ b : Complex.UnitDisc,
        HasGenusOneBranchSet CT hL ((u 0) ^ ((a : ℕ) / w.junctionGcd a 0)) b) := by
  classical
  have hwlen : 0 < w.len := w.len_pos
  have hu_all := u_transcendental_all hu_trans hpower
  -- Find the first index `j₀ < w.len` where `extLevel (j₀ + 2) < extLevel (j₀ + 1)`:
  have hex_drop : ∃ k : ℕ, ∃ hk : k < w.len,
      w.extLevel a ⟨k + 2, by omega⟩ < w.extLevel a ⟨k + 1, by omega⟩ := by
    refine ⟨w.len - 1, by omega, ?_⟩
    have h1 : w.extLevel a ⟨w.len - 1 + 1, by omega⟩ = w.levels ⟨w.len - 1, by omega⟩ := by
      have := extLevel_succ_castSucc w a ⟨w.len - 1, by omega⟩
      simpa [show w.len - 1 + 1 = w.len by omega] using this
    have h2 : w.extLevel a ⟨w.len - 1 + 2, by omega⟩ = a := by
      unfold ChainWord.extLevel
      have ha2 : ¬ (w.len - 1 + 2 ≤ w.len) := by omega
      simp [ha2]
    rw [h1, h2]
    exact hwa ⟨w.len - 1, by omega⟩
  let j₀ : ℕ := Nat.find hex_drop
  have hj₀_spec := Nat.find_spec hex_drop
  rcases hj₀_spec with ⟨hj₀_lt, hj₀_drop⟩
  have hinc : ∀ k (hk : k ≤ j₀), w.extLevel a ⟨k, by omega⟩ < w.extLevel a ⟨k + 1, by omega⟩ := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : w.extLevel a ⟨0, by omega⟩ = a := by simp [ChainWord.extLevel]
      have h1 : w.extLevel a ⟨1, by omega⟩ = w.levels ⟨0, w.len_pos⟩ :=
        extLevel_succ_castSucc w a ⟨0, w.len_pos⟩
      rw [h0, h1]
      exact hwa ⟨0, w.len_pos⟩
    · have hlt_j₀ : k - 1 < j₀ := by omega
      have hnot := Nat.find_min hex_drop hlt_j₀
      push Not at hnot
      have hge := hnot (by omega)
      have hne := extLevel_adj_ne w a hwa k (by omega)
      have heq1 : (⟨k - 1 + 1, by omega⟩ : Fin (w.len + 2)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨k - 1 + 2, by omega⟩ : Fin (w.len + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at hge
      exact lt_of_le_of_ne hge hne
  -- At the peak `j : Fin w.len := ⟨j₀, hj₀_lt⟩`, both exponents `A, B ≥ 2`:
  let jPeak : Fin w.len := ⟨j₀, hj₀_lt⟩
  have hmPeak : w.extLevel a ⟨j₀ + 1, by omega⟩ = w.levels jPeak :=
    extLevel_succ_castSucc w a jPeak
  have hA_ge2 : 2 ≤ (w.levels jPeak : ℕ) / w.junctionGcd a jPeak.castSucc := by
    have hd := junctionGcd_dvd_left_level w a jPeak
    have hg_pos := junctionGcd_pos w a jPeak.castSucc
    have hlt : (w.extLevel a ⟨j₀, by omega⟩ : ℕ) < (w.levels jPeak : ℕ) := by
      rw [← hmPeak]; exact hinc j₀ (le_refl j₀)
    have hgcd_le : w.junctionGcd a jPeak.castSucc ≤ (w.extLevel a ⟨j₀, by omega⟩ : ℕ) := by
      unfold ChainWord.junctionGcd
      exact Nat.gcd_le_left _ (w.extLevel a jPeak.castSucc.castSucc).pos
    have hlt_g : w.junctionGcd a jPeak.castSucc < (w.levels jPeak : ℕ) := lt_of_le_of_lt hgcd_le hlt
    rcases hd with ⟨q, hq⟩
    have hq_eq : (w.levels jPeak : ℕ) / w.junctionGcd a jPeak.castSucc = q := by
      rw [hq, Nat.mul_div_cancel_left q hg_pos]
    rw [hq_eq]
    by_contra hq_lt
    have hq1 : q ≤ 1 := by omega
    have : (w.levels jPeak : ℕ) ≤ w.junctionGcd a jPeak.castSucc := by nlinarith
    omega
  have hB_ge2 : 2 ≤ (w.levels jPeak : ℕ) / w.junctionGcd a jPeak.succ := by
    have hd := junctionGcd_dvd_right_level w a jPeak
    have hg_pos := junctionGcd_pos w a jPeak.succ
    have hlt : (w.extLevel a ⟨j₀ + 2, by omega⟩ : ℕ) < (w.levels jPeak : ℕ) := by
      rw [← hmPeak]; exact hj₀_drop
    have hgcd_le : w.junctionGcd a jPeak.succ ≤ (w.extLevel a ⟨j₀ + 2, by omega⟩ : ℕ) := by
      unfold ChainWord.junctionGcd
      exact Nat.gcd_le_right _ (w.extLevel a jPeak.succ.succ).pos
    have hlt_g : w.junctionGcd a jPeak.succ < (w.levels jPeak : ℕ) := lt_of_le_of_lt hgcd_le hlt
    rcases hd with ⟨q, hq⟩
    have hq_eq : (w.levels jPeak : ℕ) / w.junctionGcd a jPeak.succ = q := by
      rw [hq, Nat.mul_div_cancel_left q hg_pos]
    rw [hq_eq]
    by_contra hq_lt
    have hq1 : q ≤ 1 := by omega
    have : (w.levels jPeak : ℕ) ≤ w.junctionGcd a jPeak.succ := by nlinarith
    omega
  have hpeak := peak_genus_and_branch_set CT hL
    ((w.levels jPeak : ℕ) / w.junctionGcd a jPeak.castSucc)
    ((w.levels jPeak : ℕ) / w.junctionGcd a jPeak.succ)
    hA_ge2 hB_ge2 (w.maps jPeak) (w.all_connectors jPeak)
    (u jPeak.castSucc) (u jPeak.succ) (hu_all jPeak.castSucc) (hpower_in_L hpower jPeak)
  refine ⟨hpeak.1, ?_⟩
  intro hg1
  rcases hpeak.2 hg1 with ⟨hA2, _, bPeak, hbPeak⟩
  -- Helper: if `m_{k+1} / gcd(m_k, m_{k+1}) = 2` and `m_k < m_{k+1}`, then `gcd(m_k, m_{k+1}) = m_k`:
  have hgcd_eq_prev : ∀ (k : ℕ) (hk : k < w.len),
      (w.extLevel a ⟨k, by omega⟩ : ℕ) < (w.levels ⟨k, hk⟩ : ℕ) →
      (w.levels ⟨k, hk⟩ : ℕ) / w.junctionGcd a ⟨k, by omega⟩ = 2 →
      w.junctionGcd a ⟨k, by omega⟩ = (w.extLevel a ⟨k, by omega⟩ : ℕ) := by
    intro k hk hlt hdiv2
    set mk : ℕ := (w.extLevel a ⟨k, by omega⟩ : ℕ)
    set mk1 : ℕ := (w.levels ⟨k, hk⟩ : ℕ)
    set gk : ℕ := w.junctionGcd a ⟨k, by omega⟩
    have hmk_pos : 0 < mk := (w.extLevel a ⟨k, by omega⟩).pos
    have hd1 : gk ∣ mk := Nat.gcd_dvd_left _ _
    have hd2 : gk ∣ mk1 := junctionGcd_dvd_left_level w a ⟨k, hk⟩
    have hmk1_eq : mk1 = 2 * gk := by
      have := Nat.div_mul_cancel hd2
      rw [hdiv2] at this
      exact this.symm
    rcases hd1 with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hq_lt : q < 2 := by nlinarith
    have hq1 : q = 1 := by omega
    rw [hq, hq1, mul_one]
  -- Downward induction from `k = j₀` down to `k = 0`:
  have hdesc : ∀ d : ℕ, d ≤ j₀ →
      let k : ℕ := j₀ - d
      w.junctionGcd a ⟨k, by omega⟩ = (w.extLevel a ⟨k, by omega⟩ : ℕ) ∧
      ∃ b : Complex.UnitDisc, HasGenusOneBranchSet CT hL (u ⟨k, by omega⟩) b := by
    intro d
    induction d with
    | zero =>
        intro _
        simp only [Nat.sub_zero]
        refine ⟨hgcd_eq_prev j₀ hj₀_lt (by rw [← hmPeak]; exact hinc j₀ (le_refl j₀)) hA2,
          bPeak, hbPeak⟩
    | succ d ih =>
        intro hd_le
        rcases ih (by omega) with ⟨hgk1, b_next, hb_next⟩
        set k : ℕ := j₀ - (d + 1)
        have hk_lt : k < w.len := by omega
        have hk1_eq : k + 1 = j₀ - d := by omega
        let jk : Fin w.len := ⟨k, hk_lt⟩
        have hmk1_eq : w.extLevel a ⟨k + 1, by omega⟩ = w.levels jk :=
          extLevel_succ_castSucc w a jk
        -- On the right of `jk`, `junctionGcd a jk.succ = levels jk`, so exponent is `1`!
        have hgk1' : w.junctionGcd a jk.succ = (w.levels jk : ℕ) := by
          have hfin : jk.succ = ⟨j₀ - d, by omega⟩ := Fin.ext hk1_eq
          rw [hfin, hgk1]
          have hfin2 : (⟨j₀ - d, by omega⟩ : Fin (w.len + 2)) = ⟨k + 1, by omega⟩ :=
            Fin.ext hk1_eq.symm
          rw [hfin2, hmk1_eq]
        have hexp_R : (w.levels jk : ℕ) / w.junctionGcd a jk.succ = 1 := by
          rw [hgk1', Nat.div_self (w.levels jk).pos]
        have hV_eq : u jk.succ =
            (w.maps jk).evalField ((u jk.castSucc) ^ ((w.levels jk : ℕ) / w.junctionGcd a jk.castSucc)) := by
          have h := hpower_in_L hpower jk
          rw [hexp_R, pow_one] at h
          exact h
        have hexp_L_ge2 : 2 ≤ (w.levels jk : ℕ) / w.junctionGcd a jk.castSucc := by
          have hdL := junctionGcd_dvd_left_level w a jk
          have hgL := junctionGcd_pos w a jk.castSucc
          have hlt : (w.extLevel a ⟨k, by omega⟩ : ℕ) < (w.levels jk : ℕ) := by
            rw [← hmk1_eq]; exact hinc k (by omega)
          have hgcd_le : w.junctionGcd a jk.castSucc ≤ (w.extLevel a ⟨k, by omega⟩ : ℕ) :=
            Nat.gcd_le_left _ (w.extLevel a jk.castSucc.castSucc).pos
          have hlt_g : w.junctionGcd a jk.castSucc < (w.levels jk : ℕ) :=
            lt_of_le_of_lt hgcd_le hlt
          rcases hdL with ⟨q, hq⟩
          have hq_eq : (w.levels jk : ℕ) / w.junctionGcd a jk.castSucc = q := by
            rw [hq, Nat.mul_div_cancel_left q hgL]
          rw [hq_eq]
          by_contra hq_lt
          have : (w.levels jk : ℕ) ≤ w.junctionGcd a jk.castSucc := by nlinarith
          omega
        have hb_next' : HasGenusOneBranchSet CT hL (u jk.succ) b_next := by
          have hfin : jk.succ = ⟨j₀ - d, by omega⟩ := Fin.ext hk1_eq
          rwa [hfin]
        have hstep := genus_one_descent_step CT hL
          ((w.levels jk : ℕ) / w.junctionGcd a jk.castSucc) hexp_L_ge2
          (w.maps jk) (w.all_connectors jk)
          (u jk.castSucc) (u jk.succ) (hu_all jk.castSucc) hV_eq hb_next'
        refine ⟨hgcd_eq_prev k hk_lt (by rw [← hmk1_eq]; exact hinc k (by omega)) hstep.1,
          hstep.2⟩
  -- Specialize at `d = j₀` (`k = 0`):
  have h0 := hdesc j₀ (le_refl j₀)
  simp only [Nat.sub_self] at h0
  rcases h0 with ⟨hg0, b0, hb0⟩
  have hga : w.junctionGcd a 0 = (a : ℕ) := by
    have hfin0 : (⟨0, by omega⟩ : Fin (w.len + 1)) = 0 := rfl
    have hext0 : w.extLevel a ⟨0, by omega⟩ = a := by simp [ChainWord.extLevel]
    rw [← hfin0, hg0, hext0]
  have hdiv1 : (a : ℕ) / w.junctionGcd a 0 = 1 := by
    rw [hga, Nat.div_self a.pos]
  rw [hdiv1, pow_one]
  exact ⟨b0, hb0⟩

/-- Reversed chain word: reversed levels and inverted maps. -/
def ChainWord.reverse (w : ChainWord) : ChainWord where
  len := w.len
  len_pos := w.len_pos
  levels := fun j => w.levels ⟨w.len - 1 - j.1, by omega⟩
  maps := fun j => (w.maps ⟨w.len - 1 - j.1, by omega⟩)⁻¹
  distinct_adj := by
    intro j hj
    have hlt : w.len - 1 - (j.1 + 1) + 1 < w.len := by omega
    have hne := w.distinct_adj ⟨w.len - 1 - (j.1 + 1), by omega⟩ hlt
    have heq : (⟨w.len - 1 - (j.1 + 1) + 1, hlt⟩ : Fin w.len) = ⟨w.len - 1 - j.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq] at hne
    exact hne.symm
  all_connectors := fun j =>
    (DiskAut.isConnector_inv_iff _).mpr (w.all_connectors ⟨w.len - 1 - j.1, by omega⟩)

private lemma ChainWord.reverse_extLevel (w : ChainWord) (a : ℕ+) (k : Fin (w.reverse.len + 2)) :
    w.reverse.extLevel a k = w.extLevel a ⟨w.len + 1 - k.1, by dsimp [ChainWord.reverse] at k; omega⟩ := by
  have hk_lt : k.1 < w.len + 2 := k.2
  unfold ChainWord.extLevel
  by_cases h0 : k.1 = 0
  · simp [h0]
  · by_cases h1 : k.1 ≤ w.len
    · have ha1 : ¬ (w.len + 1 - k.1 = 0) := by omega
      have ha2 : w.len + 1 - k.1 ≤ w.len := by omega
      simp only [h0, h1, ha1, ha2, ↓reduceDIte, ChainWord.reverse]
      apply congrArg w.levels
      exact Fin.ext (by dsimp; omega)
    · have h1r : ¬ (k.1 ≤ w.reverse.len) := h1
      have ha1 : w.len + 1 - k.1 = 0 := by omega
      simp [h0, h1r, ha1]

private lemma ChainWord.reverse_junctionGcd (w : ChainWord) (a : ℕ+) (j : Fin (w.reverse.len + 1)) :
    w.reverse.junctionGcd a j = w.junctionGcd a ⟨w.len - j.1, by dsimp [ChainWord.reverse] at j; omega⟩ := by
  have hj_lt : j.1 < w.len + 1 := j.2
  unfold ChainWord.junctionGcd
  rw [w.reverse_extLevel a j.castSucc, w.reverse_extLevel a j.succ, Nat.gcd_comm]
  have h1 : (⟨w.len + 1 - j.succ.1, by omega⟩ : Fin (w.len + 2)) =
      (⟨w.len - j.1, by omega⟩ : Fin (w.len + 1)).castSucc := Fin.ext (by simp)
  have h2 : (⟨w.len + 1 - j.castSucc.1, by omega⟩ : Fin (w.len + 2)) =
      (⟨w.len - j.1, by omega⟩ : Fin (w.len + 1)).succ := Fin.ext (by simp; omega)
  rw [h1, h2]

/-! ### Part 6: Main Theorems (`C12b`, `C13`, `C13b`) -/

/-- Lemma 3.3 (Gap genus and genus-one branch values): exact proof of
`Paper/Statements.lean`'s `lemma_3_3_gap_genus_and_branch_values`. -/
theorem lemma_3_3_gap_genus_and_branch_values_proved
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (L : IntermediateField ℂ Ω) (hL : IsFunctionField1 L)
    (a : ℕ+) (w : ChainWord) (hwa : w.Above a)
    (u : Fin (w.len + 1) → L)
    (hu_trans : Transcendental ℂ (u 0))
    (hpower : ∀ j : Fin w.len,
      ((u j.succ : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ)) =
        (w.maps j).evalField ((u j.castSucc : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.castSucc))) :
    1 ≤ CT.genus L hL ∧
    (CT.genus L hL = 1 →
      let y : L := (u 0) ^ ((a : ℕ) / w.junctionGcd a 0)
      let z : L := (u (Fin.last w.len)) ^ ((a : ℕ) / w.junctionGcd a (Fin.last w.len))
      (∃ b : Complex.UnitDisc, b ≠ 0 ∧
        ∀ P : CT.Place L hL,
          (CT.ramIdx hL P y = 2 ↔
            CT.valAt hL P y = some (b : ℂ) ∨ CT.valAt hL P y = some (-(b : ℂ)) ∨
            CT.valAt hL P y = some (DiskAut.reflect (b : ℂ)) ∨
            CT.valAt hL P y = some (-DiskAut.reflect (b : ℂ))) ∧
          (CT.ramIdx hL P y = 1 ∨ CT.ramIdx hL P y = 2)) ∧
      (∃ c : Complex.UnitDisc, c ≠ 0 ∧
        ∀ P : CT.Place L hL,
          (CT.ramIdx hL P z = 2 ↔
            CT.valAt hL P z = some (c : ℂ) ∨ CT.valAt hL P z = some (-(c : ℂ)) ∨
            CT.valAt hL P z = some (DiskAut.reflect (c : ℂ)) ∨
            CT.valAt hL P z = some (-DiskAut.reflect (c : ℂ))) ∧
          (CT.ramIdx hL P z = 1 ∨ CT.ramIdx hL P z = 2))) := by
  have hleft := lemma_3_3_left_endpoint CT L hL a w hwa u hu_trans hpower
  refine ⟨hleft.1, ?_⟩
  intro hg1
  refine ⟨hleft.2 hg1, ?_⟩
  -- Apply `lemma_3_3_left_endpoint` to the reversed gap `(w.reverse, u_rev)`:
  have hu_all := u_transcendental_all hu_trans hpower
  let u_rev : Fin (w.reverse.len + 1) → L := fun k => u ⟨w.len - k.1, by omega⟩
  have hwa_rev : w.reverse.Above a := fun j =>
    hwa ⟨w.len - 1 - j.1, by have hj : j.1 < w.len := j.2; omega⟩
  have hu_rev_trans : Transcendental ℂ (u_rev 0) := hu_all ⟨w.len, by omega⟩
  have hpower_rev : ∀ j : Fin w.reverse.len,
      ((u_rev j.succ : Ω) ^ ((w.reverse.levels j : ℕ) / w.reverse.junctionGcd a j.succ)) =
        (w.reverse.maps j).evalField
          ((u_rev j.castSucc : Ω) ^ ((w.reverse.levels j : ℕ) / w.reverse.junctionGcd a j.castSucc)) := by
    intro j
    have hj_lt : j.1 < w.len := j.2
    let k : Fin w.len := ⟨w.len - 1 - j.1, by omega⟩
    have hsucc_eq : (⟨w.len - j.succ.1, by omega⟩ : Fin (w.len + 1)) = k.castSucc :=
      Fin.ext (by simp [k]; omega)
    have hcast_eq : (⟨w.len - j.castSucc.1, by omega⟩ : Fin (w.len + 1)) = k.succ :=
      Fin.ext (by simp [k]; omega)
    have hgcd_succ : w.reverse.junctionGcd a j.succ = w.junctionGcd a k.castSucc := by
      rw [w.reverse_junctionGcd a j.succ, hsucc_eq]
    have hgcd_cast : w.reverse.junctionGcd a j.castSucc = w.junctionGcd a k.succ := by
      rw [w.reverse_junctionGcd a j.castSucc, hcast_eq]
    change (u ⟨w.len - j.succ.1, by omega⟩ : Ω) ^ ((w.levels k : ℕ) / w.reverse.junctionGcd a j.succ) =
      (w.maps k)⁻¹.evalField
        ((u ⟨w.len - j.castSucc.1, by omega⟩ : Ω) ^ ((w.levels k : ℕ) / w.reverse.junctionGcd a j.castSucc))
    rw [hsucc_eq, hcast_eq, hgcd_succ, hgcd_cast, hpower k]
    have hdL := junctionGcd_dvd_left_level w a k
    have hgL := junctionGcd_pos w a k.castSucc
    have heL : 0 < (w.levels k : ℕ) / w.junctionGcd a k.castSucc :=
      Nat.div_pos (Nat.le_of_dvd (w.levels k).pos hdL) hgL
    have htr : Transcendental ℂ ((u k.castSucc : Ω) ^ ((w.levels k : ℕ) / w.junctionGcd a k.castSucc)) :=
      (transcendental_pow_iff heL).mpr (transcendental_coe_iff.mpr (hu_all k.castSucc))
    have hden := (w.maps k).denom_evalField_ne_zero htr
    exact (DiskAut.inv_evalField_evalField (w.maps k) hden).2.symm
  have hright := (lemma_3_3_left_endpoint CT L hL a w.reverse hwa_rev u_rev hu_rev_trans hpower_rev).2 hg1
  have hu0_eq : u_rev 0 = u (Fin.last w.len) := by
    simp only [u_rev, Fin.val_zero, Nat.sub_zero]; rfl
  have hgcd0_eq : w.reverse.junctionGcd a 0 = w.junctionGcd a (Fin.last w.len) := by
    rw [w.reverse_junctionGcd a (0 : Fin (w.reverse.len + 1))]
    simp [Fin.last]
  simpa only [HasGenusOneBranchSet, hu0_eq, hgcd0_eq] using hright

/-- Corollary 3.4 (Adjacent gaps): exact proof of `Paper/Statements.lean`'s
`corollary_3_4_adjacent_gaps`. -/
theorem corollary_3_4_adjacent_gaps_proved
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (L : IntermediateField ℂ Ω) (hL : IsFunctionField1 L)
    (a : ℕ+) (w₁ w₂ : ChainWord) (hw₁ : w₁.Above a) (hw₂ : w₂.Above a)
    (u₁ : Fin (w₁.len + 1) → L) (u₂ : Fin (w₂.len + 1) → L)
    (hu₁_trans : Transcendental ℂ (u₁ 0)) (hu₂_trans : Transcendental ℂ (u₂ 0))
    (hp₁ : ∀ j : Fin w₁.len,
      ((u₁ j.succ : Ω) ^ ((w₁.levels j : ℕ) / w₁.junctionGcd a j.succ)) =
        (w₁.maps j).evalField ((u₁ j.castSucc : Ω) ^ ((w₁.levels j : ℕ) / w₁.junctionGcd a j.castSucc)))
    (hp₂ : ∀ j : Fin w₂.len,
      ((u₂ j.succ : Ω) ^ ((w₂.levels j : ℕ) / w₂.junctionGcd a j.succ)) =
        (w₂.maps j).evalField ((u₂ j.castSucc : Ω) ^ ((w₂.levels j : ℕ) / w₂.junctionGcd a j.castSucc)))
    (J : DiskAut) (hJ : J.IsConnector)
    (hadj : ((u₂ 0 : Ω) ^ ((a : ℕ) / w₂.junctionGcd a 0)) =
      J.evalField ((u₁ (Fin.last w₁.len) : Ω) ^ ((a : ℕ) / w₁.junctionGcd a (Fin.last w₁.len)))) :
    2 ≤ CT.genus L hL := by
  have h1 := lemma_3_3_gap_genus_and_branch_values_proved CT L hL a w₁ hw₁ u₁ hu₁_trans hp₁
  have h2 := lemma_3_3_gap_genus_and_branch_values_proved CT L hL a w₂ hw₂ u₂ hu₂_trans hp₂
  by_contra hlt
  have hg1 : CT.genus L hL = 1 := by omega
  rcases (h1.2 hg1).2 with ⟨b, hb_ne, hb⟩
  rcases (h2.2 hg1).1 with ⟨c, hc_ne, hc⟩
  let z₁ : L := (u₁ (Fin.last w₁.len)) ^ ((a : ℕ) / w₁.junctionGcd a (Fin.last w₁.len))
  let y₂ : L := (u₂ 0) ^ ((a : ℕ) / w₂.junctionGcd a 0)
  have hz₁_trans : Transcendental ℂ z₁ := by
    have hu1_all := u_transcendental_all hu₁_trans hp₁
    have hdiv_pos : 0 < (a : ℕ) / w₁.junctionGcd a (Fin.last w₁.len) :=
      Nat.div_pos (Nat.le_of_dvd a.pos (junctionGcd_last_dvd_a w₁ a))
        (junctionGcd_pos w₁ a (Fin.last w₁.len))
    exact (transcendental_pow_iff hdiv_pos).mpr (hu1_all (Fin.last w₁.len))
  have hy₂_trans : Transcendental ℂ y₂ := by
    have hdiv_pos : 0 < (a : ℕ) / w₂.junctionGcd a 0 :=
      Nat.div_pos (Nat.le_of_dvd a.pos (junctionGcd_zero_dvd_a w₂ a)) (junctionGcd_pos w₂ a 0)
    exact (transcendental_pow_iff hdiv_pos).mpr hu₂_trans
  have hadjL : y₂ = J.evalField z₁ := by
    apply L.val.injective
    change L.val _ = L.val _
    rw [DiskAut.map_evalField L.val]
    change (u₂ 0 : Ω) ^ ((a : ℕ) / w₂.junctionGcd a 0) =
      J.evalField ((u₁ (Fin.last w₁.len) : Ω) ^ ((a : ℕ) / w₁.junctionGcd a (Fin.last w₁.len)))
    exact hadj
  have hadjL_inv : z₁ = J⁻¹.evalField y₂ := by
    rw [hadjL]
    exact (DiskAut.inv_evalField_evalField J (J.denom_evalField_ne_zero hz₁_trans)).2.symm
  -- Helper: a branch value of norm `< 1` inside `{d, -d, reflect d, -reflect d}` lies in `{d, -d}`:
  have hnorm_in : ∀ (d x : Complex.UnitDisc), d ≠ 0 →
      ((x : ℂ) = (d : ℂ) ∨ (x : ℂ) = -(d : ℂ) ∨
        (x : ℂ) = DiskAut.reflect (d : ℂ) ∨ (x : ℂ) = -DiskAut.reflect (d : ℂ)) →
      x ∈ ({d, -d} : Set Complex.UnitDisc) := by
    intro d x hd h
    have hx_lt : ‖(x : ℂ)‖ < 1 := x.norm_lt_one
    have hd_pos : 0 < ‖(d : ℂ)‖ := norm_pos_iff.mpr (fun h0 => hd (Complex.UnitDisc.coe_injective h0))
    have href_gt : 1 < ‖DiskAut.reflect (d : ℂ)‖ := by
      simp only [DiskAut.reflect, norm_inv, Complex.norm_conj]
      rw [one_lt_inv₀ hd_pos]; exact d.norm_lt_one
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl (Complex.UnitDisc.coe_injective h1)
    · exact Or.inr (Complex.UnitDisc.coe_injective (by simpa using h2))
    · exfalso; rw [h3] at hx_lt; linarith
    · exfalso; rw [h4, norm_neg] at hx_lt; linarith
  -- Prove `{J(b), J(-b)} = {c, -c}` and contradict `DiskAut.connector_image_antipodal_ne`:
  have hsets : ({J.evalDisc b, J.evalDisc (-b)} : Set Complex.UnitDisc) = {c, -c} := by
    ext x
    constructor
    · rintro (rfl | rfl)
      · obtain ⟨P, hP⟩ := CT.exists_place_valAt hL hz₁_trans (some (b : ℂ))
        have hr1 : CT.ramIdx hL P z₁ = 2 := (hb P).1.mpr (Or.inl hP)
        have hev := CT.valAt_and_ramIdx_evalField hL P J hz₁_trans
        rw [← hadjL] at hev
        have hr2 : CT.ramIdx hL P y₂ = 2 := by rw [hev.2, hr1]
        have hval2 : CT.valAt hL P y₂ = some (J.evalDisc b : ℂ) := by
          rw [hev.1, hP, J.evalP1_some_of_norm_lt_one b]
        have hbr := (hc P).1.mp hr2
        rw [hval2] at hbr
        exact hnorm_in c (J.evalDisc b) hc_ne (by simpa using hbr)
      · obtain ⟨P, hP⟩ := CT.exists_place_valAt hL hz₁_trans (some ((-b : Complex.UnitDisc) : ℂ))
        have hr1 : CT.ramIdx hL P z₁ = 2 := (hb P).1.mpr (Or.inr (Or.inl (by simpa using hP)))
        have hev := CT.valAt_and_ramIdx_evalField hL P J hz₁_trans
        rw [← hadjL] at hev
        have hr2 : CT.ramIdx hL P y₂ = 2 := by rw [hev.2, hr1]
        have hval2 : CT.valAt hL P y₂ = some (J.evalDisc (-b) : ℂ) := by
          rw [hev.1, hP, J.evalP1_some_of_norm_lt_one (-b)]
        have hbr := (hc P).1.mp hr2
        rw [hval2] at hbr
        exact hnorm_in c (J.evalDisc (-b)) hc_ne (by simpa using hbr)
    · intro hx
      obtain ⟨P, hP⟩ := CT.exists_place_valAt hL hy₂_trans (some (x : ℂ))
      have hr2 : CT.ramIdx hL P y₂ = 2 := by
        rcases hx with rfl | rfl
        · exact (hc P).1.mpr (Or.inl hP)
        · exact (hc P).1.mpr (Or.inr (Or.inl (by simpa using hP)))
      have hev := CT.valAt_and_ramIdx_evalField hL P J⁻¹ hy₂_trans
      rw [← hadjL_inv] at hev
      have hr1 : CT.ramIdx hL P z₁ = 2 := by rw [hev.2, hr2]
      have hval1 : CT.valAt hL P z₁ = some (J⁻¹.evalDisc x : ℂ) := by
        rw [hev.1, hP, J⁻¹.evalP1_some_of_norm_lt_one x]
      have hbr := (hb P).1.mp hr1
      rw [hval1] at hbr
      have hmem := hnorm_in b (J⁻¹.evalDisc x) hb_ne (by simpa using hbr)
      rcases hmem with h1 | h2
      · left; rw [← h1, DiskAut.evalDisc_evalDisc_inv]
      · right; rw [Set.mem_singleton_iff] at h2 ⊢; rw [← h2, DiskAut.evalDisc_evalDisc_inv]
  exact DiskAut.connector_image_antipodal_ne J hJ b c hsets

/-- Corollary 3.4 remark: exact proof of `Paper/Statements.lean`'s
`corollary_3_4_gap_strict_gt_endpoint`. -/
theorem corollary_3_4_gap_strict_gt_endpoint_proved
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (L : IntermediateField ℂ Ω) (hL : IsFunctionField1 L)
    (a : ℕ+) (w : ChainWord) (hwa : w.Above a)
    (u : Fin (w.len + 1) → L)
    (hu_trans : Transcendental ℂ (u 0))
    (hpower : ∀ j : Fin w.len,
      ((u j.succ : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.succ)) =
        (w.maps j).evalField ((u j.castSucc : Ω) ^ ((w.levels j : ℕ) / w.junctionGcd a j.castSucc))) :
    IntermediateField.adjoin ℂ ({((u 0 : Ω) ^ ((a : ℕ) / w.junctionGcd a 0))} : Set Ω) ≠ L ∧
    IntermediateField.adjoin ℂ
      ({((u (Fin.last w.len) : Ω) ^ ((a : ℕ) / w.junctionGcd a (Fin.last w.len)))} : Set Ω) ≠ L := by
  have hg1 : 1 ≤ CT.genus L hL :=
    (lemma_3_3_gap_genus_and_branch_values_proved CT L hL a w hwa u hu_trans hpower).1
  have hu_all := u_transcendental_all hu_trans hpower
  let y : L := (u 0) ^ ((a : ℕ) / w.junctionGcd a 0)
  let z : L := (u (Fin.last w.len)) ^ ((a : ℕ) / w.junctionGcd a (Fin.last w.len))
  have hy_trans : Transcendental ℂ y :=
    (transcendental_pow_iff (Nat.div_pos (Nat.le_of_dvd a.pos (junctionGcd_zero_dvd_a w a))
      (junctionGcd_pos w a 0))).mpr hu_trans
  have hz_trans : Transcendental ℂ z :=
    (transcendental_pow_iff (Nat.div_pos (Nat.le_of_dvd a.pos (junctionGcd_last_dvd_a w a))
      (junctionGcd_pos w a (Fin.last w.len)))).mpr (hu_all (Fin.last w.len))
  constructor
  · intro hEq
    have hEq' : IntermediateField.adjoin ℂ ({(y : Ω)} : Set Ω) = L := by
      simpa [y] using hEq
    have hg0 := rational_field_genus_zero CT L hL y hy_trans hEq'
    omega
  · intro hEq
    have hEq' : IntermediateField.adjoin ℂ ({(z : Ω)} : Set Ω) = L := by
      simpa [z] using hEq
    have hg0 := rational_field_genus_zero CT L hL z hz_trans hEq'
    omega

end

end MobiusLifts
