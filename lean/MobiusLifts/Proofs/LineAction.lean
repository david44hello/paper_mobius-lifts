/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.CircleLine
public import MobiusLifts.Proofs.CircleLift
public import MobiusLifts.Proofs.AmalgamCore
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Complex Set

namespace MobiusLifts

open CircleLift AmalgamCore

/-! ### Section 1.1: Rotation lifts and `A_Λ ∩ P = ℝ` -/

/-- Proved `prop_rotation_lifts_eq_translations`: every degree-1 lift of a rotation in `P`
is a translation `x ↦ x + t`. -/
theorem prop_rotation_lifts_eq_translations_proved (g : universalCoverPSL2R) :
    (∃ ρ : Circle, ∀ x : ℝ, Real.fourierChar ((g : DiffOmegaPosR) x) = ρ * Real.fourierChar x) ↔
      (g : DiffOmegaPosR) ∈ translationGroup := by
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨t, rfl⟩ := DiffOmegaPosCircle.exists_fourierChar_eq ρ
    have hg_cont : Continuous (g : DiffOmegaPosR) :=
      continuousOn_univ.mp (g : DiffOmegaPosR).analytic.continuousOn
    have hshift_cont : Continuous (fun x : ℝ => x + t) := continuous_id.add continuous_const
    obtain ⟨k, hk⟩ := eq_add_int_of_fourierChar_eq hg_cont hshift_cont (fun x => by
      rw [hρ, AddChar.map_add_eq_mul, mul_comm])
    refine ⟨Multiplicative.ofAdd (t + (k : ℝ)), ?_⟩
    ext x
    change x + (t + (k : ℝ)) = (g : DiffOmegaPosR) x
    rw [hk x]
    ring
  · rintro ⟨t, ht⟩
    refine ⟨Real.fourierChar (Multiplicative.toAdd t), fun x => ?_⟩
    have hx : (translationHom t : DiffOmegaPosR) x = (g : DiffOmegaPosR) x :=
      congrFun (congrArg (fun f : DiffOmegaPosR => (f : ℝ → ℝ)) ht) x
    rw [← hx]
    change Real.fourierChar (x + Multiplicative.toAdd t) =
      Real.fourierChar (Multiplicative.toAdd t) * Real.fourierChar x
    rw [AddChar.map_add_eq_mul, mul_comm]

/-- Proved `prop_real_affine_inter_P`: for every positive real slope subgroup `Λ ≤ ℝ_{>0}`,
the intersection `A_Λ ∩ P` equals the translation subgroup `ℝ`. -/
theorem prop_real_affine_inter_P_proved (Λ : Subgroup PosReal) :
    realAffineGroup Λ ⊓ universalCoverPSL2R = translationGroup := by
  apply le_antisymm
  · intro f ⟨hfA, hfP⟩
    rcases hfA with ⟨lam, t, hA⟩
    rcases hfP with ⟨hper, _⟩
    have h01 := hper 0
    rw [zero_add] at h01
    rw [hA 1, hA 0] at h01
    have hlam : ((lam.1.1 : ℝˣ) : ℝ) = 1 := by linarith
    refine ⟨Multiplicative.ofAdd t, ?_⟩
    ext x
    change x + t = f x
    rw [hA x, hlam, one_mul]
  · rintro f ⟨t, ht⟩
    subst ht
    refine ⟨?_, (translationToP t).2⟩
    refine ⟨1, Multiplicative.toAdd t, fun x => ?_⟩
    change x + Multiplicative.toAdd t = ((1 : ℝˣ) : ℝ) * x + Multiplicative.toAdd t
    simp

/-! ### Section 7 numerical example & Section 8 irrational non-commensurability -/

/-- Proved `example_7_scales_to_levels`. -/
theorem example_7_scales_to_levels_proved :
    let q₁ : ℚ := 1
    let q₂ : ℚ := (2 / 3 : ℚ) * q₁
    let q₃ : ℚ := (2 / 3 : ℚ) * q₂
    let q₄ : ℚ := (9 / 4 : ℚ) * q₃
    q₁ = 1 ∧ q₂ = 2 / 3 ∧ q₃ = 4 / 9 ∧ q₄ = 1 ∧
      (9 : ℚ) * q₁ = 9 ∧ (9 : ℚ) * q₂ = 6 ∧ (9 : ℚ) * q₃ = 4 := by
  norm_num

/-- Proved `prop_8_irrational_no_common_scale`. -/
theorem prop_8_irrational_no_common_scale_proved {q : ℝ} (hq : Irrational q) :
    ¬ ∃ (d : ℝ) (m₁ m₂ : ℤ), 0 < d ∧ d * 1 = (m₁ : ℝ) ∧ d * q = (m₂ : ℝ) := by
  rintro ⟨d, m₁, m₂, hd, h1, h2⟩
  have hm1_eq : d = (m₁ : ℝ) := by linarith
  have hm1_ne : (m₁ : ℝ) ≠ 0 := by linarith
  have hq_rat : ((((m₂ : ℚ) / (m₁ : ℚ)) : ℚ) : ℝ) = q := by
    push_cast
    rw [div_eq_iff hm1_ne, ← hm1_eq]
    linarith
  exact hq ⟨(m₂ : ℚ) / (m₁ : ℚ), hq_rat⟩

/-! ### Section 7: Reduction of Theorem 1.2 (Line action) to Theorem 1.1 (Circle amalgam) -/

private lemma translationHom_injective : Function.Injective translationHom := by
  intro t₁ t₂ h
  have h0 := congrFun (congrArg (fun f : DiffOmegaPosR => (f : ℝ → ℝ)) h) 0
  change 0 + Multiplicative.toAdd t₁ = 0 + Multiplicative.toAdd t₂ at h0
  have hadd : Multiplicative.toAdd t₁ = Multiplicative.toAdd t₂ := by linarith
  exact Multiplicative.toAdd.injective hadd

private lemma lineAmalgamMap_injective (Λ : Subgroup PosRat) (b : Bool) :
    Function.Injective (lineAmalgamMap Λ b) := by
  cases b with
  | false =>
    intro t₁ t₂ h
    exact translationHom_injective (congrArg Subtype.val h)
  | true =>
    intro t₁ t₂ h
    exact translationHom_injective (congrArg Subtype.val h)

private def evalLineFactor (Λ : Subgroup PosRat) : (Σ b : Bool, LineFactor Λ b) → DiffOmegaPosR
  | ⟨false, g⟩ => (g : universalCoverPSL2R).1
  | ⟨true, a⟩ => (a : affineGroup Λ).1

private lemma mem_lineAmalgamMap_range_iff (Λ : Subgroup PosRat) (b : Bool)
    (g : LineFactor Λ b) :
    g ∈ (lineAmalgamMap Λ b).range ↔
      evalLineFactor Λ ⟨b, g⟩ ∈ translationGroup := by
  cases b with
  | false =>
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩; exact ⟨t, Subtype.ext ht⟩
  | true =>
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩; exact ⟨t, Subtype.ext ht⟩

private lemma scaling_one : DiffOmegaPosR.scaling (zero_lt_one : (0 : ℝ) < 1) = 1 := by
  ext x; simp

private lemma scaling_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    DiffOmegaPosR.scaling (mul_pos ha hb) = DiffOmegaPosR.scaling ha * DiffOmegaPosR.scaling hb := by
  ext x
  simp [DiffOmegaPosR.coe_mul, mul_assoc]

private lemma scaling_inv {a : ℝ} (ha : 0 < a) :
    (DiffOmegaPosR.scaling ha)⁻¹ = DiffOmegaPosR.scaling (inv_pos.mpr ha) := by
  apply mul_left_cancel (a := DiffOmegaPosR.scaling ha)
  rw [mul_inv_cancel, ← scaling_mul]
  ext x
  simp [ha.ne']

private lemma scaling_inv_apply {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (DiffOmegaPosR.scaling ha)⁻¹ x = a⁻¹ * x := rfl

private lemma posRat_real_pos (q : PosRat) : (0 : ℝ) < (((q : ℚˣ) : ℚ) : ℝ) := by
  exact_mod_cast posRat_pos q

private lemma exists_bound_sub_id (g : universalCoverPSL2R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |(g : DiffOmegaPosR) x - x| ≤ C := by
  have hg_per : ∀ x : ℝ, (g : DiffOmegaPosR) (x + 1) = (g : DiffOmegaPosR) x + 1 := g.2.1
  have hg_cont : Continuous (fun x : ℝ => |(g : DiffOmegaPosR) x - x|) :=
    ((continuousOn_univ.mp (g : DiffOmegaPosR).analytic.continuousOn).sub continuous_id).abs
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont.continuousOn
  refine ⟨|(g : DiffOmegaPosR) x0 - x0|, abs_nonneg _, fun x => ?_⟩
  let y : ℝ := Int.fract x
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
  have hshift : (g : DiffOmegaPosR) x - x = (g : DiffOmegaPosR) y - y := by
    have hx_eq : x = y + (Int.floor x : ℤ) := (Int.fract_add_floor x).symm
    conv_lhs => rw [hx_eq]
    rw [add_int_of_add_one hg_per]
    ring
  rw [hshift]
  exact hmax hy

private lemma prod_scaled_P_bounded (ps : List (PosRat × universalCoverPSL2R)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ,
        |(ps.map (fun p => DiffOmegaPosR.scaling (posRat_real_pos p.1) *
            (p.2 : DiffOmegaPosR))).prod x -
          (ps.map (fun p => (((p.1 : ℚˣ) : ℚ) : ℝ))).prod * x| ≤ C := by
  induction ps with
  | nil =>
    refine ⟨0, le_rfl, fun x => by simp⟩
  | cons p tl ih =>
    rcases ih with ⟨C_tl, hC_tl, htl⟩
    obtain ⟨C_g, hC_g, hg⟩ := exists_bound_sub_id p.2
    let lam : ℝ := (((p.1 : ℚˣ) : ℚ) : ℝ)
    have hlam : 0 < lam := posRat_real_pos p.1
    refine ⟨lam * (C_g + C_tl), by positivity, fun x => ?_⟩
    simp only [List.map_cons, List.prod_cons, DiffOmegaPosR.coe_mul, DiffOmegaPosR.scaling_apply]
    set F := (tl.map (fun q => DiffOmegaPosR.scaling (posRat_real_pos q.1) *
        (q.2 : DiffOmegaPosR))).prod
    set s := (tl.map (fun q => (((q.1 : ℚˣ) : ℚ) : ℝ))).prod
    have hstep :
        lam * (p.2 : DiffOmegaPosR) (F x) - lam * s * x =
          lam * (((p.2 : DiffOmegaPosR) (F x) - F x) + (F x - s * x)) := by
      ring
    rw [hstep, abs_mul, abs_of_pos hlam]
    have htri : |((p.2 : DiffOmegaPosR) (F x) - F x) + (F x - s * x)| ≤ C_g + C_tl :=
      (abs_add_le _ _).trans (add_le_add (hg (F x)) (htl x))
    exact mul_le_mul_of_nonneg_left htri hlam.le

private lemma prod_posRat_eq_one_of_prod_eq_one (ps : List (PosRat × universalCoverPSL2R))
    (hprod : (ps.map (fun p => DiffOmegaPosR.scaling (posRat_real_pos p.1) *
      (p.2 : DiffOmegaPosR))).prod = 1) :
    (ps.map (fun p => ((p.1 : ℚˣ) : ℚ))).prod = 1 := by
  obtain ⟨C, hC, hbd⟩ := prod_scaled_P_bounded ps
  have hreal : (ps.map (fun p => (((p.1 : ℚˣ) : ℚ) : ℝ))).prod = 1 := by
    by_contra hne
    set s := (ps.map (fun p => (((p.1 : ℚˣ) : ℚ) : ℝ))).prod
    have hdiff : |1 - s| > 0 := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    let x : ℝ := (C + 1) / |1 - s|
    have hx := hbd x
    rw [hprod, DiffOmegaPosR.coe_one] at hx
    have h1 : x - s * x = (1 - s) * x := by ring
    rw [h1, abs_mul] at hx
    have hx_pos : 0 ≤ x := by positivity
    rw [abs_of_nonneg hx_pos] at hx
    have hmul : |1 - s| * x = C + 1 := by
      dsimp [x]
      field_simp [hdiff.ne']
    rw [hmul] at hx
    linarith
  have hcast : (((ps.map (fun p => ((p.1 : ℚˣ) : ℚ))).prod : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
    rw [Rat.cast_list_prod, List.map_map]
    simpa [Function.comp_def] using hreal
  exact_mod_cast hcast

private lemma extract_alternating_pairs (Λ : Subgroup PosRat)
    (l : List (Σ b : Bool, LineFactor Λ b))
    (hne_nil : l ≠ [])
    (hchain : l.IsChain (fun a b => a.1 ≠ b.1))
    (hhead : (l.head hne_nil).1 = true)
    (hlast : (l.getLast hne_nil).1 = false)
    (hred : ∀ p ∈ l, p.2 ∉ (lineAmalgamMap Λ p.1).range) :
    ∃ pairs : List (affineGroup Λ × universalCoverPSL2R),
      pairs ≠ [] ∧
      (∀ pg ∈ pairs, (pg.1 : DiffOmegaPosR) ∉ translationGroup ∧
        (pg.2 : DiffOmegaPosR) ∉ translationGroup) ∧
      (pairs.map (fun pg => (pg.1 : DiffOmegaPosR) * (pg.2 : DiffOmegaPosR))).prod =
        (l.map (evalLineFactor Λ)).prod := by
  match l with
  | [] => exact absurd rfl hne_nil
  | [x] =>
    simp only [List.head_cons, List.getLast_singleton] at hhead hlast
    rw [hhead] at hlast
    cases hlast
  | x :: y :: rest =>
    rcases x with ⟨bx, gx⟩
    rcases y with ⟨by_, gy⟩
    simp only [List.head_cons] at hhead
    subst bx
    have hxy : true ≠ by_ := (List.isChain_cons_cons.mp hchain).1
    have hby : by_ = false := by cases by_ <;> simp_all
    subst by_
    let gx' : affineGroup Λ := gx
    let gy' : universalCoverPSL2R := gy
    have hgx_not : (gx' : DiffOmegaPosR) ∉ translationGroup :=
      (mem_lineAmalgamMap_range_iff Λ true gx).not.mp (hred _ (List.mem_cons_self ..))
    have hgy_not : (gy' : DiffOmegaPosR) ∉ translationGroup :=
      (mem_lineAmalgamMap_range_iff Λ false gy).not.mp
        (hred _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    cases rest with
    | nil =>
      refine ⟨[(gx', gy')], by simp, ?_, by simp [evalLineFactor, gx', gy']⟩
      intro pg hpg
      simp only [List.mem_singleton] at hpg
      subst hpg
      exact ⟨hgx_not, hgy_not⟩
    | cons z rest' =>
      have hchain_tl : (⟨false, gy⟩ :: z :: rest').IsChain (fun a b => a.1 ≠ b.1) :=
        (List.isChain_cons_cons.mp hchain).2
      have hchain_z : (z :: rest').IsChain (fun a b => a.1 ≠ b.1) :=
        (List.isChain_cons_cons.mp hchain_tl).2
      have hz_true : z.1 = true := by
        have hne_yz : false ≠ z.1 := (List.isChain_cons_cons.mp hchain_tl).1
        cases hz1 : z.1 <;> simp_all
      have hlast_z : ((z :: rest').getLast (List.cons_ne_nil z rest')).1 = false := by
        simpa [List.getLast_cons (List.cons_ne_nil z rest')] using hlast
      have hred_z : ∀ p ∈ z :: rest', p.2 ∉ (lineAmalgamMap Λ p.1).range := fun p hp =>
        hred p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      obtain ⟨pairs_tl, _, htl_not, htl_prod⟩ :=
        extract_alternating_pairs Λ (z :: rest') (List.cons_ne_nil z rest')
          hchain_z (by simpa using hz_true) hlast_z hred_z
      refine ⟨(gx', gy') :: pairs_tl, List.cons_ne_nil _ _, ?_, ?_⟩
      · intro pg hpg
        rcases List.mem_cons.mp hpg with rfl | hpg'
        · exact ⟨hgx_not, hgy_not⟩
        · exact htl_not pg hpg'
      · simp only [List.map_cons, List.prod_cons, htl_prod, evalLineFactor, gx', gy', mul_assoc]
termination_by l.length

private lemma descendToCircle_one :
    descendToCircle (1 : DiffOmegaPosR) (fun _ => rfl) = 1 := by
  apply DiffOmegaPosCircle.ext
  apply Equiv.ext
  intro v
  obtain ⟨x, rfl⟩ := DiffOmegaPosCircle.exists_fourierChar_eq v
  exact descendToCircle_fourier (1 : DiffOmegaPosR) (fun _ => rfl) x

private lemma descendToCircle_mul (F G : DiffOmegaPosR)
    (hF : ∀ x : ℝ, F (x + 1) = F x + 1) (hG : ∀ x : ℝ, G (x + 1) = G x + 1) :
    descendToCircle (F * G) (fun x => by simp [DiffOmegaPosR.coe_mul, hG, hF]) =
      descendToCircle F hF * descendToCircle G hG := by
  apply DiffOmegaPosCircle.ext
  apply Equiv.ext
  intro v
  obtain ⟨x, rfl⟩ := DiffOmegaPosCircle.exists_fourierChar_eq v
  change descendToCircle (F * G) _ (Real.fourierChar x) =
    descendToCircle F hF (descendToCircle G hG (Real.fourierChar x))
  rw [descendToCircle_fourier G hG x, descendToCircle_fourier F hF (G x)]
  exact descendToCircle_fourier (F * G) (fun x => by simp [DiffOmegaPosR.coe_mul, hG, hF]) x

private lemma list_prod_add_one (L : List { F : DiffOmegaPosR // ∀ x : ℝ, F (x + 1) = F x + 1 }) :
    ∀ x : ℝ, (L.map Subtype.val).prod (x + 1) = (L.map Subtype.val).prod x + 1 := by
  induction L with
  | nil => intro x; rfl
  | cons a tl ih =>
    intro x
    simp only [List.map_cons, List.prod_cons, DiffOmegaPosR.coe_mul]
    rw [ih, a.2]

private lemma descendToCircle_list_prod (L : List { F : DiffOmegaPosR // ∀ x : ℝ, F (x + 1) = F x + 1 }) :
    descendToCircle (L.map Subtype.val).prod (list_prod_add_one L) =
      (L.map (fun F => descendToCircle F.1 F.2)).prod := by
  induction L with
  | nil => exact descendToCircle_one
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [descendToCircle_mul a.1 (tl.map Subtype.val).prod a.2 (list_prod_add_one tl), ih]

/-- Proved `theorem_1_2_line_action_of_circle`: for every positive rational slope subgroup
`Λ ≤ ℚ_{>0}`, `P ∗_ℝ A_Λ → Diff^ω_+(ℝ)` is injective given Theorem 1.1. -/
theorem theorem_1_2_line_action_of_circle_proved (hCircle : Function.Injective circleAmalgamHom)
    (Λ : Subgroup PosRat) :
    Function.Injective (lineAmalgamHom Λ) := by
  by_contra hnot
  have hof : ∀ b : Bool, Function.Injective ((lineAmalgamHom Λ).comp
      (Monoid.PushoutI.of (φ := lineAmalgamMap Λ) b)) := by
    intro b
    cases b with
    | false =>
      intro x y h
      exact Subtype.ext h
    | true =>
      intro x y h
      exact Subtype.ext h
  have hbase : Function.Injective ((lineAmalgamHom Λ).comp
      (Monoid.PushoutI.base (lineAmalgamMap Λ))) := by
    intro t₁ t₂ h
    exact translationHom_injective h
  obtain ⟨l, h0, hl_ge2, hl_chain, hl_red, hl_cyc, hl_prod⟩ :=
    exists_cyclically_reduced_of_not_injective (lineAmalgamMap_injective Λ)
      (lineAmalgamHom Λ) hof hbase hnot
  -- Helper to evaluate a letter in DiffOmegaPosR
  let evalL : (Σ b : Bool, LineFactor Λ b) → DiffOmegaPosR := evalLineFactor Λ
  have heval_of : ∀ p : Σ b : Bool, LineFactor Λ b,
      lineAmalgamHom Λ (Monoid.PushoutI.of (φ := lineAmalgamMap Λ) p.1 p.2) = evalL p := by
    rintro ⟨b, g⟩
    cases b <;> rfl
  have hl_eval : translationHom h0 * (l.map evalL).prod = 1 := by
    have h1 : lineAmalgamHom Λ (Monoid.PushoutI.base (lineAmalgamMap Λ) h0 *
        (l.map (fun p => Monoid.PushoutI.of (φ := lineAmalgamMap Λ) p.1 p.2)).prod) =
        translationHom h0 * (l.map evalL).prod := by
      rw [map_mul, map_list_prod, List.map_map]
      congr 1
      congr 1
      apply List.map_congr_left
      intro p _
      exact heval_of p
    rw [← h1]
    exact hl_prod
  -- Fold `h0` into the head of `l`
  cases l with
  | nil => simp at hl_ge2
  | cons p0 rest =>
    let p0' : Σ b : Bool, LineFactor Λ b := ⟨p0.1, lineAmalgamMap Λ p0.1 h0 * p0.2⟩
    let l1 : List (Σ b : Bool, LineFactor Λ b) := p0' :: rest
    have hl1_ne : l1 ≠ [] := List.cons_ne_nil _ _
    have hl1_ge2 : 2 ≤ l1.length := hl_ge2
    have hl1_chain : l1.IsChain (fun a b => a.1 ≠ b.1) := by
      cases rest with
      | nil => simp at hl_ge2
      | cons q rest' =>
        rw [List.isChain_cons_cons] at hl_chain ⊢
        exact ⟨hl_chain.1, hl_chain.2⟩
    have hl1_red : ∀ p ∈ l1, p.2 ∉ (lineAmalgamMap Λ p.1).range := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · intro ⟨t, ht⟩
        apply hl_red p0 (List.mem_cons_self ..)
        refine ⟨h0⁻¹ * t, ?_⟩
        rw [map_mul, map_inv]
        have : lineAmalgamMap Λ p0.1 h0 * p0.2 = lineAmalgamMap Λ p0.1 t := ht.symm
        calc (lineAmalgamMap Λ p0.1 h0)⁻¹ * lineAmalgamMap Λ p0.1 t
            = (lineAmalgamMap Λ p0.1 h0)⁻¹ * (lineAmalgamMap Λ p0.1 h0 * p0.2) := by rw [← this]
          _ = p0.2 := by group
      · exact hl_red p (List.mem_cons_of_mem _ hp')
    have hl1_cyc : (l1.head hl1_ne).1 ≠ (l1.getLast hl1_ne).1 := by
      have hrest_ne : rest ≠ [] := by
        intro h; rw [h] at hl_ge2; simp at hl_ge2
      have hgl1 : l1.getLast hl1_ne = (p0 :: rest).getLast (List.cons_ne_nil _ _) := by
        simp [l1, List.getLast_cons hrest_ne]
      rw [hgl1]
      exact hl_cyc (List.cons_ne_nil _ _)
    have hl1_prod : (l1.map evalL).prod = 1 := by
      have hp0'_eval : evalL p0' = translationHom h0 * evalL p0 := by
        rcases p0 with ⟨b, g⟩
        cases b <;> rfl
      simp only [l1, List.map_cons, List.prod_cons, hp0'_eval, mul_assoc]
      simpa [List.map_cons, List.prod_cons, mul_assoc] using hl_eval
    -- Ensure the list starts with `true` (affine) and ends with `false` (P)
    have hex_aligned : ∃ L : List (Σ b : Bool, LineFactor Λ b),
        ∃ hL_ne : L ≠ [],
          L.IsChain (fun a b => a.1 ≠ b.1) ∧
          (L.head hL_ne).1 = true ∧
          (L.getLast hL_ne).1 = false ∧
          (∀ p ∈ L, p.2 ∉ (lineAmalgamMap Λ p.1).range) ∧
          (L.map evalL).prod = 1 := by
      cases hhd : (l1.head hl1_ne).1 with
      | true =>
        have hgl : (l1.getLast hl1_ne).1 = false := by
          cases h : (l1.getLast hl1_ne).1 <;> simp_all
        exact ⟨l1, hl1_ne, hl1_chain, hhd, hgl, hl1_red, hl1_prod⟩
      | false =>
        have hp0f : p0'.1 = false := hhd
        rcases rest with _ | ⟨q, rest'⟩
        · simp [l1] at hl1_ge2
        · let L : List (Σ b : Bool, LineFactor Λ b) := (q :: rest') ++ [p0']
          have hL_ne : L ≠ [] := by simp [L]
          have hq_true : q.1 = true := by
            have h1 : p0'.1 ≠ q.1 := (List.isChain_cons_cons.mp hl1_chain).1
            cases hq1 : q.1 <;> simp_all
          have hgl_true : ((q :: rest').getLast (List.cons_ne_nil _ _)).1 = true := by
            have h1 : (l1.getLast hl1_ne).1 = ((q :: rest').getLast (List.cons_ne_nil _ _)).1 := by
              simp [l1, List.getLast_cons (List.cons_ne_nil q rest')]
            rw [← h1]
            cases h : (l1.getLast hl1_ne).1 <;> simp_all
          have hchain_q : (q :: rest').IsChain (fun a b => a.1 ≠ b.1) :=
            (List.isChain_cons_cons.mp hl1_chain).2
          have hL_chain : L.IsChain (fun a b => a.1 ≠ b.1) := by
            rw [List.isChain_append]
            refine ⟨hchain_q, by simp, ?_⟩
            intro x hx y hy
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil q rest'), Option.mem_some_iff] at hx
            rw [List.head?_cons, Option.mem_some_iff] at hy
            subst hx; subst hy
            rw [hgl_true, hp0f]
            decide
          have hL_head : (L.head hL_ne).1 = true := by simpa [L] using hq_true
          have hL_last : (L.getLast hL_ne).1 = false := by
            simpa [L, List.getLast_append_singleton] using hp0f
          have hL_red : ∀ p ∈ L, p.2 ∉ (lineAmalgamMap Λ p.1).range := by
            intro p hp
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hl1_red p (by simp [l1, hp])
            · exact hl1_red p0' (List.mem_cons_self ..)
          have hL_prod : (L.map evalL).prod = 1 := by
            have h1 : evalL p0' * ((q :: rest').map evalL).prod = 1 := by
              simpa [l1] using hl1_prod
            have h2 : ((q :: rest').map evalL).prod * evalL p0' = 1 := by
              calc ((q :: rest').map evalL).prod * evalL p0'
                  = (evalL p0')⁻¹ * (evalL p0' * ((q :: rest').map evalL).prod) * evalL p0' := by group
                _ = (evalL p0')⁻¹ * 1 * evalL p0' := by rw [h1]
                _ = 1 := by group
            simpa [L, List.map_append, List.prod_append, mul_assoc] using h2
          exact ⟨L, hL_ne, hL_chain, hL_head, hL_last, hL_red, hL_prod⟩
    rcases hex_aligned with ⟨L, hL_ne, hL_chain, hL_head, hL_last, hL_red, hL_prod⟩
    obtain ⟨pairs, hpairs_ne, hpairs_not, hpairs_prod⟩ :=
      extract_alternating_pairs Λ L hL_ne hL_chain hL_head hL_last hL_red
    have hpairs_eq1 : (pairs.map (fun pg => (pg.1 : DiffOmegaPosR) * (pg.2 : DiffOmegaPosR))).prod = 1 :=
      hpairs_prod.trans hL_prod
    -- Absorb each affine translation into the adjacent P-element:
    -- `a(x) = λ * x + t = scaling λ (x + t/λ)`, so `a * g = scaling λ * (T_{t/λ} * g)`
    have hex_pure : ∃ ps : List (PosRat × universalCoverPSL2R),
        ps ≠ [] ∧
        (∀ p ∈ ps, p.1 ≠ 1 ∧ (p.2 : DiffOmegaPosR) ∉ translationGroup) ∧
        (ps.map (fun p => DiffOmegaPosR.scaling (posRat_real_pos p.1) *
          (p.2 : DiffOmegaPosR))).prod = 1 := by
      have hfactor : ∀ pg : affineGroup Λ × universalCoverPSL2R,
          (pg.1 : DiffOmegaPosR) ∉ translationGroup →
          (pg.2 : DiffOmegaPosR) ∉ translationGroup →
          ∃ p : PosRat × universalCoverPSL2R,
            p.1 ≠ 1 ∧ (p.2 : DiffOmegaPosR) ∉ translationGroup ∧
            DiffOmegaPosR.scaling (posRat_real_pos p.1) * (p.2 : DiffOmegaPosR) =
              (pg.1 : DiffOmegaPosR) * (pg.2 : DiffOmegaPosR) := by
        rintro ⟨a, g⟩ ha_not hg_not
        rcases a.2 with ⟨lam, t, ha_eq⟩
        have hlam_ne1 : lam.1 ≠ 1 := by
          intro h1
          apply ha_not
          refine ⟨Multiplicative.ofAdd t, ?_⟩
          ext x
          change x + t = (a : DiffOmegaPosR) x
          rw [ha_eq x, h1]
          simp
        have hlam_pos : (0 : ℝ) < (((lam.1 : ℚˣ) : ℚ) : ℝ) := posRat_real_pos lam.1
        let c : ℝ := t / (((lam.1 : ℚˣ) : ℚ) : ℝ)
        let g' : universalCoverPSL2R := translationToP (Multiplicative.ofAdd c) * g
        have hg'_not : (g' : DiffOmegaPosR) ∉ translationGroup := by
          intro ⟨u, hu⟩
          apply hg_not
          refine ⟨Multiplicative.ofAdd (-c) * u, ?_⟩
          rw [map_mul]
          have h1 : (g' : DiffOmegaPosR) = translationHom (Multiplicative.ofAdd c) * (g : DiffOmegaPosR) := rfl
          have h2 : translationHom (Multiplicative.ofAdd (-c)) * translationHom (Multiplicative.ofAdd c) = 1 := by
            rw [← map_mul]; simp
          calc translationHom (Multiplicative.ofAdd (-c)) * translationHom u
              = translationHom (Multiplicative.ofAdd (-c)) * (g' : DiffOmegaPosR) := by rw [hu]
            _ = (translationHom (Multiplicative.ofAdd (-c)) * translationHom (Multiplicative.ofAdd c)) *
                  (g : DiffOmegaPosR) := by rw [h1, mul_assoc]
            _ = (g : DiffOmegaPosR) := by rw [h2, one_mul]
        refine ⟨(lam.1, g'), hlam_ne1, hg'_not, ?_⟩
        ext x
        simp only [DiffOmegaPosR.coe_mul, DiffOmegaPosR.scaling_apply]
        rw [ha_eq ((g : DiffOmegaPosR) x)]
        change (((lam.1 : ℚˣ) : ℚ) : ℝ) * ((g : DiffOmegaPosR) x + c) =
          (((lam.1 : ℚˣ) : ℚ) : ℝ) * (g : DiffOmegaPosR) x + t
        dsimp [c]
        field_simp [hlam_pos.ne']
      -- Lift pointwise factoring across `pairs`
      have hlist : ∀ ps0 : List (affineGroup Λ × universalCoverPSL2R),
          (∀ pg ∈ ps0, (pg.1 : DiffOmegaPosR) ∉ translationGroup ∧
            (pg.2 : DiffOmegaPosR) ∉ translationGroup) →
          ∃ ps : List (PosRat × universalCoverPSL2R),
            ps.length = ps0.length ∧
            (∀ p ∈ ps, p.1 ≠ 1 ∧ (p.2 : DiffOmegaPosR) ∉ translationGroup) ∧
            (ps.map (fun p => DiffOmegaPosR.scaling (posRat_real_pos p.1) *
              (p.2 : DiffOmegaPosR))).prod =
            (ps0.map (fun pg => (pg.1 : DiffOmegaPosR) * (pg.2 : DiffOmegaPosR))).prod := by
        intro ps0
        induction ps0 with
        | nil => intro _; exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
        | cons pg tl ih =>
          intro hnot_all
          have hpg := hnot_all pg (List.mem_cons_self ..)
          obtain ⟨p, hp1, hp2, hp_eq⟩ := hfactor pg hpg.1 hpg.2
          obtain ⟨ps_tl, hlen_tl, htl_good, htl_eq⟩ :=
            ih (fun q hq => hnot_all q (List.mem_cons_of_mem _ hq))
          refine ⟨p :: ps_tl, by simp [hlen_tl], ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨hp1, hp2⟩
            · exact htl_good q hq'
          · simp only [List.map_cons, List.prod_cons, hp_eq, htl_eq]
      obtain ⟨ps, hlen, hgood, hpeq⟩ := hlist pairs hpairs_not
      refine ⟨ps, ?_, hgood, hpeq.trans hpairs_eq1⟩
      intro hnil
      rw [hnil] at hlen
      exact hpairs_ne (List.eq_nil_of_length_eq_zero hlen.symm)
    rcases hex_pure with ⟨ps, hps_ne, hps_good, hps_prod⟩
    -- Re-index `ps.reverse` as `Fin r` so `List.ofFn.reverse` matches `ps`
    let psRev := ps.reverse
    let r : ℕ := psRev.length
    have hr_pos : 0 < r := List.length_pos_of_ne_nil (by simpa [psRev] using hps_ne)
    let lamF : Fin r → PosRat := fun j => (psRev[j.1]'j.2).1
    let gF : Fin r → universalCoverPSL2R := fun j => (psRev[j.1]'j.2).2
    have hlamF_ne1 : ∀ j : Fin r, lamF j ≠ 1 := fun j =>
      (hps_good (psRev[j.1]'j.2) (List.mem_reverse.mp (List.getElem_mem j.2))).1
    have hgF_not : ∀ j : Fin r, (gF j : DiffOmegaPosR) ∉ translationGroup := fun j =>
      (hps_good (psRev[j.1]'j.2) (List.mem_reverse.mp (List.getElem_mem j.2))).2
    have hofFn_rev :
        (List.ofFn (fun j : Fin r =>
          DiffOmegaPosR.scaling (posRat_real_pos (lamF j)) * (gF j : DiffOmegaPosR))).reverse =
        ps.map (fun p => DiffOmegaPosR.scaling (posRat_real_pos p.1) * (p.2 : DiffOmegaPosR)) := by
      have h1 : List.ofFn (fun j : Fin r =>
          DiffOmegaPosR.scaling (posRat_real_pos (lamF j)) * (gF j : DiffOmegaPosR)) =
          psRev.map (fun p => DiffOmegaPosR.scaling (posRat_real_pos p.1) * (p.2 : DiffOmegaPosR)) := by
        apply List.ext_getElem
        · simp [r]
        · intro i h1 h2
          simp [lamF, gF]
      rw [h1, ← List.map_reverse, List.reverse_reverse]
    have hprod_rev :
        (List.ofFn (fun j : Fin r =>
          DiffOmegaPosR.scaling (posRat_real_pos (lamF j)) * (gF j : DiffOmegaPosR))).reverse.prod = 1 := by
      rw [hofFn_rev]
      exact hps_prod
    have hlam_prod_one : (List.ofFn (fun j : Fin r => ((lamF j : ℚˣ) : ℚ))).reverse.prod = 1 := by
      have h1 : (List.ofFn (fun j : Fin r => ((lamF j : ℚˣ) : ℚ))).reverse =
          ps.map (fun p => ((p.1 : ℚˣ) : ℚ)) := by
        have h2 : List.ofFn (fun j : Fin r => ((lamF j : ℚˣ) : ℚ)) =
            psRev.map (fun p => ((p.1 : ℚˣ) : ℚ)) := by
          apply List.ext_getElem
          · simp [r]
          · intro i h1 h2; simp [lamF]
        rw [h2, ← List.map_reverse, List.reverse_reverse]
      rw [h1]
      exact prod_posRat_eq_one_of_prod_eq_one ps hps_prod
    -- Cumulative scales `q k = ∏_{j < k} λ_j`
    let q : ∀ k : ℕ, k ≤ r → ℚ := fun k hk =>
      (List.ofFn (fun j : Fin k => ((lamF ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℚˣ) : ℚ))).reverse.prod
    have hq_pos : ∀ (k : ℕ) (hk : k ≤ r), 0 < q k hk := by
      intro k hk
      dsimp [q]
      apply List.prod_pos
      intro x hx
      rw [List.mem_reverse, List.mem_ofFn] at hx
      rcases hx with ⟨j, rfl⟩
      exact posRat_pos _
    have hq_r_pos : ∀ (k : ℕ) (hk : k ≤ r), (0 : ℝ) < (q k hk : ℝ) := fun k hk => by
      exact_mod_cast hq_pos k hk
    have hq_zero : q 0 (Nat.zero_le r) = 1 := by simp [q]
    have hq_succ : ∀ (k : ℕ) (hk : k < r),
        q (k + 1) hk = ((lamF ⟨k, hk⟩ : ℚˣ) : ℚ) * q k (Nat.le_of_lt hk) := by
      intro k hk
      dsimp [q]
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
      rfl
    have hq_last : q r (le_refl r) = 1 := by
      simpa [q] using hlam_prod_one
    -- Telescoping identity:
    -- `(ofFn (fun j : Fin k => S_{λ_j} * g_j)).reverse.prod = S_{q k} * (ofFn (fun j : Fin k => S_{q j}⁻¹ * g_j * S_{q j})).reverse.prod`
    have htelescope : ∀ (k : ℕ) (hk : k ≤ r),
        (List.ofFn (fun j : Fin k =>
          DiffOmegaPosR.scaling (posRat_real_pos (lamF ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) *
            (gF ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : DiffOmegaPosR))).reverse.prod =
        DiffOmegaPosR.scaling (hq_r_pos k hk) *
        (List.ofFn (fun j : Fin k =>
          (DiffOmegaPosR.scaling (hq_r_pos j.1 (le_trans (Nat.le_of_lt j.2) hk)))⁻¹ *
            (gF ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : DiffOmegaPosR) *
            DiffOmegaPosR.scaling (hq_r_pos j.1 (le_trans (Nat.le_of_lt j.2) hk)))).reverse.prod := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil, mul_one]
        ext x
        simp [hq_zero]
      | succ k ih =>
        intro hk
        have hkl : k < r := hk
        have hkle : k ≤ r := Nat.le_of_lt hk
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.prod_cons]
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.prod_cons]
        have ih' := ih hkle
        simp only [Fin.val_castSucc, Fin.val_last] at *
        rw [ih']
        have hsc : DiffOmegaPosR.scaling (hq_r_pos (k + 1) hk) *
            (DiffOmegaPosR.scaling (hq_r_pos k hkle))⁻¹ =
            DiffOmegaPosR.scaling (posRat_real_pos (lamF ⟨k, hkl⟩)) := by
          rw [scaling_inv, ← scaling_mul]
          ext x
          simp only [DiffOmegaPosR.scaling_apply]
          have hqk : (q (k + 1) hk : ℝ) = (((lamF ⟨k, hkl⟩ : ℚˣ) : ℚ) : ℝ) * (q k hkle : ℝ) := by
            exact_mod_cast hq_succ k hkl
          rw [hqk]
          have hpos : (q k hkle : ℝ) ≠ 0 := (hq_r_pos k hkle).ne'
          field_simp [hpos]
        calc DiffOmegaPosR.scaling (posRat_real_pos (lamF ⟨k, hkl⟩)) *
              (gF ⟨k, hkl⟩ : DiffOmegaPosR) *
              (DiffOmegaPosR.scaling (hq_r_pos k hkle) * _)
            = (DiffOmegaPosR.scaling (hq_r_pos (k + 1) hk) *
                (DiffOmegaPosR.scaling (hq_r_pos k hkle))⁻¹) *
              (gF ⟨k, hkl⟩ : DiffOmegaPosR) *
              (DiffOmegaPosR.scaling (hq_r_pos k hkle) * _) := by rw [hsc]
          _ = DiffOmegaPosR.scaling (hq_r_pos (k + 1) hk) *
              ((DiffOmegaPosR.scaling (hq_r_pos k hkle))⁻¹ *
                (gF ⟨k, hkl⟩ : DiffOmegaPosR) *
                DiffOmegaPosR.scaling (hq_r_pos k hkle) * _) := by group
    have hconj_prod :
        (List.ofFn (fun j : Fin r =>
          (DiffOmegaPosR.scaling (hq_r_pos j.1 (Nat.le_of_lt j.2)))⁻¹ *
            (gF j : DiffOmegaPosR) *
            DiffOmegaPosR.scaling (hq_r_pos j.1 (Nat.le_of_lt j.2)))).reverse.prod = 1 := by
      have h1 := htelescope r (le_refl r)
      have hsc1 : DiffOmegaPosR.scaling (hq_r_pos r (le_refl r)) = 1 := by
        ext x; simp [hq_last]
      rw [hsc1, one_mul] at h1
      rw [← h1]
      exact hprod_rev
    -- Clear denominators of all `q j` (`j : Fin r`) by `d = ∏ j, (q j).den`
    let d : ℕ+ := ⟨∏ j : Fin r, (q j.1 (Nat.le_of_lt j.2)).den,
      Finset.prod_pos (fun j _ => (q j.1 (Nat.le_of_lt j.2)).pos)⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
    have hm_exists : ∀ j : Fin r, ∃ m : ℕ+, ((m : ℕ) : ℚ) = ((d : ℕ) : ℚ) * q j.1 (Nat.le_of_lt j.2) := by
      intro j
      set rj : ℚ := q j.1 (Nat.le_of_lt j.2)
      have hrj_pos : 0 < rj := hq_pos j.1 (Nat.le_of_lt j.2)
      have hnum_pos : 0 < rj.num := Rat.num_pos.mpr hrj_pos
      have hdvd : rj.den ∣ (d : ℕ) :=
        Finset.dvd_prod_of_mem (fun k : Fin r => (q k.1 (Nat.le_of_lt k.2)).den) (Finset.mem_univ j)
      obtain ⟨c, hc⟩ := hdvd
      have hc_pos : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | hpos
        · simp at hc
        · exact hpos
      let m_nat : ℕ := c * rj.num.toNat
      have hm_pos : 0 < m_nat := Nat.mul_pos hc_pos (by omega)
      refine ⟨⟨m_nat, hm_pos⟩, ?_⟩
      have hrj_eq : rj = (rj.num : ℚ) / (rj.den : ℚ) := (Rat.num_div_den rj).symm
      have hden_ne : (rj.den : ℚ) ≠ 0 := by exact_mod_cast rj.den_nz
      have hnum_eq : ((rj.num.toNat : ℕ) : ℚ) = (rj.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
      change ((c * rj.num.toNat : ℕ) : ℚ) = ((d : ℕ) : ℚ) * rj
      calc ((c * rj.num.toNat : ℕ) : ℚ)
          = (c : ℚ) * (rj.num : ℚ) := by rw [Nat.cast_mul, hnum_eq]
        _ = ((rj.den : ℚ) * (c : ℚ)) * ((rj.num : ℚ) / (rj.den : ℚ)) := by field_simp [hden_ne]
        _ = ((d : ℕ) : ℚ) * rj := by rw [hc, Nat.cast_mul, ← hrj_eq]
    let ms : Fin r → ℕ+ := fun j => (hm_exists j).choose
    have hms_rat : ∀ j : Fin r, ((ms j : ℕ) : ℚ) = ((d : ℕ) : ℚ) * q j.1 (Nat.le_of_lt j.2) :=
      fun j => (hm_exists j).choose_spec
    have hms_real : ∀ j : Fin r, ((ms j : ℕ) : ℝ) = (d : ℝ) * (q j.1 (Nat.le_of_lt j.2) : ℝ) :=
      fun j => by exact_mod_cast hms_rat j
    have hms_pos : ∀ j : Fin r, (0 : ℝ) < ((ms j : ℕ) : ℝ) := fun j => by exact_mod_cast (ms j).pos
    -- Conjugate the product by `S_d` to get `∏ (S_{m_j}⁻¹ * g_j * S_{m_j}) = 1`
    let hR : Fin r → DiffOmegaPosR := fun j =>
      (DiffOmegaPosR.scaling (hms_pos j))⁻¹ * (gF j : DiffOmegaPosR) *
        DiffOmegaPosR.scaling (hms_pos j)
    have hhR_eq : ∀ j : Fin r,
        hR j = (DiffOmegaPosR.scaling hd_pos)⁻¹ *
          ((DiffOmegaPosR.scaling (hq_r_pos j.1 (Nat.le_of_lt j.2)))⁻¹ *
            (gF j : DiffOmegaPosR) *
            DiffOmegaPosR.scaling (hq_r_pos j.1 (Nat.le_of_lt j.2))) *
          DiffOmegaPosR.scaling hd_pos := by
      intro j
      have hsm : DiffOmegaPosR.scaling (hms_pos j) =
          DiffOmegaPosR.scaling (hq_r_pos j.1 (Nat.le_of_lt j.2)) *
            DiffOmegaPosR.scaling hd_pos := by
        ext x
        simp only [DiffOmegaPosR.coe_mul, DiffOmegaPosR.scaling_apply, hms_real j]
        ring
      dsimp [hR]
      rw [hsm, mul_inv_rev]
      group
    have hhR_prod : (List.ofFn hR).reverse.prod = 1 := by
      let conjD : DiffOmegaPosR →* DiffOmegaPosR := MulAut.conj (DiffOmegaPosR.scaling hd_pos)⁻¹
      have hconj_apply : ∀ F : DiffOmegaPosR,
          conjD F = (DiffOmegaPosR.scaling hd_pos)⁻¹ * F * DiffOmegaPosR.scaling hd_pos := by
        intro F; simp [conjD]
      have hmap : (List.ofFn hR).reverse =
          ((List.ofFn (fun j : Fin r =>
            (DiffOmegaPosR.scaling (hq_r_pos j.1 (Nat.le_of_lt j.2)))⁻¹ *
              (gF j : DiffOmegaPosR) *
              DiffOmegaPosR.scaling (hq_r_pos j.1 (Nat.le_of_lt j.2)))).reverse).map conjD := by
        rw [List.map_reverse, List.map_ofFn]
        apply congrArg List.reverse
        apply congrArg List.ofFn
        funext j
        exact (hhR_eq j).trans (hconj_apply _).symm
      rw [hmap, ← map_list_prod, hconj_prod, map_one]
    -- Each `hR j` is 1-periodic and descends to `liftGroup (ms j) \ rotationGroup`
    have hhR_per : ∀ (j : Fin r) (x : ℝ), hR j (x + 1) = hR j x + 1 := by
      intro j x
      have hmul : (hR j : ℝ → ℝ) x = ((ms j : ℕ) : ℝ)⁻¹ * (gF j : DiffOmegaPosR) (((ms j : ℕ) : ℝ) * x) := by
        change (DiffOmegaPosR.scaling (hms_pos j))⁻¹ ((gF j : DiffOmegaPosR) (((ms j : ℕ) : ℝ) * x)) = _
        exact scaling_inv_apply (hms_pos j) _
      have hmul1 : (hR j : ℝ → ℝ) (x + 1) =
          ((ms j : ℕ) : ℝ)⁻¹ * (gF j : DiffOmegaPosR) (((ms j : ℕ) : ℝ) * (x + 1)) := by
        change (DiffOmegaPosR.scaling (hms_pos j))⁻¹ ((gF j : DiffOmegaPosR) (((ms j : ℕ) : ℝ) * (x + 1))) = _
        exact scaling_inv_apply (hms_pos j) _
      rw [hmul, hmul1]
      have hshift : ((ms j : ℕ) : ℝ) * (x + 1) = ((ms j : ℕ) : ℝ) * x + (((ms j : ℕ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [hshift, add_int_of_add_one (gF j).2.1]
      have hm_ne : ((ms j : ℕ) : ℝ) ≠ 0 := (hms_pos j).ne'
      push_cast
      field_simp [hm_ne]
    let fDiff : Fin r → DiffOmegaPosCircle := fun j => descendToCircle (hR j) (hhR_per j)
    have hf_mem : ∀ j : Fin r, fDiff j ∈ liftGroup (ms j) := by
      intro j
      obtain ⟨Mj, hMj⟩ := (gF j).2.2
      refine ⟨Mj, fun v => ?_⟩
      obtain ⟨x, rfl⟩ := DiffOmegaPosCircle.exists_fourierChar_eq v
      dsimp [fDiff]
      rw [descendToCircle_fourier]
      have hpow_char : ∀ (n : ℕ) (y : ℝ), (Real.fourierChar y) ^ n = Real.fourierChar ((n : ℝ) * y) := by
        intro n y
        rw [← AddChar.map_nsmul_eq_pow]
        simp [nsmul_eq_mul]
      rw [hpow_char, hpow_char]
      have hm_ne : ((ms j : ℕ) : ℝ) ≠ 0 := (hms_pos j).ne'
      have harg : ((ms j : ℕ) : ℝ) * hR j x = (gF j : DiffOmegaPosR) (((ms j : ℕ) : ℝ) * x) := by
        have hstep : hR j x = ((ms j : ℕ) : ℝ)⁻¹ * (gF j : DiffOmegaPosR) (((ms j : ℕ) : ℝ) * x) := by
          change (DiffOmegaPosR.scaling (hms_pos j))⁻¹ ((gF j : DiffOmegaPosR) (((ms j : ℕ) : ℝ) * x)) = _
          exact scaling_inv_apply (hms_pos j) _
        rw [hstep]
        field_simp [hm_ne]
      rw [harg]
      exact hMj (((ms j : ℕ) : ℝ) * x)
    let fs : ∀ j : Fin r, liftGroup (ms j) := fun j => ⟨fDiff j, hf_mem j⟩
    -- Consecutive levels are distinct: `m_{j+1} = λ_j * m_j ≠ m_j`
    have hms_ne : ∀ (j : Fin r) (hj : j.1 + 1 < r), ms j ≠ ms ⟨j.1 + 1, hj⟩ := by
      intro j hj heq
      have hrat : ((ms j : ℕ) : ℚ) = ((ms ⟨j.1 + 1, hj⟩ : ℕ) : ℚ) := by rw [heq]
      rw [hms_rat j, hms_rat ⟨j.1 + 1, hj⟩, hq_succ j.1 j.2] at hrat
      have hd_ne : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast d.pos.ne'
      have hq_ne : q j.1 (Nat.le_of_lt j.2) ≠ 0 := (hq_pos j.1 (Nat.le_of_lt j.2)).ne'
      have hlam1 : ((lamF j : ℚˣ) : ℚ) = 1 := by
        have h1 : q j.1 (Nat.le_of_lt j.2) = ((lamF j : ℚˣ) : ℚ) * q j.1 (Nat.le_of_lt j.2) :=
          mul_left_cancel₀ hd_ne hrat
        have h2 : (1 : ℚ) * q j.1 (Nat.le_of_lt j.2) =
            ((lamF j : ℚˣ) : ℚ) * q j.1 (Nat.le_of_lt j.2) := by
          simpa using h1
        exact (mul_right_cancel₀ hq_ne h2).symm
      apply hlamF_ne1 j
      apply Subtype.ext
      apply Units.ext
      exact hlam1
    -- None of `fs j` is a rotation
    have hfs_not_rot : ∀ j : Fin r, (fs j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup := by
      intro j ⟨ρ, hρ⟩
      obtain ⟨t, rfl⟩ := DiffOmegaPosCircle.exists_fourierChar_eq ρ
      have hchar : ∀ x : ℝ, Real.fourierChar (hR j x) = Real.fourierChar (x + t) := fun x => by
        have hv := congrFun (congrArg (fun f : DiffOmegaPosCircle => (f : Circle → Circle)) hρ)
          (Real.fourierChar x)
        change Real.fourierChar t * Real.fourierChar x = fDiff j (Real.fourierChar x) at hv
        rw [descendToCircle_fourier] at hv
        rw [← hv, AddChar.map_add_eq_mul, mul_comm]
      have hcont : Continuous (hR j : ℝ → ℝ) := continuousOn_univ.mp (hR j).analytic.continuousOn
      obtain ⟨k, hk⟩ := eq_add_int_of_fourierChar_eq hcont (continuous_id.add continuous_const) hchar
      apply hgF_not j
      refine ⟨Multiplicative.ofAdd (((ms j : ℕ) : ℝ) * (t + (k : ℝ))), ?_⟩
      ext y
      have hm_ne : ((ms j : ℕ) : ℝ) ≠ 0 := (hms_pos j).ne'
      have h1 := hk (((ms j : ℕ) : ℝ)⁻¹ * y)
      have h2 : (hR j : ℝ → ℝ) (((ms j : ℕ) : ℝ)⁻¹ * y) =
          ((ms j : ℕ) : ℝ)⁻¹ * (gF j : DiffOmegaPosR) y := by
        have hstep : (hR j : ℝ → ℝ) (((ms j : ℕ) : ℝ)⁻¹ * y) =
            ((ms j : ℕ) : ℝ)⁻¹ * (gF j : DiffOmegaPosR) (((ms j : ℕ) : ℝ) * (((ms j : ℕ) : ℝ)⁻¹ * y)) := by
          change (DiffOmegaPosR.scaling (hms_pos j))⁻¹
            ((gF j : DiffOmegaPosR) (((ms j : ℕ) : ℝ) * (((ms j : ℕ) : ℝ)⁻¹ * y))) = _
          exact scaling_inv_apply (hms_pos j) _
        rw [hstep]
        have : ((ms j : ℕ) : ℝ) * (((ms j : ℕ) : ℝ)⁻¹ * y) = y := by field_simp [hm_ne]
        rw [this]
      rw [h2] at h1
      simp only [Pi.add_apply, id_eq] at h1
      change y + ((ms j : ℕ) : ℝ) * (t + (k : ℝ)) = (gF j : DiffOmegaPosR) y
      have h3 := congrArg (fun z : ℝ => ((ms j : ℕ) : ℝ) * z) h1
      field_simp [hm_ne] at h3
      linarith
    -- Product of `fs` in `DiffOmegaPosCircle` is `1 ∈ rotationGroup`
    have hprod_circle :
        (List.ofFn (fun j : Fin r => (fs j : DiffOmegaPosCircle))).reverse.prod = 1 := by
      let L : List { F : DiffOmegaPosR // ∀ x : ℝ, F (x + 1) = F x + 1 } :=
        (List.ofFn (fun j : Fin r => (⟨hR j, hhR_per j⟩ : { F : DiffOmegaPosR // ∀ x : ℝ, F (x + 1) = F x + 1 }))).reverse
      have hL_val : (L.map Subtype.val).prod = 1 := by
        have : L.map Subtype.val = (List.ofFn hR).reverse := by
          dsimp [L]
          rw [List.map_reverse, List.map_ofFn]
          rfl
        rw [this]
        exact hhR_prod
      have hL_desc : (L.map (fun F => descendToCircle F.1 F.2)).prod =
          (List.ofFn (fun j : Fin r => (fs j : DiffOmegaPosCircle))).reverse.prod := by
        congr 1
        dsimp [L]
        rw [List.map_reverse, List.map_ofFn]
        rfl
      rw [← hL_desc, ← descendToCircle_list_prod L]
      apply DiffOmegaPosCircle.ext
      apply Equiv.ext
      intro v
      obtain ⟨x, rfl⟩ := DiffOmegaPosCircle.exists_fourierChar_eq v
      change descendToCircle (L.map Subtype.val).prod _ (Real.fourierChar x) = Real.fourierChar x
      rw [descendToCircle_fourier, hL_val]
      rfl
    -- Contradict reduced-word criterion for `circleAmalgamHom`
    have hnot_rot := (theorem_1_1_reduced_word_equiv_proved.mp hCircle) r hr_pos ms fs hms_ne hfs_not_rot
    rw [hprod_circle] at hnot_rot
    exact hnot_rot (DiffOmegaPosCircle.rotationGroup.one_mem)

end MobiusLifts
