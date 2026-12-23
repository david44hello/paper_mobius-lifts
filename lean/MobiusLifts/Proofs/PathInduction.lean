/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import MobiusLifts.Defs.CircleLine
public import MobiusLifts.Defs.CurveInterface
public import MobiusLifts.Defs.PathDefs
public import MobiusLifts.Proofs.DiskEngines
public import MobiusLifts.Proofs.GapGenus
public import MobiusLifts.Proofs.KummerEndAction
public import MobiusLifts.Proofs.UltrafilterField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Section 5: Proposition 5.1 — Paths with Two End Actions

Proves `proposition_5_1_path_proved` (verbatim signature of `Paper/Statements.lean`'s
`proposition_5_1_path`), exposing clean named lemmas for every stage of Section 5:
1. `ChainWord.rev`, `GapInField.rev`, `GapInField.exists_mapByAut` (extending `Aut_ℂ(E)` to
   chain tuples via `IsAlgClosed.lift`).
2. `isFunctionField1_of_le` (reusing `GapGenus.IsFunctionField1.finite_over_transcendental`)
   and `finset_connected_exists_leaf` (maximum-distance leaf removal in finite connected graphs).
3. `prop_5_2_k0_two_rotations`: `k = 0` two-rotation base case via `prop_5_2_two_rotations_infinite`.
4. `prop_5_2_genus_ge_two`: every non-`(k=0, rot, rot)` diagram has `2 ≤ CT.genus E hE`, so
   `Aut_ℂ(E)` is finite by Hurwitz (`CT.hurwitz_finite`).
5. `prop_5_5_lex_score_lt`: strict decrease of the finite lexicographic displacement score.
6. `proposition_5_1_path_proved`: strong induction on path length `k`, outer induction on
   `[E : ℂ(z_L)]`, and inner induction on the finite lexicographic displacement score.
-/

@[expose] public section

open Complex Set Polynomial
open scoped ComplexConjugate

namespace MobiusLifts

open UltrafilterField

noncomputable section

/-! ### Part 1: Reversing a `ChainWord` and `GapInField`, and transporting gaps by automorphisms -/

private lemma exists_ringHom_extend_of_alg {E M Ω : Type*} [Field E] [Field M] [Field Ω]
    [Algebra E M] [Algebra.IsAlgebraic E M] [IsAlgClosed Ω] (φ : E →+* Ω) :
    ∃ ψ : M →+* Ω, ∀ e : E, ψ (algebraMap E M e) = φ e := by
  let _ : Algebra E Ω := φ.toAlgebra
  let ψE : M →ₐ[E] Ω := IsAlgClosed.lift
  exact ⟨ψE.toRingHom, fun e => AlgHom.commutes ψE e⟩

lemma DiskAut.isConnector_inv {M : DiskAut} (hM : M.IsConnector) : M⁻¹.IsConnector := by
  rw [DiskAut.isConnector_iff_shift_ne_zero] at hM ⊢
  change -((M.rot : Circle) • M.shift) ≠ 0
  intro h0
  apply hM
  apply Complex.UnitDisc.coe_injective
  have hval := congrArg (fun z : Complex.UnitDisc => (z : ℂ)) h0
  simp only [Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_circle_smul,
    Complex.UnitDisc.coe_zero, neg_eq_zero, mul_eq_zero, Circle.coe_ne_zero, false_or] at hval
  exact hval

/-- Reversed chain word: `M_r⁻¹, ..., M_1⁻¹` at levels `m_r, ..., m_1`. -/
def ChainWord.rev (w : ChainWord) : ChainWord where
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
  all_connectors := fun j => DiskAut.isConnector_inv (w.all_connectors ⟨w.len - 1 - j.1, by omega⟩)

lemma ChainWord.rev_inLevels {w : ChainWord} {S : Set ℕ+} (h : w.InLevels S) :
    w.rev.InLevels S := fun j => h ⟨w.len - 1 - j.1, by have := j.2; dsimp [ChainWord.rev] at this; omega⟩

lemma ChainWord.rev_above {w : ChainWord} {a : ℕ+} (h : w.Above a) :
    w.rev.Above a := fun j => h ⟨w.len - 1 - j.1, by have := j.2; dsimp [ChainWord.rev] at this; omega⟩

lemma ChainWord.rev_dispList (w : ChainWord) : w.rev.dispList = w.dispList.reverse := by
  unfold ChainWord.dispList
  apply List.ext_getElem
  · simp [ChainWord.rev]
  · intro k h1 h2
    simp only [List.length_ofFn, List.length_reverse] at h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    exact (prop_5_5_displacement_cosine_proved (w.maps ⟨w.len - 1 - k, by omega⟩)
      (w.all_connectors ⟨w.len - 1 - k, by omega⟩) 1 1 0).1

/-- Reversed chain tuple `k ↦ v (w.len - k)`. -/
def ChainWord.revTuple (w : ChainWord) {Ω : Type*} (v : Fin (w.len + 1) → Ω) :
    Fin (w.rev.len + 1) → Ω :=
  fun k => v ⟨w.len - k.1, by have := k.2; dsimp [ChainWord.rev] at this; omega⟩

lemma ChainWord.rev_isChainTuple {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {w : ChainWord} {v : Fin (w.len + 1) → Ω} (hv : w.IsChainTuple v) :
    w.rev.IsChainTuple (w.revTuple v) := by
  refine ⟨?_, ?_⟩
  · have hlast : (⟨w.len - 0, by omega⟩ : Fin (w.len + 1)) = Fin.last w.len :=
      Fin.ext (by dsimp [Fin.last])
    change Transcendental ℂ (v ⟨w.len - 0, by omega⟩)
    rw [hlast]
    exact hv.transcendental_all (Fin.last w.len)
  · intro j
    have hj : j.1 < w.len := j.2
    let idx : Fin w.len := ⟨w.len - 1 - j.1, by omega⟩
    have hinv := DiskAut.inv_evalField_evalField (w.maps idx) (hv.2 idx).1
    have hstep := (hv.2 idx).2
    have hcast : w.revTuple v j.castSucc = v idx.succ := by
      dsimp [ChainWord.revTuple, idx]
      congr 1; apply Fin.ext; dsimp; omega
    have hsucc : w.revTuple v j.succ = v idx.castSucc := by
      dsimp [ChainWord.revTuple, idx]
      congr 1; apply Fin.ext; dsimp; omega
    have hlev : w.rev.levels j = w.levels idx := rfl
    have hmap : w.rev.maps j = (w.maps idx)⁻¹ := rfl
    rw [hcast, hsucc, hlev, hmap]
    refine ⟨?_, ?_⟩
    · rw [hstep]; exact hinv.1
    · rw [hstep, hinv.2]

/-- Reverse a `GapInField` (swapping `leftEnd` and `rightEnd`). -/
def GapInField.rev {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {F : IntermediateField ℂ Ω} {a : ℕ+} (g : GapInField F a) : GapInField F a where
  word := g.word.rev
  above := g.word.rev_above g.above
  tuple := g.word.revTuple g.tuple
  isTuple := g.word.rev_isChainTuple g.isTuple
  leftEnd := g.rightEnd
  rightEnd := g.leftEnd
  left_eq := by
    have h0 : g.word.revTuple g.tuple 0 = g.tuple (Fin.last g.word.len) := by
      dsimp [ChainWord.revTuple]; congr 1
    rw [h0]
    exact g.right_eq
  right_eq := by
    have hl : g.word.revTuple g.tuple (Fin.last g.word.rev.len) = g.tuple 0 := by
      dsimp [ChainWord.revTuple]; congr 1; exact Fin.ext (Nat.sub_self g.word.len)
    rw [hl]
    exact g.left_eq

/-- Restrict a `GapInField F a` to a subfield `E ≤ F` containing its endpoints. -/
def GapInField.restrict {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {F E : IntermediateField ℂ Ω} {a : ℕ+} (g : GapInField F a)
    (hL : (g.leftEnd : Ω) ∈ E) (hR : (g.rightEnd : Ω) ∈ E) : GapInField E a where
  word := g.word
  above := g.above
  tuple := g.tuple
  isTuple := g.isTuple
  leftEnd := ⟨g.leftEnd, hL⟩
  rightEnd := ⟨g.rightEnd, hR⟩
  left_eq := g.left_eq
  right_eq := g.right_eq

/-- Transport a `GapInField E a` along a `ℂ`-automorphism `σ : E ≃ₐ[ℂ] E` by extending `σ`
to the algebraic extension `E(tuple)` inside the algebraically closed field `Ω` via
`IsAlgClosed.lift`. -/
lemma GapInField.exists_mapByAut {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    {E : IntermediateField ℂ Ω} {a : ℕ+} (g : GapInField E a) (σ : E ≃ₐ[ℂ] E) :
    ∃ g' : GapInField E a,
      g'.word = g.word ∧
      g'.leftEnd = σ g.leftEnd ∧
      g'.rightEnd = σ g.rightEnd := by
  have h0_alg : IsAlgebraic E (g.tuple 0) := by
    have hpow : IsAlgebraic E ((g.tuple 0) ^ (a : ℕ)) := by
      rw [← g.left_eq]
      exact isAlgebraic_algebraMap g.leftEnd
    exact IsAlgebraic.of_pow a.pos hpow
  have hinv_E : ∀ {x : Ω}, IsAlgebraic E x → IsAlgebraic E x⁻¹ := fun {x} hx => by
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
  have hv_alg : ∀ j : Fin (g.word.len + 1), IsAlgebraic E (g.tuple j) := by
    have hstep : ∀ (k : ℕ) (hk : k ≤ g.word.len), IsAlgebraic E (g.tuple ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; exact h0_alg
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_lt hk)
        let idx : Fin g.word.len := ⟨k, hk⟩
        have heq := (g.isTuple.2 idx).2
        have hpow_alg : IsAlgebraic E ((g.tuple idx.castSucc) ^ (g.word.levels idx : ℕ)) := hprev.pow _
        have halgC : ∀ c : ℂ, IsAlgebraic E (algebraMap ℂ Ω c) := fun c =>
          isAlgebraic_algebraMap (⟨algebraMap ℂ Ω c, E.algebraMap_mem c⟩ : E)
        have heval_alg : IsAlgebraic E ((g.word.maps idx).evalField
            ((g.tuple idx.castSucc) ^ (g.word.levels idx : ℕ))) := by
          unfold DiskAut.evalField
          rw [div_eq_mul_inv]
          exact ((halgC _).mul (hpow_alg.add (halgC _))).mul
            (hinv_E ((isAlgebraic_one).add ((halgC _).mul hpow_alg)))
        rw [← heq] at heval_alg
        exact IsAlgebraic.of_pow (g.word.levels idx).pos heval_alg
    intro j
    exact hstep j.1 (Nat.lt_succ_iff.mp j.2)
  let M : IntermediateField E Ω := IntermediateField.adjoin E (Set.range g.tuple)
  have hv_mem : ∀ j, g.tuple j ∈ M := fun j => IntermediateField.subset_adjoin E _ ⟨j, rfl⟩
  have hM_alg : Algebra.IsAlgebraic E M := by
    let ASub : Subalgebra E Ω :=
      { carrier := { x : Ω | IsAlgebraic E x }
        mul_mem' := fun ha hb => ha.mul hb
        one_mem' := isAlgebraic_one
        add_mem' := fun ha hb => ha.add hb
        zero_mem' := isAlgebraic_zero
        algebraMap_mem' := fun c => isAlgebraic_algebraMap c }
    let A : IntermediateField E Ω := ASub.toIntermediateField (fun _ hx => hinv_E hx)
    have hle : M ≤ A := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact hv_alg j
    refine ⟨fun x => ?_⟩
    rcases hle x.2 with ⟨P, hP_ne, hP_eval⟩
    refine ⟨P, hP_ne, ?_⟩
    apply Subtype.ext
    have hcomm : ((Polynomial.aeval x P : M) : Ω) = Polynomial.aeval (x : Ω) P :=
      (Polynomial.aeval_algHom_apply M.val x P).symm
    rw [hcomm]
    exact hP_eval
  let φ : E →ₐ[ℂ] Ω := E.val.comp σ.toAlgHom
  obtain ⟨ψR, hψR⟩ := @exists_ringHom_extend_of_alg E M Ω _ _ _ _ hM_alg _ φ.toRingHom
  let ψC : M →ₐ[ℂ] Ω :=
    { toRingHom := ψR
      commutes' := fun c => by
        have hc : algebraMap ℂ M c = algebraMap E M (algebraMap ℂ E c) := rfl
        rw [hc]
        change ψR (algebraMap E M (algebraMap ℂ E c)) = algebraMap ℂ Ω c
        rw [hψR]
        exact φ.commutes c }
  have hψC_E : ∀ e : E, ψC (algebraMap E M e) = (σ e : Ω) := fun e => hψR e
  let v' : Fin (g.word.len + 1) → Ω := fun j => ψC ⟨g.tuple j, hv_mem j⟩
  have hv'_tuple : g.word.IsChainTuple v' := by
    refine ⟨?_, fun j => ?_⟩
    · intro ⟨Q, hQ_ne, hQ_eval⟩
      apply g.isTuple.1
      refine ⟨Q, hQ_ne, ?_⟩
      have h1 : ψC (Polynomial.aeval (⟨g.tuple 0, hv_mem 0⟩ : M) Q) = 0 := by
        rw [← Polynomial.aeval_algHom_apply]
        exact hQ_eval
      have h2 : Polynomial.aeval (⟨g.tuple 0, hv_mem 0⟩ : M) Q = 0 :=
        ψC.injective (h1.trans (map_zero ψC).symm)
      have h3 := congrArg (M.val.restrictScalars ℂ) h2
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at h3
      exact h3
    · refine ⟨?_, ?_⟩
      · intro h0
        apply (g.isTuple.2 j).1
        have h1 : ψC (1 + algebraMap ℂ M (conj ((g.word.maps j).shift : ℂ)) *
            (⟨g.tuple j.castSucc, hv_mem j.castSucc⟩ : M) ^ (g.word.levels j : ℕ)) = 0 := by
          rw [map_add, map_one, map_mul, map_pow, AlgHom.commutes]
          exact h0
        have h2 := ψC.injective (h1.trans (map_zero ψC).symm)
        have h3 := congrArg (M.val.restrictScalars ℂ) h2
        rw [map_zero, map_add, map_one, map_mul, map_pow, AlgHom.commutes] at h3
        exact h3
      · have hstep_M : (⟨g.tuple j.succ, hv_mem j.succ⟩ : M) ^ (g.word.levels j : ℕ) =
            (g.word.maps j).evalField
              ((⟨g.tuple j.castSucc, hv_mem j.castSucc⟩ : M) ^ (g.word.levels j : ℕ)) := by
          apply Subtype.ext
          have hmap := DiskAut.map_evalField (M.val.restrictScalars ℂ) (g.word.maps j)
            ((⟨g.tuple j.castSucc, hv_mem j.castSucc⟩ : M) ^ (g.word.levels j : ℕ))
          change (g.tuple j.succ) ^ (g.word.levels j : ℕ) =
            (M.val.restrictScalars ℂ) ((g.word.maps j).evalField _)
          rw [hmap, map_pow]
          exact (g.isTuple.2 j).2
        have hmap := congrArg ψC hstep_M
        rw [map_pow, DiskAut.map_evalField, map_pow] at hmap
        exact hmap
  have hL_eq : (σ g.leftEnd : Ω) = (v' 0) ^ (a : ℕ) := by
    have hpowM : (⟨g.tuple 0, hv_mem 0⟩ : M) ^ (a : ℕ) = algebraMap E M g.leftEnd :=
      Subtype.ext g.left_eq.symm
    have h1 := congrArg ψC hpowM
    rw [map_pow, hψC_E] at h1
    exact h1.symm
  have hR_eq : (σ g.rightEnd : Ω) = (v' (Fin.last g.word.len)) ^ (a : ℕ) := by
    have hpowM : (⟨g.tuple (Fin.last g.word.len), hv_mem (Fin.last g.word.len)⟩ : M) ^ (a : ℕ) =
        algebraMap E M g.rightEnd :=
      Subtype.ext g.right_eq.symm
    have h1 := congrArg ψC hpowM
    rw [map_pow, hψC_E] at h1
    exact h1.symm
  exact ⟨⟨g.word, g.above, v', hv'_tuple, σ g.leftEnd, σ g.rightEnd, hL_eq, hR_eq⟩, rfl, rfl, rfl⟩

lemma ChainWord.foldFromGap_isFold (w : ChainWord) (i : Fin w.len)
    (D : DiskAut) (hD : D.IsConnector) :
    (w.foldFromGap i D hD).IsFold := by
  refine ⟨w.len - 1 - i.1, rfl, ?_⟩
  intro k
  have hk : k.1 < w.len - 1 - i.1 := k.2
  have hidx1 : w.foldIdx i (w.len - 1 - i.1 - 1 - k.1) (by omega) = ⟨i.1 + 1 + k.1, by omega⟩ := by
    unfold ChainWord.foldIdx
    have hlt : w.len - 1 - i.1 - 1 - k.1 < w.len - 1 - i.1 := by omega
    simp only [hlt, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)
  have hidx2 : w.foldIdx i (w.len - 1 - i.1 + 1 + k.1) (by omega) = ⟨i.1 + 1 + k.1, by omega⟩ := by
    unfold ChainWord.foldIdx
    have h1 : ¬ (w.len - 1 - i.1 + 1 + k.1 < w.len - 1 - i.1) := by omega
    have h2 : ¬ (w.len - 1 - i.1 + 1 + k.1 = w.len - 1 - i.1) := by omega
    simp only [h1, h2, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)
  refine ⟨?_, ?_⟩
  · dsimp only [ChainWord.foldFromGap]
    rw [hidx1, hidx2]
  · dsimp only [ChainWord.foldFromGap]
    have hlt1 : w.len - 1 - i.1 - 1 - k.1 < w.len - 1 - i.1 := by omega
    have h1 : ¬ (w.len - 1 - i.1 + 1 + k.1 < w.len - 1 - i.1) := by omega
    have h2 : ¬ (w.len - 1 - i.1 + 1 + k.1 = w.len - 1 - i.1) := by omega
    simp only [hlt1, h1, h2, ↓reduceIte, hidx1, hidx2]

lemma ChainWord.foldFromGap_inLevels {w : ChainWord} {S : Set ℕ+} (hwS : w.InLevels S)
    (i : Fin w.len) (D : DiskAut) (hD : D.IsConnector) :
    (w.foldFromGap i D hD).InLevels S := fun k => hwS (w.foldIdx i k.1 k.2)

lemma ChainWord.foldFromGap_above {w : ChainWord} {a : ℕ+} (hwa : w.Above a)
    (i : Fin w.len) (D : DiskAut) (hD : D.IsConnector) :
    (w.foldFromGap i D hD).Above a := fun k => hwa (w.foldIdx i k.1 k.2)

namespace PathInduction

/-! ### Part 2: `IsFunctionField1` stability and finrank strict drop -/

/-- Any subfield `E ≤ F` containing a transcendental element `x` of a function field `F`
is itself a function field of one variable, finite-dimensional over `ℂ(x)`. -/
lemma isFunctionField1_of_le {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {F E : IntermediateField ℂ Ω} (hF : IsFunctionField1 F) (hEF : E ≤ F)
    {x : Ω} (hxE : x ∈ E) (hx : Transcendental ℂ x) :
    IsFunctionField1 E ∧ Module.Finite (IntermediateField.adjoin ℂ ({(⟨x, hxE⟩ : E)} : Set E)) E := by
  have hxF : Transcendental ℂ (⟨x, hEF hxE⟩ : F) := by
    intro ⟨P, hP_ne, hP_eval⟩
    apply hx
    refine ⟨P, hP_ne, ?_⟩
    have hcomm : F.val (Polynomial.aeval (⟨x, hEF hxE⟩ : F) P) = Polynomial.aeval x P :=
      (Polynomial.aeval_algHom_apply F.val ⟨x, hEF hxE⟩ P).symm
    rw [← hcomm, hP_eval, map_zero]
  have hxE_trans : Transcendental ℂ (⟨x, hxE⟩ : E) := by
    intro ⟨P, hP_ne, hP_eval⟩
    apply hx
    refine ⟨P, hP_ne, ?_⟩
    have hcomm : E.val (Polynomial.aeval (⟨x, hxE⟩ : E) P) = Polynomial.aeval x P :=
      (Polynomial.aeval_algHom_apply E.val ⟨x, hxE⟩ P).symm
    rw [← hcomm, hP_eval, map_zero]
  have hfinF : Module.Finite (IntermediateField.adjoin ℂ ({(⟨x, hEF hxE⟩ : F)} : Set F)) F :=
    IsFunctionField1.finite_over_transcendental hF hxF
  let KxE : IntermediateField ℂ E := IntermediateField.adjoin ℂ ({(⟨x, hxE⟩ : E)} : Set E)
  let KxF : IntermediateField ℂ F := IntermediateField.adjoin ℂ ({(⟨x, hEF hxE⟩ : F)} : Set F)
  let inc : E →ₐ[ℂ] F := IntermediateField.inclusion hEF
  have hKx_eq : KxE.map inc = KxF := by
    apply le_antisymm
    · rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact IntermediateField.subset_adjoin ℂ _ rfl
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨⟨x, hxE⟩, IntermediateField.subset_adjoin ℂ _ rfl, rfl⟩
  let eKx : KxE ≃ₐ[ℂ] KxF := (KxE.equivMap inc).trans (IntermediateField.equivOfEq hKx_eq)
  let modF : Module KxE F := Module.compHom F eKx.toRingHom
  let _ : SMul KxE F := modF.toSMul
  have hfinF_KxE : Module.Finite KxE F := by
    obtain ⟨s, hs⟩ := hfinF.fg_top
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro y hyTop
    clear hyTop
    have hy : y ∈ Submodule.span KxF (s : Set F) := hs.symm ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      have hc : (c : F) * a = eKx.symm c • a := by
        change (c : F) * a = (eKx (eKx.symm c) : F) * a
        rw [AlgEquiv.apply_symm_apply]
      change (c : F) * a ∈ Submodule.span KxE (s : Set F)
      rw [hc]
      exact Submodule.smul_mem _ (eKx.symm c) ha
  have hfinE : Module.Finite KxE E := by
    let fLin : E →ₗ[KxE] F :=
      { toFun := inc
        map_add' := map_add inc
        map_smul' := fun k e => by
          change inc (k.1 * e) = (eKx k).1 * inc e
          rw [map_mul]; rfl }
    exact Module.Finite.of_injective fLin inc.injective
  exact ⟨⟨⟨x, hxE⟩, hxE_trans, hfinE⟩, hfinE⟩

/-- Strict subfield inclusion `E' < E` (both containing `x`, finite over `ℂ(x)`) strictly
decreases `Module.finrank (ℂ(x)) _`. -/
lemma finrank_lt_of_strict_subfield {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E' E : IntermediateField ℂ Ω} (hlt : E' < E) {x : Ω} (hx' : x ∈ E')
    (hfinE : Module.Finite (IntermediateField.adjoin ℂ ({(⟨x, hlt.le hx'⟩ : E)} : Set E)) E) :
    Module.finrank (IntermediateField.adjoin ℂ ({(⟨x, hx'⟩ : E')} : Set E')) E' <
      Module.finrank (IntermediateField.adjoin ℂ ({(⟨x, hlt.le hx'⟩ : E)} : Set E)) E := by
  let Kx' : IntermediateField ℂ E' := IntermediateField.adjoin ℂ ({(⟨x, hx'⟩ : E')} : Set E')
  let Kx : IntermediateField ℂ E := IntermediateField.adjoin ℂ ({(⟨x, hlt.le hx'⟩ : E)} : Set E)
  let inc : E' →ₐ[ℂ] E := IntermediateField.inclusion hlt.le
  have hKx_eq : Kx'.map inc = Kx := by
    apply le_antisymm
    · rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact IntermediateField.subset_adjoin ℂ _ rfl
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨⟨x, hx'⟩, IntermediateField.subset_adjoin ℂ _ rfl, rfl⟩
  let eKx : Kx' ≃ₐ[ℂ] Kx := (Kx'.equivMap inc).trans (IntermediateField.equivOfEq hKx_eq)
  let subFieldE' : IntermediateField Kx E :=
    { carrier := { y : E | (y : Ω) ∈ E' }
      mul_mem' := fun ha hb => E'.mul_mem ha hb
      one_mem' := E'.one_mem
      add_mem' := fun ha hb => E'.add_mem ha hb
      zero_mem' := E'.zero_mem
      inv_mem' := fun _ ha => E'.inv_mem ha
      algebraMap_mem' := fun c => by
        have hc_mem : c.1 ∈ Kx'.map inc := hKx_eq.symm ▸ c.2
        rcases hc_mem with ⟨c', _, hc'eq⟩
        have : (c.1 : Ω) = (c' : Ω) := congrArg (fun z : E => (z : Ω)) hc'eq.symm
        change (c.1 : Ω) ∈ E'
        rw [this]
        exact c'.2 }
  have hsub_ne : subFieldE'.toSubmodule ≠ ⊤ := by
    intro htop
    apply hlt.ne
    apply le_antisymm hlt.le
    intro y hyE
    have hmem : (⟨y, hyE⟩ : E) ∈ subFieldE'.toSubmodule := htop.symm ▸ Submodule.mem_top
    exact hmem
  have hlt_sub : Module.finrank Kx subFieldE' < Module.finrank Kx E :=
    Submodule.finrank_lt hsub_ne
  let eField : E' ≃+* subFieldE' :=
    { toFun := fun y => ⟨inc y, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hfin_eq : Module.finrank Kx' E' = Module.finrank Kx subFieldE' :=
    Algebra.finrank_eq_of_equiv_equiv eKx.toRingEquiv eField (by ext c; rfl)
  exact hfin_eq ▸ hlt_sub

/-! ### Part 3: Maximum-distance leaf deletion in a finite connected graph -/

/-- Reachability within a finite vertex subset `U` under adjacency `adj`. -/
inductive ReachIn {V : Type*} (adj : V → V → Prop) (U : Finset V) : V → V → ℕ → Prop
  | refl {u : V} (hu : u ∈ U) : ReachIn adj U u u 0
  | step {u v w : V} {n : ℕ} (huv : ReachIn adj U u v n) (hw : w ∈ U) (hadj : adj v w) :
      ReachIn adj U u w (n + 1)

def ConnectedIn {V : Type*} (adj : V → V → Prop) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ∃ n : ℕ, ReachIn adj U u v n

lemma reachIn_trans {V : Type*} {adj : V → V → Prop} {U : Finset V}
    {a b c : V} {m k : ℕ} (hab : ReachIn adj U a b m) (hbc : ReachIn adj U b c k) :
    ReachIn adj U a c (m + k) := by
  induction hbc with
  | refl _ => simpa using hab
  | step _ hw hadj ih => exact ReachIn.step ih hw hadj

lemma reachIn_symm {V : Type*} {adj : V → V → Prop} (hsym : ∀ a b, adj a b → adj b a)
    {U : Finset V} {u v : V} {n : ℕ} (h : ReachIn adj U u v n) :
    ReachIn adj U v u n := by
  induction h with
  | refl hu => exact ReachIn.refl hu
  | step huv hw hadj ih =>
    have h1 : ReachIn adj U _ _ 1 := ReachIn.step (ReachIn.refl hw) (by
      cases huv with
      | refl hu => exact hu
      | step _ hv _ => exact hv) (hsym _ _ hadj)
    have h2 := reachIn_trans h1 ih
    simpa [Nat.add_comm] using h2

/-- Every finite connected graph on `U` with `2 ≤ U.card` has a vertex `w_leaf ∈ U`
adjacent to some `w_parent ∈ U.erase w_leaf` whose removal leaves `U.erase w_leaf` connected. -/
theorem finset_connected_exists_leaf {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (hsym : ∀ a b, adj a b → adj b a)
    (U : Finset V) (hcard : 2 ≤ U.card) (hconn : ConnectedIn adj U) :
    ∃ w_leaf ∈ U, ∃ w_parent ∈ U.erase w_leaf,
      adj w_parent w_leaf ∧ ConnectedIn adj (U.erase w_leaf) := by
  classical
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w0, hw0⟩ := hne
  let dist : V → ℕ := fun v =>
    if hv : v ∈ U then Nat.find (hconn w0 hw0 v hv) else 0
  have hdist_reach : ∀ v ∈ U, ReachIn adj U w0 v (dist v) := by
    intro v hv
    dsimp [dist]; simp only [hv, ↓reduceDIte]
    exact Nat.find_spec (hconn w0 hw0 v hv)
  have hdist_min : ∀ v ∈ U, ∀ n : ℕ, ReachIn adj U w0 v n → dist v ≤ n := by
    intro v hv n h
    dsimp [dist]; simp only [hv, ↓reduceDIte]
    exact Nat.find_min' (hconn w0 hw0 v hv) h
  have hdist_w0 : dist w0 = 0 := Nat.eq_zero_of_le_zero (hdist_min w0 hw0 0 (ReachIn.refl hw0))
  obtain ⟨w_leaf, hw_leaf, hmax⟩ := Finset.exists_max_image U dist ⟨w0, hw0⟩
  have hdist_leaf_pos : 0 < dist w_leaf := by
    have hne_er : (U.erase w0).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw0]; omega)
    obtain ⟨v1, hv1'⟩ := hne_er
    have hv1 : v1 ∈ U := (Finset.mem_erase.mp hv1').2
    have hv1_ne : v1 ≠ w0 := (Finset.mem_erase.mp hv1').1
    have hdv1_pos : 0 < dist v1 := by
      by_contra h0
      have hd0 : dist v1 = 0 := by omega
      have hr0 := hdist_reach v1 hv1
      rw [hd0] at hr0
      cases hr0
      exact hv1_ne rfl
    exact lt_of_lt_of_le hdv1_pos (hmax v1 hv1)
  have hreach_leaf := hdist_reach w_leaf hw_leaf
  generalize hd_eq : dist w_leaf = d at hreach_leaf hdist_leaf_pos
  cases hreach_leaf with
  | refl => omega
  | @step w_parent _ m hpar _ hadj =>
    have hw_parent_U : w_parent ∈ U := by
      cases hpar with
      | refl hu => exact hu
      | step _ hv _ => exact hv
    have hw_parent_ne : w_parent ≠ w_leaf := by
      intro heq
      rw [heq] at hpar
      have hle := hdist_min w_leaf hw_leaf m hpar
      omega
    refine ⟨w_leaf, hw_leaf, w_parent, Finset.mem_erase.mpr ⟨hw_parent_ne, hw_parent_U⟩, hadj, ?_⟩
    have havoid : ∀ {v : V} {n : ℕ}, ReachIn adj U w0 v n → n ≤ dist w_leaf → v ≠ w_leaf →
        ReachIn adj (U.erase w_leaf) w0 v n := by
      intro v n hr
      induction hr with
      | refl hu =>
        intro _ hne_l
        exact ReachIn.refl (Finset.mem_erase.mpr ⟨hne_l, hu⟩)
      | @step a b k hab hbU hab_adj ih =>
        intro hk_le hb_ne
        have haU : a ∈ U := by
          cases hab with
          | refl hu => exact hu
          | step _ hv _ => exact hv
        have ha_ne : a ≠ w_leaf := by
          intro ha_eq
          rw [ha_eq] at hab
          have hle := hdist_min w_leaf hw_leaf k hab
          omega
        exact ReachIn.step (ih (by omega) ha_ne) (Finset.mem_erase.mpr ⟨hb_ne, hbU⟩) hab_adj
    intro u hu v hv
    have huU : u ∈ U := (Finset.mem_erase.mp hu).2
    have hu_ne : u ≠ w_leaf := (Finset.mem_erase.mp hu).1
    have hvU : v ∈ U := (Finset.mem_erase.mp hv).2
    have hv_ne : v ≠ w_leaf := (Finset.mem_erase.mp hv).1
    have hru := havoid (hdist_reach u huU) (hmax u huU) hu_ne
    have hrv := havoid (hdist_reach v hvU) (hmax v hvU) hv_ne
    exact ⟨dist u + dist v, reachIn_trans (reachIn_symm hsym hru) hrv⟩

/-! ### Part 4: Transcendental Möbius helpers & `k = 0` two-rotation base case -/

lemma DiskAut.denom_ne_zero_of_transcendental {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (M : DiskAut) {z : Ω} (hz : Transcendental ℂ z) :
    (1 : Ω) + algebraMap ℂ Ω (conj (M.shift : ℂ)) * z ≠ 0 := by
  intro h0
  apply hz
  refine ⟨Polynomial.C (conj (M.shift : ℂ)) * Polynomial.X + 1, ?_, ?_⟩
  · intro hp0
    have h1 := congrArg (fun p : Polynomial ℂ => p.eval 0) hp0
    simp at h1
  · simpa [add_comm] using h0

lemma DiskAut.evalField_transcendental {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (M : DiskAut) {z : Ω} (hz : Transcendental ℂ z) :
    Transcendental ℂ (M.evalField z) := by
  intro halg
  apply hz
  have hinv := DiskAut.inv_evalField_evalField M (DiskAut.denom_ne_zero_of_transcendental M hz)
  rw [← hinv.2]
  unfold DiskAut.evalField
  have halgC : ∀ c : ℂ, IsAlgebraic ℂ (algebraMap ℂ Ω c) := fun c => isAlgebraic_algebraMap c
  have hinv_alg : ∀ {x : Ω}, IsAlgebraic ℂ x → IsAlgebraic ℂ x⁻¹ := fun {x} hx => by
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
  rw [div_eq_mul_inv]
  exact ((halgC _).mul (halg.add (halgC _))).mul
    (hinv_alg (isAlgebraic_one.add ((halgC _).mul halg)))

lemma DiskAut.adjoin_evalField_eq {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (M : DiskAut) {z : Ω} (hz : Transcendental ℂ z) :
    IntermediateField.adjoin ℂ ({M.evalField z} : Set Ω) =
      IntermediateField.adjoin ℂ ({z} : Set Ω) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact DiskAut.evalField_mem _ M (IntermediateField.subset_adjoin ℂ _ rfl)
  · rw [IntermediateField.adjoin_le_iff]
    rintro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    have hinv := (DiskAut.inv_evalField_evalField M (DiskAut.denom_ne_zero_of_transcendental M hz)).2
    have hmem : M⁻¹.evalField (M.evalField z) ∈ IntermediateField.adjoin ℂ ({M.evalField z} : Set Ω) :=
      DiskAut.evalField_mem (IntermediateField.adjoin ℂ ({M.evalField z} : Set Ω)) M⁻¹
        (IntermediateField.subset_adjoin ℂ _ rfl)
    rwa [hinv] at hmem

lemma DiskAut.evalField_ofCircle {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (ρ : Circle) (z : Ω) :
    (DiskAut.ofCircle ρ).evalField z = algebraMap ℂ Ω (ρ : ℂ) * z := by
  unfold DiskAut.evalField DiskAut.ofCircle
  simp

lemma DiskAut.evalField_one {Ω : Type*} [Field Ω] [Algebra ℂ Ω] (z : Ω) :
    (1 : DiskAut).evalField z = z := by
  have h1 : (1 : DiskAut) = DiskAut.ofCircle 1 := DiskAut.ofCircle_one.symm
  rw [h1, DiskAut.evalField_ofCircle, Circle.coe_one, map_one, one_mul]

/-- Evaluating at a transcendental element `z ∈ Ω` is injective on `DiskAut`. -/
lemma DiskAut.evalField_inj_of_transcendental {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {z : Ω} (hz : Transcendental ℂ z) :
    Function.Injective (fun M : DiskAut => M.evalField z) := by
  intro M₁ M₂ hEq
  have hd1 := DiskAut.denom_ne_zero_of_transcendental M₁ hz
  have hd2 := DiskAut.denom_ne_zero_of_transcendental M₂ hz
  unfold DiskAut.evalField at hEq
  rw [div_eq_div_iff hd1 hd2] at hEq
  let P : Polynomial ℂ :=
    Polynomial.C (M₁.rot : ℂ) * (Polynomial.X + Polynomial.C (M₁.shift : ℂ)) *
      (1 + Polynomial.C (conj (M₂.shift : ℂ)) * Polynomial.X) -
    Polynomial.C (M₂.rot : ℂ) * (Polynomial.X + Polynomial.C (M₂.shift : ℂ)) *
      (1 + Polynomial.C (conj (M₁.shift : ℂ)) * Polynomial.X)
  have hPz : Polynomial.aeval z P = 0 := by
    simp only [P, map_sub, map_mul, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    exact sub_eq_zero.mpr hEq
  have hP0 : P = 0 := by
    by_contra hne
    exact hz ⟨P, hne, hPz⟩
  apply UltrafilterField.DiskAut.eq_of_evalCircle_eq
  intro u
  apply Circle.coe_injective
  have hPu : P.eval (u : ℂ) = 0 := by rw [hP0]; simp
  simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X] at hPu
  have hcross := sub_eq_zero.mp hPu
  have hdu1 := DiskAut.denom_ne_zero_of_norm_le_one M₁.shift (le_of_eq u.norm_coe)
  have hdu2 := DiskAut.denom_ne_zero_of_norm_le_one M₂.shift (le_of_eq u.norm_coe)
  change M₁.evalC (u : ℂ) = M₂.evalC (u : ℂ)
  unfold DiskAut.evalC
  exact (div_eq_div_iff hdu1 hdu2).mpr hcross

/-- Section 5.2 base case (`k = 0`, two rotations): if `z_R = J_0(z_L)` for a connector `J_0`
and `s_L, s_R ∈ Aut_ℂ(F)` act by nonidentity rotations at `z_L` and `z_R`, then `⟨s_L, s_R⟩`
is infinite. -/
theorem prop_5_2_k0_two_rotations
    {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (F : IntermediateField ℂ Ω)
    (zL zR : F) (hzL : Transcendental ℂ (zL : Ω))
    (J0 : DiskAut) (hJ0 : J0.IsConnector) (hJ0_eq : (zR : Ω) = J0.evalField (zL : Ω))
    (sL sR : F ≃ₐ[ℂ] F)
    (RL RR : Circle) (hRL : RL ≠ 1) (hRR : RR ≠ 1)
    (hactL : (sL zL : Ω) = algebraMap ℂ Ω (RL : ℂ) * (zL : Ω))
    (hactR : (sR zR : Ω) = algebraMap ℂ Ω (RR : ℂ) * (zR : Ω)) :
    ¬ (Subgroup.closure ({sL, sR} : Set (F ≃ₐ[ℂ] F)) : Set (F ≃ₐ[ℂ] F)).Finite := by
  intro hfin
  let H : Subgroup (F ≃ₐ[ℂ] F) := Subgroup.closure ({sL, sR} : Set (F ≃ₐ[ℂ] F))
  let D : Subgroup DiskAut :=
    Subgroup.closure ({DiskAut.ofCircle RL, J0⁻¹ * DiskAut.ofCircle RR * J0} : Set DiskAut)
  have hcov : ∀ M ∈ D, ∃ g ∈ H, (g zL : Ω) = M.evalField (zL : Ω) := by
    intro M hM
    induction hM using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · refine ⟨sL, Subgroup.subset_closure (Or.inl rfl), ?_⟩
        rw [DiskAut.evalField_ofCircle]
        exact hactL
      · refine ⟨sR, Subgroup.subset_closure (Or.inr rfl), ?_⟩
        have hdJ0 := DiskAut.denom_ne_zero_of_transcendental J0 hzL
        have hJ0_inv_zR : J0⁻¹.evalField (zR : Ω) = (zL : Ω) := by
          rw [hJ0_eq]; exact (DiskAut.inv_evalField_evalField J0 hdJ0).2
        have hsR_zL : (sR zL : Ω) = J0⁻¹.evalField (sR zR : Ω) := by
          have hmap := DiskAut.map_evalField (F.val.comp sR.toAlgHom) J0⁻¹ zR
          have hJ0inv_mem : J0⁻¹.evalField zR = zL := Subtype.ext (by
            have h2 := DiskAut.map_evalField F.val J0⁻¹ zR
            change F.val (J0⁻¹.evalField zR) = (zL : Ω)
            rw [h2]; exact hJ0_inv_zR)
          rw [hJ0inv_mem] at hmap
          exact hmap
        rw [hsR_zL, hactR]
        have hdR : (1 : Ω) + algebraMap ℂ Ω (conj ((DiskAut.ofCircle RR).shift : ℂ)) * (zR : Ω) ≠ 0 := by
          simp [DiskAut.ofCircle]
        have hmul1 : (DiskAut.ofCircle RR * J0).evalField (zL : Ω) =
            algebraMap ℂ Ω (RR : ℂ) * (zR : Ω) := by
          rw [DiskAut.mul_evalField (DiskAut.ofCircle RR) J0 hdJ0 (by simpa [hJ0_eq] using hdR),
            ← hJ0_eq, DiskAut.evalField_ofCircle]
        have hd12 : (1 : Ω) + algebraMap ℂ Ω (conj ((DiskAut.ofCircle RR * J0).shift : ℂ)) * (zL : Ω) ≠ 0 :=
          DiskAut.denom_ne_zero_of_transcendental (DiskAut.ofCircle RR * J0) hzL
        have hd3 : (1 : Ω) + algebraMap ℂ Ω (conj (J0⁻¹.shift : ℂ)) *
            (DiskAut.ofCircle RR * J0).evalField (zL : Ω) ≠ 0 :=
          DiskAut.denom_ne_zero_of_transcendental J0⁻¹ (DiskAut.evalField_transcendental (DiskAut.ofCircle RR * J0) hzL)
        have hassoc : J0⁻¹ * DiskAut.ofCircle RR * J0 = J0⁻¹ * (DiskAut.ofCircle RR * J0) := mul_assoc ..
        rw [hassoc, DiskAut.mul_evalField J0⁻¹ (DiskAut.ofCircle RR * J0) hd12 hd3, hmul1]
    | one =>
      exact ⟨1, H.one_mem, by rw [DiskAut.evalField_one]; rfl⟩
    | mul M₁ M₂ _ _ ih1 ih2 =>
      rcases ih1 with ⟨g₁, hg₁, h1⟩
      rcases ih2 with ⟨g₂, hg₂, h2⟩
      refine ⟨g₂ * g₁, H.mul_mem hg₂ hg₁, ?_⟩
      have hd2 := DiskAut.denom_ne_zero_of_transcendental M₂ hzL
      have hd1 := DiskAut.denom_ne_zero_of_transcendental M₁ (DiskAut.evalField_transcendental M₂ hzL)
      rw [DiskAut.mul_evalField M₁ M₂ hd2 hd1]
      have hmap := DiskAut.map_evalField (F.val.comp g₂.toAlgHom) M₁ zL
      have hM1_zL : M₁.evalField zL = g₁ zL := Subtype.ext (by
        have h3 := DiskAut.map_evalField F.val M₁ zL
        change F.val (M₁.evalField zL) = (g₁ zL : Ω)
        rw [h3]; exact h1.symm)
      have hstep : ((g₂ * g₁) zL : Ω) = (F.val.comp g₂.toAlgHom) (g₁ zL) := rfl
      rw [hstep, ← hM1_zL, hmap]
      exact congrArg M₁.evalField h2
    | inv M₁ _ ih1 =>
      rcases ih1 with ⟨g₁, hg₁, h1⟩
      refine ⟨g₁⁻¹, H.inv_mem hg₁, ?_⟩
      have hd1 := DiskAut.denom_ne_zero_of_transcendental M₁ hzL
      have hM1_inv : M₁⁻¹.evalField (g₁ zL) = zL := Subtype.ext (by
        have h2 := DiskAut.map_evalField F.val M₁⁻¹ (g₁ zL)
        change F.val (M₁⁻¹.evalField (g₁ zL)) = (zL : Ω)
        rw [h2]
        change M₁⁻¹.evalField (g₁ zL : Ω) = (zL : Ω)
        rw [h1]
        exact (DiskAut.inv_evalField_evalField M₁ hd1).2)
      have hmap := DiskAut.map_evalField (F.val.comp g₁⁻¹.toAlgHom) M₁⁻¹ (g₁ zL)
      rw [hM1_inv] at hmap
      have hcancel : (F.val.comp g₁⁻¹.toAlgHom) (g₁ zL) = (zL : Ω) := by
        change (g₁.symm (g₁ zL) : Ω) = (zL : Ω)
        rw [AlgEquiv.symm_apply_apply]
      rw [hcancel] at hmap
      exact hmap
  have hD_fin : (D : Set DiskAut).Finite := by
    have hImg_fin : ((fun g : F ≃ₐ[ℂ] F => (g zL : Ω)) '' (H : Set (F ≃ₐ[ℂ] F))).Finite :=
      hfin.image _
    apply Set.Finite.of_finite_image (f := fun M : DiskAut => M.evalField (zL : Ω))
    · refine hImg_fin.subset ?_
      rintro y ⟨M, hM, rfl⟩
      rcases hcov M hM with ⟨g, hg, hge⟩
      exact ⟨g, hg, hge⟩
    · exact (DiskAut.evalField_inj_of_transcendental hzL).injOn
  exact prop_5_2_two_rotations_infinite_proved RL RR hRL hRR J0 hJ0 hD_fin

/-! ### Part 5: Genus ≥ 2 (and Hurwitz finiteness) for every non-`(k=0, rot, rot)` diagram -/

/-- Apply Corollary 3.4 (`corollary_3_4_adjacent_gaps_proved`) to any two `GapInField E a`
joined by a connector `J`, supplying intermediate powers automatically via Lemma 3.2. -/
lemma genus_ge_two_of_two_gaps
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (E : IntermediateField ℂ Ω) (hE : IsFunctionField1 E)
    (g₁ g₂ : GapInField E a)
    (hg₁S : g₁.word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (hg₂S : g₂.word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (J : DiskAut) (hJ : J.IsConnector)
    (hadj : (g₂.leftEnd : Ω) = J.evalField (g₁.rightEnd : Ω)) :
    2 ≤ CT.genus E hE := by
  have hL1 := UltrafilterField.lemma_3_2_intermediate_powers_proved S a hIH g₁.word hg₁S g₁.above g₁.tuple g₁.isTuple
  have hL2 := UltrafilterField.lemma_3_2_intermediate_powers_proved S a hIH g₂.word hg₂S g₂.above g₂.tuple g₂.isTuple
  have hK1_le : IntermediateField.adjoin ℂ ({(g₁.tuple 0) ^ (a : ℕ), (g₁.tuple (Fin.last g₁.word.len)) ^ (a : ℕ)} : Set Ω) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · rw [← g₁.left_eq]; exact g₁.leftEnd.2
    · rw [← g₁.right_eq]; exact g₁.rightEnd.2
  have hK2_le : IntermediateField.adjoin ℂ ({(g₂.tuple 0) ^ (a : ℕ), (g₂.tuple (Fin.last g₂.word.len)) ^ (a : ℕ)} : Set Ω) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · rw [← g₂.left_eq]; exact g₂.leftEnd.2
    · rw [← g₂.right_eq]; exact g₂.rightEnd.2
  let u₁ : Fin (g₁.word.len + 1) → E := fun j => ⟨(g₁.tuple j) ^ (g₁.word.junctionGcd a j), hK1_le (hL1.1 j)⟩
  let u₂ : Fin (g₂.word.len + 1) → E := fun j => ⟨(g₂.tuple j) ^ (g₂.word.junctionGcd a j), hK2_le (hL2.1 j)⟩
  have htrans_pow : ∀ (w : ChainWord) (v : Fin (w.len + 1) → Ω) (hv : w.IsChainTuple v)
      (hmem : (v 0) ^ (w.junctionGcd a 0) ∈ E),
      Transcendental ℂ (⟨(v 0) ^ (w.junctionGcd a 0), hmem⟩ : E) := by
    intro w v hv hmem ⟨Q, hQ_ne, hQ_eval⟩
    apply hv.1
    have hval0 : Polynomial.aeval ((v 0) ^ (w.junctionGcd a 0)) Q = 0 := by
      have hcomm : E.val (Polynomial.aeval (⟨(v 0) ^ (w.junctionGcd a 0), hmem⟩ : E) Q) =
          Polynomial.aeval ((v 0) ^ (w.junctionGcd a 0)) Q :=
        (Polynomial.aeval_algHom_apply E.val _ Q).symm
      rw [← hcomm, hQ_eval, map_zero]
    have hg_pos : 0 < w.junctionGcd a 0 :=
      Nat.gcd_pos_of_pos_left _ (w.extLevel a (0 : Fin (w.len + 1)).castSucc).pos
    exact IsAlgebraic.of_pow hg_pos ⟨Q, hQ_ne, hval0⟩
  have hu1_end : ((u₁ (Fin.last g₁.word.len) : Ω) ^ ((a : ℕ) / g₁.word.junctionGcd a (Fin.last g₁.word.len))) =
      (g₁.rightEnd : Ω) := by
    have hdvd : g₁.word.junctionGcd a (Fin.last g₁.word.len) ∣ (a : ℕ) := by
      unfold ChainWord.junctionGcd ChainWord.extLevel
      have h1 : ¬ ((Fin.last g₁.word.len).succ : Fin (g₁.word.len + 2)).1 = 0 := by simp [Fin.last]
      have h2 : ¬ ((Fin.last g₁.word.len).succ : Fin (g₁.word.len + 2)).1 ≤ g₁.word.len := by simp [Fin.last]
      simp only [h1, h2, ↓reduceDIte]
      exact Nat.gcd_dvd_right _ _
    change ((g₁.tuple (Fin.last g₁.word.len)) ^ (g₁.word.junctionGcd a (Fin.last g₁.word.len))) ^
        ((a : ℕ) / g₁.word.junctionGcd a (Fin.last g₁.word.len)) = (g₁.rightEnd : Ω)
    rw [← pow_mul, Nat.mul_div_cancel' hdvd, ← g₁.right_eq]
  have hu2_start : ((u₂ 0 : Ω) ^ ((a : ℕ) / g₂.word.junctionGcd a 0)) = (g₂.leftEnd : Ω) := by
    have hdvd : g₂.word.junctionGcd a 0 ∣ (a : ℕ) := by
      unfold ChainWord.junctionGcd ChainWord.extLevel
      simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceDIte]
      exact Nat.gcd_dvd_left _ _
    change ((g₂.tuple 0) ^ (g₂.word.junctionGcd a 0)) ^ ((a : ℕ) / g₂.word.junctionGcd a 0) =
      (g₂.leftEnd : Ω)
    rw [← pow_mul, Nat.mul_div_cancel' hdvd, ← g₂.left_eq]
  exact corollary_3_4_adjacent_gaps_proved CT E hE a g₁.word g₂.word g₁.above g₂.above u₁ u₂
    (htrans_pow g₁.word g₁.tuple g₁.isTuple _) (htrans_pow g₂.word g₂.tuple g₂.isTuple _)
    hL1.2 hL2.2 J hJ (by rw [hu2_start, hu1_end]; exact hadj)

/-- Predicate asserting that `(P, hL, hR)` is NOT the `k = 0` two-rotation case. -/
def NotK0TwoRot {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E : IntermediateField ℂ Ω} {a : ℕ+}
    (P : PathData E a) {sL sR : E ≃ₐ[ℂ] E}
    (hL : EndAction E a P.zL sL) (hR : EndAction E a P.zR sR) : Prop :=
  0 < P.len ∨ (match hL with | .fold _ _ _ _ => True | .rotation _ _ _ => False) ∨
    (match hR with | .fold _ _ _ _ => True | .rotation _ _ _ => False)

/-- Section 5.2: every non-`(k=0, rot, rot)` path with two end actions on a function field `E`
has `2 ≤ CT.genus E hE` (and hence finite `Aut_ℂ(E)` by Hurwitz). -/
theorem prop_5_2_genus_ge_two
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (E : IntermediateField ℂ Ω) (hE : IsFunctionField1 E)
    (P : PathData E a)
    (hP_in : ∀ j : Fin P.len, (P.gaps j).word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (sL sR : E ≃ₐ[ℂ] E)
    (hL : EndAction E a P.zL sL) (hR : EndAction E a P.zR sR)
    (hL_in : hL.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (hR_in : hR.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (hnot0 : NotK0TwoRot P hL hR) :
    2 ≤ CT.genus E hE := by
  by_cases hge2 : 2 ≤ P.len
  · let j0 : Fin P.len := ⟨0, by omega⟩
    let j1 : Fin P.len := ⟨1, by omega⟩
    have hj01 : j0.1 + 1 < P.len := by dsimp [j0]; omega
    exact genus_ge_two_of_two_gaps CT S a hIH E hE (P.gaps j0) (P.gaps j1)
      (hP_in j0) (hP_in j1) (P.jMid j0 hj01) (P.jMid_conn j0 hj01)
      (P.jMid_eq j0 hj01)
  · by_cases hlen1 : P.len = 1
    · have hpos : 0 < P.len := by omega
      let g0 : GapInField E a := P.gaps ⟨0, hpos⟩
      cases hL with
      | fold gL _ hLL _ =>
        refine genus_ge_two_of_two_gaps CT S a hIH E hE gL.rev g0
          (gL.word.rev_inLevels hL_in) (hP_in ⟨0, hpos⟩) (P.jLeft hpos) (P.jLeft_conn hpos) ?_
        change (g0.leftEnd : Ω) = (P.jLeft hpos).evalField (gL.leftEnd : Ω)
        rw [hLL]
        exact P.jLeft_eq hpos
      | rotation RL hRL hactL =>
        obtain ⟨g0', hg0'_w, hg0'_L, _⟩ := g0.exists_mapByAut sL
        let J : DiskAut := P.jLeft hpos * DiskAut.ofCircle RL * (P.jLeft hpos)⁻¹
        have hJ : J.IsConnector := (prop_5_1_conj_rot_is_connector_proved (P.jLeft hpos)
          (P.jLeft_conn hpos) RL hRL).1
        refine genus_ge_two_of_two_gaps CT S a hIH E hE g0.rev g0'
          (g0.word.rev_inLevels (hP_in ⟨0, hpos⟩)) (hg0'_w ▸ hP_in ⟨0, hpos⟩) J hJ ?_
        change (g0'.leftEnd : Ω) = J.evalField (g0.leftEnd : Ω)
        rw [hg0'_L]
        have hJL_eq : (g0.leftEnd : Ω) = (P.jLeft hpos).evalField (P.zL : Ω) := P.jLeft_eq hpos
        have hsL_g0 : (sL g0.leftEnd : Ω) = (P.jLeft hpos).evalField (sL P.zL : Ω) := by
          have hg0_eq : g0.leftEnd = (P.jLeft hpos).evalField P.zL := Subtype.ext (by
            have h1 := DiskAut.map_evalField E.val (P.jLeft hpos) P.zL
            change (g0.leftEnd : Ω) = E.val ((P.jLeft hpos).evalField P.zL)
            rw [h1]; exact hJL_eq)
          have hmap := DiskAut.map_evalField (E.val.comp sL.toAlgHom) (P.jLeft hpos) P.zL
          rw [← hg0_eq] at hmap
          exact hmap
        rw [hsL_g0, hactL]
        have hL_trans : Transcendental ℂ (g0.leftEnd : Ω) := by
          rw [hJL_eq]; exact DiskAut.evalField_transcendental (P.jLeft hpos) P.zL_trans
        have hd1 := DiskAut.denom_ne_zero_of_transcendental (P.jLeft hpos)⁻¹ hL_trans
        have hd2 := DiskAut.denom_ne_zero_of_transcendental (DiskAut.ofCircle RL)
          (DiskAut.evalField_transcendental (P.jLeft hpos)⁻¹ hL_trans)
        have hd12 := DiskAut.denom_ne_zero_of_transcendental (DiskAut.ofCircle RL * (P.jLeft hpos)⁻¹) hL_trans
        have hd3 := DiskAut.denom_ne_zero_of_transcendental (P.jLeft hpos)
          (DiskAut.evalField_transcendental (DiskAut.ofCircle RL * (P.jLeft hpos)⁻¹) hL_trans)
        have hassoc : J = P.jLeft hpos * (DiskAut.ofCircle RL * (P.jLeft hpos)⁻¹) := mul_assoc ..
        rw [hassoc, DiskAut.mul_evalField (P.jLeft hpos) _ hd12 hd3,
          DiskAut.mul_evalField (DiskAut.ofCircle RL) (P.jLeft hpos)⁻¹ hd1 hd2,
          DiskAut.evalField_ofCircle, hJL_eq,
          (DiskAut.inv_evalField_evalField (P.jLeft hpos)
            (DiskAut.denom_ne_zero_of_transcendental (P.jLeft hpos) P.zL_trans)).2]
    · have hlen0 : P.len = 0 := by omega
      rcases P.zeroConnector hlen0 with ⟨J0, hJ0, hJ0_eq⟩
      cases hL with
      | fold gL _ hLL _ =>
        cases hR with
        | fold gR _ hRL _ =>
          refine genus_ge_two_of_two_gaps CT S a hIH E hE gL.rev gR
            (gL.word.rev_inLevels hL_in) hR_in J0 hJ0 ?_
          change (gR.leftEnd : Ω) = J0.evalField (gL.leftEnd : Ω)
          rw [hLL, hRL]
          exact hJ0_eq
        | rotation RR hRR hactR =>
          obtain ⟨gL', hgL'_w, hgL'_L, _⟩ := gL.exists_mapByAut sR
          let J : DiskAut := J0⁻¹ * DiskAut.ofCircle RR * J0
          have hJ : J.IsConnector := by
            have h1 := (prop_5_1_conj_rot_is_connector_proved J0⁻¹ (DiskAut.isConnector_inv hJ0) RR hRR).1
            simpa [inv_inv] using h1
          refine genus_ge_two_of_two_gaps CT S a hIH E hE gL.rev gL'
            (gL.word.rev_inLevels hL_in) (hgL'_w ▸ hL_in) J hJ ?_
          change (gL'.leftEnd : Ω) = J.evalField (gL.leftEnd : Ω)
          rw [hgL'_L, hLL]
          have hdJ0 := DiskAut.denom_ne_zero_of_transcendental J0 P.zL_trans
          have hJ0_inv_zR : J0⁻¹.evalField (P.zR : Ω) = (P.zL : Ω) := by
            rw [hJ0_eq]; exact (DiskAut.inv_evalField_evalField J0 hdJ0).2
          have hsR_zL : (sR P.zL : Ω) = J0⁻¹.evalField (sR P.zR : Ω) := by
            have hJ0inv_mem : J0⁻¹.evalField P.zR = P.zL := Subtype.ext (by
              have h1 := DiskAut.map_evalField E.val J0⁻¹ P.zR
              change E.val (J0⁻¹.evalField P.zR) = (P.zL : Ω)
              rw [h1]; exact hJ0_inv_zR)
            have hmap := DiskAut.map_evalField (E.val.comp sR.toAlgHom) J0⁻¹ P.zR
            rw [hJ0inv_mem] at hmap
            exact hmap
          rw [hsR_zL, hactR]
          have hdR := DiskAut.denom_ne_zero_of_transcendental (DiskAut.ofCircle RR)
            (DiskAut.evalField_transcendental J0 P.zL_trans)
          have hd12 := DiskAut.denom_ne_zero_of_transcendental (DiskAut.ofCircle RR * J0) P.zL_trans
          have hd3 := DiskAut.denom_ne_zero_of_transcendental J0⁻¹
            (DiskAut.evalField_transcendental (DiskAut.ofCircle RR * J0) P.zL_trans)
          have hassoc : J = J0⁻¹ * (DiskAut.ofCircle RR * J0) := mul_assoc ..
          rw [hassoc, DiskAut.mul_evalField J0⁻¹ _ hd12 hd3,
            DiskAut.mul_evalField (DiskAut.ofCircle RR) J0 hdJ0 hdR,
            DiskAut.evalField_ofCircle, ← hJ0_eq]
      | rotation RL hRL hactL =>
        cases hR with
        | rotation _ _ _ =>
          rcases hnot0 with hpos | hfalse | hfalse
          · omega
          · exact False.elim hfalse
          · exact False.elim hfalse
        | fold gR _ hRL_eq _ =>
          obtain ⟨gR', hgR'_w, hgR'_L, _⟩ := gR.exists_mapByAut sL
          let J : DiskAut := J0 * DiskAut.ofCircle RL * J0⁻¹
          have hJ : J.IsConnector := (prop_5_1_conj_rot_is_connector_proved J0 hJ0 RL hRL).1
          refine genus_ge_two_of_two_gaps CT S a hIH E hE gR.rev gR'
            (gR.word.rev_inLevels hR_in) (hgR'_w ▸ hR_in) J hJ ?_
          change (gR'.leftEnd : Ω) = J.evalField (gR.leftEnd : Ω)
          rw [hgR'_L, hRL_eq]
          have hsL_zR : (sL P.zR : Ω) = J0.evalField (sL P.zL : Ω) := by
            have hzR_eq : P.zR = J0.evalField P.zL := Subtype.ext (by
              have h1 := DiskAut.map_evalField E.val J0 P.zL
              change (P.zR : Ω) = E.val (J0.evalField P.zL)
              rw [h1]; exact hJ0_eq)
            have hmap := DiskAut.map_evalField (E.val.comp sL.toAlgHom) J0 P.zL
            rw [← hzR_eq] at hmap
            exact hmap
          rw [hsL_zR, hactL]
          have hd1 := DiskAut.denom_ne_zero_of_transcendental J0⁻¹ P.zR_trans
          have hd2 := DiskAut.denom_ne_zero_of_transcendental (DiskAut.ofCircle RL)
            (DiskAut.evalField_transcendental J0⁻¹ P.zR_trans)
          have hd12 := DiskAut.denom_ne_zero_of_transcendental (DiskAut.ofCircle RL * J0⁻¹) P.zR_trans
          have hd3 := DiskAut.denom_ne_zero_of_transcendental J0
            (DiskAut.evalField_transcendental (DiskAut.ofCircle RL * J0⁻¹) P.zR_trans)
          have hassoc : J = J0 * (DiskAut.ofCircle RL * J0⁻¹) := mul_assoc ..
          rw [hassoc, DiskAut.mul_evalField J0 _ hd12 hd3,
            DiskAut.mul_evalField (DiskAut.ofCircle RL) J0⁻¹ hd1 hd2,
            DiskAut.evalField_ofCircle, hJ0_eq,
            (DiskAut.inv_evalField_evalField J0
              (DiskAut.denom_ne_zero_of_transcendental J0 P.zL_trans)).2]

/-! ### Part 6: Strict lexicographic score drop on a finite set of displacement lists -/

lemma list_lex_irrefl (L : List ℝ) : ¬ List.Lex (· < ·) L L := by
  induction L with
  | nil => intro h; cases h
  | cons a tl ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl a hlt
    | cons htl => exact ih htl

lemma list_lex_trans {L₁ L₂ L₃ : List ℝ}
    (h12 : List.Lex (· < ·) L₁ L₂) (h23 : List.Lex (· < ·) L₂ L₃) :
    List.Lex (· < ·) L₁ L₃ := by
  induction h12 generalizing L₃ with
  | nil =>
    cases h23 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hab =>
    cases h23 with
    | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
    | cons _ => exact List.Lex.rel hab
  | cons _ ih =>
    cases h23 with
    | rel hbc => exact List.Lex.rel hbc
    | cons h23' => exact List.Lex.cons (ih h23')

/-- Optional displacement list of an `EndAction` (`none` = rotation, `some L` = fold). -/
def endActionDisp {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E : IntermediateField ℂ Ω} {a : ℕ+} {z : E} {s : E ≃ₐ[ℂ] E} :
    EndAction E a z s → Option (List ℝ)
  | .rotation _ _ _ => none
  | .fold g _ _ _ => some g.word.dispList

/-- Finite-valued lexicographic score of an optional displacement list (`none` = rotation). -/
def lexScore (Λ : Finset (List ℝ)) : Option (List ℝ) → ℕ
  | none => 0
  | some L => 1 + (Λ.filter (fun L' => List.Lex (· < ·) L L')).card

lemma lexScore_none_lt_some (Λ : Finset (List ℝ)) (L : List ℝ) :
    lexScore Λ none < lexScore Λ (some L) := by
  dsimp [lexScore]; omega

lemma prop_5_5_lex_score_lt (Λ : Finset (List ℝ)) {L₁ L₂ : List ℝ}
    (hL2 : L₂ ∈ Λ) (hlt : List.Lex (· < ·) L₁ L₂) :
    lexScore Λ (some L₂) < lexScore Λ (some L₁) := by
  dsimp [lexScore]
  have hss : Λ.filter (fun L' => List.Lex (· < ·) L₂ L') ⊂
      Λ.filter (fun L' => List.Lex (· < ·) L₁ L') := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, list_lex_trans hlt hx.2⟩
    · intro heq
      have hmem1 : L₂ ∈ Λ.filter (fun L' => List.Lex (· < ·) L₁ L') :=
        Finset.mem_filter.mpr ⟨hL2, hlt⟩
      rw [← heq, Finset.mem_filter] at hmem1
      exact list_lex_irrefl L₂ hmem1.2
  have hcard := Finset.card_lt_card hss
  omega

/-! ### Part 7: Path restriction, subpaths, leaf actions, and Proposition 5.1 -/

/-- Restrict a `PathData E a` to a subfield `E' ≤ E` containing all endpoints. -/
def pathRestrict {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E E' : IntermediateField ℂ Ω} {a : ℕ+} (P : PathData E a)
    (hzL : (P.zL : Ω) ∈ E') (hzR : (P.zR : Ω) ∈ E')
    (hgL : ∀ j : Fin P.len, ((P.gaps j).leftEnd : Ω) ∈ E')
    (hgR : ∀ j : Fin P.len, ((P.gaps j).rightEnd : Ω) ∈ E') : PathData E' a where
  len := P.len
  zL := ⟨P.zL, hzL⟩
  zR := ⟨P.zR, hzR⟩
  zL_trans := P.zL_trans
  zR_trans := P.zR_trans
  zeroConnector := P.zeroConnector
  gaps := fun j => (P.gaps j).restrict (hgL j) (hgR j)
  jLeft := P.jLeft
  jLeft_conn := P.jLeft_conn
  jLeft_eq := P.jLeft_eq
  jRight := P.jRight
  jRight_conn := P.jRight_conn
  jRight_eq := P.jRight_eq
  jMid := P.jMid
  jMid_conn := P.jMid_conn
  jMid_eq := P.jMid_eq

/-- Restrict an `EndAction` along an `s`-invariant subfield `E' ≤ E`. -/
def restrictAut {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E E' : IntermediateField ℂ Ω} (hE' : E' ≤ E) (s : E ≃ₐ[ℂ] E)
    (hinv : ∀ x : E', (s ⟨x.1, hE' x.2⟩ : Ω) ∈ E')
    (hinv_symm : ∀ x : E', (s.symm ⟨x.1, hE' x.2⟩ : Ω) ∈ E') : E' ≃ₐ[ℂ] E' where
  toFun x := ⟨(s ⟨x.1, hE' x.2⟩ : Ω), hinv x⟩
  invFun x := ⟨(s.symm ⟨x.1, hE' x.2⟩ : Ω), hinv_symm x⟩
  left_inv x := Subtype.ext (congrArg (fun y : E => (y : Ω)) (s.symm_apply_apply ⟨x.1, hE' x.2⟩))
  right_inv x := Subtype.ext (congrArg (fun y : E => (y : Ω)) (s.apply_symm_apply ⟨x.1, hE' x.2⟩))
  map_mul' a b := Subtype.ext (congrArg (fun y : E => (y : Ω)) (map_mul s ⟨a.1, hE' a.2⟩ ⟨b.1, hE' b.2⟩))
  map_add' a b := Subtype.ext (congrArg (fun y : E => (y : Ω)) (map_add s ⟨a.1, hE' a.2⟩ ⟨b.1, hE' b.2⟩))
  commutes' c := Subtype.ext (congrArg (fun y : E => (y : Ω)) (s.commutes c))

def endActionRestrict {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E E' : IntermediateField ℂ Ω} (hE' : E' ≤ E) {a : ℕ+} {z : E} (hz : (z : Ω) ∈ E')
    {s : E ≃ₐ[ℂ] E} (hinv : ∀ x : E', (s ⟨x.1, hE' x.2⟩ : Ω) ∈ E')
    (hinv_symm : ∀ x : E', (s.symm ⟨x.1, hE' x.2⟩ : Ω) ∈ E')
    (ea : EndAction E a z s) :
    EndAction E' a ⟨z, hz⟩ (restrictAut hE' s hinv hinv_symm) :=
  match ea with
  | .rotation ρ hρ hact => .rotation ρ hρ hact
  | .fold g hfold hL hR =>
    .fold (g.restrict (hL ▸ hz) (by
      have hmem : (s z : Ω) ∈ E' := hinv ⟨z.1, hz⟩
      rw [hR]; exact hmem)) hfold
      (Subtype.ext (by change (g.leftEnd : Ω) = (z : Ω); exact congrArg Subtype.val hL))
      (Subtype.ext (by change (g.rightEnd : Ω) = (s z : Ω); exact congrArg Subtype.val hR))

lemma endActionRestrict_inLevels {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E E' : IntermediateField ℂ Ω} (hE' : E' ≤ E) {a : ℕ+} {z : E} (hz : (z : Ω) ∈ E')
    {s : E ≃ₐ[ℂ] E} (hinv : ∀ x : E', (s ⟨x.1, hE' x.2⟩ : Ω) ∈ E')
    (hinv_symm : ∀ x : E', (s.symm ⟨x.1, hE' x.2⟩ : Ω) ∈ E')
    (ea : EndAction E a z s) {S : Set ℕ+} (hS : ea.InLevels S) :
    (endActionRestrict hE' hz hinv hinv_symm ea).InLevels S := by
  cases ea <;> exact hS

/-- Cast an `EndAction` along an equality of endpoints without dependent-motive friction. -/
def endActionCast {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E : IntermediateField ℂ Ω} {a : ℕ+} {z₁ z₂ : E} {σ : E ≃ₐ[ℂ] E}
    (hz : z₁ = z₂) (ea : EndAction E a z₁ σ) : EndAction E a z₂ σ :=
  hz ▸ ea

lemma endActionCast_inLevels {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E : IntermediateField ℂ Ω} {a : ℕ+} {z₁ z₂ : E} {σ : E ≃ₐ[ℂ] E}
    (hz : z₁ = z₂) (ea : EndAction E a z₁ σ) {S : Set ℕ+} :
    (endActionCast hz ea).InLevels S ↔ ea.InLevels S := by
  subst hz; rfl

lemma endActionCast_disp {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E : IntermediateField ℂ Ω} {a : ℕ+} {z₁ z₂ : E} {σ : E ≃ₐ[ℂ] E}
    (hz : z₁ = z₂) (ea : EndAction E a z₁ σ) :
    endActionDisp (endActionCast hz ea) = endActionDisp ea := by
  subst hz; rfl

/-- Conjugate an `EndAction E a (h z) σ` by `h : E ≃ₐ[ℂ] E` to obtain an `EndAction` at `z`
for `h⁻¹ * σ * h` with identical `InLevels` and `endActionDisp`. -/
lemma endAction_exists_conjByAut {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    {E : IntermediateField ℂ Ω} {a : ℕ+} {z : E} {σ : E ≃ₐ[ℂ] E} (h : E ≃ₐ[ℂ] E)
    (ea : EndAction E a (h z) σ) {S : Set ℕ+} (heaS : ea.InLevels S) :
    ∃ ea' : EndAction E a z (h⁻¹ * σ * h),
      ea'.InLevels S ∧ endActionDisp ea' = endActionDisp ea := by
  cases ea with
  | rotation ρ hρ hact =>
    refine ⟨.rotation ρ hρ ?_, trivial, rfl⟩
    have h1 : σ (h z) = algebraMap ℂ E (ρ : ℂ) * h z := Subtype.ext hact
    have h2 := congrArg h.symm h1
    rw [map_mul, AlgEquiv.commutes, h.symm_apply_apply] at h2
    exact congrArg (fun y : E => (y : Ω)) h2
  | fold g hfold hL hR =>
    obtain ⟨g', hg'_w, hg'_L, hg'_R⟩ := g.exists_mapByAut h⁻¹
    have hL' : g'.leftEnd = z := by
      rw [hg'_L, hL]; exact h.symm_apply_apply z
    have hR' : g'.rightEnd = (h⁻¹ * σ * h) z := by
      rw [hg'_R, hR]; rfl
    refine ⟨.fold g' (hg'_w ▸ hfold) hL' hR', ?_, ?_⟩
    · change g'.word.InLevels S
      rw [hg'_w]
      exact heaS
    · simp [endActionDisp, hg'_w]

/-- Prefix subpath of `P` of length `j.1 < P.len`, ending at `(P.gaps j).leftEnd`. -/
def pathPrefix {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E : IntermediateField ℂ Ω} {a : ℕ+} (P : PathData E a) (j : Fin P.len) :
    PathData E a where
  len := j.1
  zL := P.zL
  zR := (P.gaps j).leftEnd
  zL_trans := P.zL_trans
  zR_trans := by
    rw [(P.gaps j).left_eq]
    intro halg
    exact (P.gaps j).isTuple.1 (IsAlgebraic.of_pow a.pos halg)
  zeroConnector := fun hj0 =>
    ⟨P.jLeft (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2),
      P.jLeft_conn _,
      by
        have hj_eq : j = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.2⟩ := Fin.ext hj0
        rw [hj_eq]
        exact P.jLeft_eq _⟩
  gaps := fun i => P.gaps ⟨i.1, lt_trans i.2 j.2⟩
  jLeft := fun _ => P.jLeft (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
  jLeft_conn := fun _ => P.jLeft_conn _
  jLeft_eq := fun _ => P.jLeft_eq _
  jRight := fun hjpos => (P.jMid ⟨j.1 - 1, by omega⟩ (by dsimp; omega))⁻¹
  jRight_conn := fun hjpos => DiskAut.isConnector_inv (P.jMid_conn ⟨j.1 - 1, by omega⟩ (by dsimp; omega))
  jRight_eq := fun hjpos => by
    have hmid := P.jMid_eq ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
    have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin P.len) = j := Fin.ext (by dsimp; omega)
    rw [hidx] at hmid
    have htrans_r : Transcendental ℂ (((P.gaps ⟨j.1 - 1, by omega⟩).rightEnd : Ω)) := by
      rw [(P.gaps ⟨j.1 - 1, by omega⟩).right_eq]
      intro halg
      exact (P.gaps ⟨j.1 - 1, by omega⟩).isTuple.transcendental_all _ (IsAlgebraic.of_pow a.pos halg)
    have hinv := (DiskAut.inv_evalField_evalField (P.jMid ⟨j.1 - 1, by omega⟩ (by dsimp; omega))
      (DiskAut.denom_ne_zero_of_transcendental _ htrans_r)).2
    rw [hmid, hinv]
  jMid := fun i hi => P.jMid ⟨i.1, lt_trans i.2 j.2⟩ (lt_trans hi j.2)
  jMid_conn := fun i hi => P.jMid_conn ⟨i.1, lt_trans i.2 j.2⟩ (lt_trans hi j.2)
  jMid_eq := fun i hi => P.jMid_eq ⟨i.1, lt_trans i.2 j.2⟩ (lt_trans hi j.2)

/-- Suffix subpath of `P` of length `P.len - 1 - j.1 < P.len`, starting at `(P.gaps j).rightEnd`. -/
def pathSuffix {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {E : IntermediateField ℂ Ω} {a : ℕ+} (P : PathData E a) (j : Fin P.len) :
    PathData E a where
  len := P.len - 1 - j.1
  zL := (P.gaps j).rightEnd
  zR := P.zR
  zL_trans := by
    rw [(P.gaps j).right_eq]
    intro halg
    exact (P.gaps j).isTuple.transcendental_all _ (IsAlgebraic.of_pow a.pos halg)
  zR_trans := P.zR_trans
  zeroConnector := fun hj_last =>
    ⟨(P.jRight (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2))⁻¹,
      DiskAut.isConnector_inv (P.jRight_conn _),
      by
        have hpos : 0 < P.len := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
        have hj_eq : j = ⟨P.len - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        have hreq := P.jRight_eq hpos
        have hinv := (DiskAut.inv_evalField_evalField (P.jRight hpos)
          (DiskAut.denom_ne_zero_of_transcendental _ P.zR_trans)).2
        rw [hreq, hinv]⟩
  gaps := fun i => P.gaps ⟨j.1 + 1 + i.1, by omega⟩
  jLeft := fun hpos => P.jMid j (by omega)
  jLeft_conn := fun hpos => P.jMid_conn j (by omega)
  jLeft_eq := fun hpos => by
    have h1 := P.jMid_eq j (by omega)
    have hidx : (⟨j.1 + 1 + 0, by omega⟩ : Fin P.len) = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp)
    simpa [hidx] using h1
  jRight := fun _ => P.jRight (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
  jRight_conn := fun _ => P.jRight_conn _
  jRight_eq := fun hpos => by
    have hidx : (⟨j.1 + 1 + (P.len - 1 - j.1 - 1), by omega⟩ : Fin P.len) = ⟨P.len - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [hidx] using P.jRight_eq (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
  jMid := fun i hi => P.jMid ⟨j.1 + 1 + i.1, by omega⟩ (by dsimp; omega)
  jMid_conn := fun i hi => P.jMid_conn ⟨j.1 + 1 + i.1, by omega⟩ (by dsimp; omega)
  jMid_eq := fun i hi => by
    have h1 := P.jMid_eq ⟨j.1 + 1 + i.1, by omega⟩ (by dsimp; omega)
    have hidx : (⟨j.1 + 1 + (i.1 + 1), by omega⟩ : Fin P.len) = ⟨j.1 + 1 + i.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [hidx] using h1

/-- Produce an `EndAction` at the leaf endpoint `g.rightEnd` from Lemma 3.2 + Lemma 4.1 +
Section 5.5 displacement growth! -/
lemma leaf_action_from_lemma_4_1
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (E Q : IntermediateField ℂ Ω) (hQE : Q ≤ E) (hprop : Q ≠ E)
    (g : GapInField E a) (hgS : g.word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (hyQ : (g.leftEnd : Ω) ∈ Q)
    (hgen : E = Q ⊔ IntermediateField.adjoin ℂ ({(g.rightEnd : Ω)} : Set Ω)) :
    ∃ (σ : E ≃ₐ[ℂ] E) (ea : EndAction E a g.rightEnd σ),
      ea.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) ∧
      (match ea with
       | .rotation _ _ _ => True
       | .fold gFold _ _ _ => List.Lex (· < ·) g.word.dispList.reverse gFold.word.dispList) := by
  have hL32 := UltrafilterField.lemma_3_2_intermediate_powers_proved S a hIH g.word hgS g.above g.tuple g.isTuple
  have hK_le_E : IntermediateField.adjoin ℂ
      ({(g.tuple 0) ^ (a : ℕ), (g.tuple (Fin.last g.word.len)) ^ (a : ℕ)} : Set Ω) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · rw [← g.left_eq]; exact g.leftEnd.2
    · rw [← g.right_eq]; exact g.rightEnd.2
  have huE : ∀ j : Fin (g.word.len + 1), (g.tuple j) ^ (g.word.junctionGcd a j) ∈ E :=
    fun j => hK_le_E (hL32.1 j)
  have hzGen : ∀ x : Ω, x ∈ E ↔ x ∈ IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {(g.rightEnd : Ω)}) := by
    have hsup_eq : Q ⊔ IntermediateField.adjoin ℂ ({(g.rightEnd : Ω)} : Set Ω) =
        IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {(g.rightEnd : Ω)}) := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · exact fun x hx => IntermediateField.subset_adjoin ℂ _ (Or.inl hx)
        · rw [IntermediateField.adjoin_le_iff]
          rintro _ rfl
          exact IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)
      · rw [IntermediateField.adjoin_le_iff]
        rintro x (hx | rfl)
        · exact (le_sup_left : Q ≤ Q ⊔ _) hx
        · exact (le_sup_right : _ ≤ Q ⊔ _) (IntermediateField.subset_adjoin ℂ _ rfl)
    intro x
    exact SetLike.ext_iff.mp (hgen.trans hsup_eq) x
  obtain ⟨σ, _, _, hcase⟩ := lemma_4_1_end_action_proved a g.word g.above g.tuple g.isTuple
    E Q hQE hprop huE (g.left_eq ▸ hyQ) g.rightEnd g.right_eq hzGen
  rcases hcase with ⟨lam, n, _, hlam_ne1, _, hact⟩ |
    ⟨i, p, θ, lam, _, _, _, hlam_exp, hsin, hD, vFold, hvFold, hvF0, hvFL⟩
  · exact ⟨σ, .rotation lam hlam_ne1 hact, trivial, trivial⟩
  · let D : DiskAut := g.word.maps i * DiskAut.ofCircle lam * (g.word.maps i)⁻¹
    let wFold : ChainWord := g.word.foldFromGap i D hD
    let gFold : GapInField E a :=
      { word := wFold
        above := g.word.foldFromGap_above g.above i D hD
        tuple := vFold
        isTuple := hvFold
        leftEnd := g.rightEnd
        rightEnd := σ g.rightEnd
        left_eq := hvF0.symm
        right_eq := hvFL.symm }
    have hlam_eq : lam = Circle.exp θ := Circle.coe_injective (by
      rw [hlam_exp, Circle.coe_exp])
    have hD_gt : (g.word.maps i)⁻¹.displacement < D.displacement := by
      have hcos := (prop_5_5_displacement_cosine_proved (g.word.maps i) (g.word.all_connectors i) 1 1 θ).2.2.2 hsin
      simpa [D, hlam_eq] using hcos.2.2
    have hlex : List.Lex (· < ·) g.word.dispList.reverse wFold.dispList :=
      prop_5_5_fold_palindromic_and_lex_growth_proved.2 g.word i D hD hD_gt
    exact ⟨σ, .fold gFold (g.word.foldFromGap_isFold i D hD) rfl rfl,
      g.word.foldFromGap_inLevels hgS i D hD, hlex⟩

/-- Main Section 5 theorem (Proposition 5.1): proved by strong induction on path length `k`,
outer induction on `[E : ℂ(z_L)]`, and inner induction on the finite lexicographic displacement
score. -/
theorem proposition_5_1_path_proved
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (CT : CurveTheory Ω)
    (S : Finset ℕ+) (a : ℕ+)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (F : IntermediateField ℂ Ω) (hF : IsFunctionField1 F)
    (P : PathData F a)
    (hP_in : ∀ j : Fin P.len, (P.gaps j).word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (sL sR : F ≃ₐ[ℂ] F)
    (hL : EndAction F a P.zL sL) (hR : EndAction F a P.zR sR)
    (hL_in : hL.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (hR_in : hR.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+)) :
    ¬ (Subgroup.closure ({sL, sR} : Set (F ≃ₐ[ℂ] F)) : Set (F ≃ₐ[ℂ] F)).Finite := by
  classical
  -- Strong induction on `k = P.len`
  suffices hmain : ∀ (k : ℕ) (F : IntermediateField ℂ Ω) (hF : IsFunctionField1 F)
      (P : PathData F a) (_hlen : P.len = k)
      (_hP_in : ∀ j : Fin P.len, (P.gaps j).word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
      (sL sR : F ≃ₐ[ℂ] F)
      (hL : EndAction F a P.zL sL) (hR : EndAction F a P.zR sR)
      (_hL_in : hL.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
      (_hR_in : hR.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+)),
      ¬ (Subgroup.closure ({sL, sR} : Set (F ≃ₐ[ℂ] F)) : Set (F ≃ₐ[ℂ] F)).Finite by
    exact hmain P.len F hF P rfl hP_in sL sR hL hR hL_in hR_in
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihLen =>
    intro F hF P hlen hP_in sL sR hL hR hL_in hR_in hfin_init
    -- Outer induction on `d = Module.finrank (ℂ(P.zL)) E` for subfields `E ≤ F` containing all endpoints of `P`
    suffices hdeg : ∀ (d : ℕ) (E : IntermediateField ℂ Ω) (hEF : E ≤ F)
        (hzL : (P.zL : Ω) ∈ E) (hzR : (P.zR : Ω) ∈ E)
        (hgL : ∀ j : Fin P.len, ((P.gaps j).leftEnd : Ω) ∈ E)
        (hgR : ∀ j : Fin P.len, ((P.gaps j).rightEnd : Ω) ∈ E)
        (_hd : Module.finrank (IntermediateField.adjoin ℂ ({(⟨P.zL, hzL⟩ : E)} : Set E)) E = d)
        (sL sR : E ≃ₐ[ℂ] E)
        (hL : EndAction E a ⟨P.zL, hzL⟩ sL) (hR : EndAction E a ⟨P.zR, hzR⟩ sR)
        (_hL_in : hL.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
        (_hR_in : hR.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+)),
        ¬ (Subgroup.closure ({sL, sR} : Set (E ≃ₐ[ℂ] E)) : Set (E ≃ₐ[ℂ] E)).Finite by
      exact hdeg _ F le_rfl P.zL.2 P.zR.2 (fun j => (P.gaps j).leftEnd.2)
        (fun j => (P.gaps j).rightEnd.2) rfl sL sR hL hR hL_in hR_in hfin_init
    intro d
    induction d using Nat.strong_induction_on with
    | h d ihDeg =>
      intro E hEF hzL hzR hgL hgR hd sL sR hL hR hL_in hR_in hH_fin
      let PE : PathData E a := pathRestrict P hzL hzR hgL hgR
      have hPE_len : PE.len = k := hlen
      have hPE_in : ∀ j : Fin PE.len, (PE.gaps j).word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) := hP_in
      obtain ⟨hE_ff, hE_fin⟩ := isFunctionField1_of_le hF hEF hzL P.zL_trans
      -- Rule out `(k = 0, rotation, rotation)` immediately
      have hNot0_or_contra : NotK0TwoRot PE hL hR := by
        by_cases hpos : 0 < PE.len
        · exact Or.inl hpos
        · have hlen0 : PE.len = 0 := by omega
          cases hL with
          | fold _ _ _ _ => exact Or.inr (Or.inl trivial)
          | rotation RL hRL hactL =>
            cases hR with
            | fold _ _ _ _ => exact Or.inr (Or.inr trivial)
            | rotation RR hRR hactR =>
              rcases PE.zeroConnector hlen0 with ⟨J0, hJ0, hJ0_eq⟩
              exact absurd hH_fin (prop_5_2_k0_two_rotations E PE.zL PE.zR PE.zL_trans
                J0 hJ0 hJ0_eq sL sR RL RR hRL hRR hactL hactR)
      -- By `prop_5_2_genus_ge_two`, `2 ≤ CT.genus E hE_ff`, so `Aut_ℂ(E)` is FINITE!
      have hgenus_E : 2 ≤ CT.genus E hE_ff :=
        prop_5_2_genus_ge_two CT S a hIH E hE_ff PE hPE_in sL sR hL hR hL_in hR_in hNot0_or_contra
      have _ : Finite (E ≃ₐ[ℂ] E) := CT.hurwitz_finite hE_ff hgenus_E
      -- Build the finite sets `ΛL, ΛR : Finset (List ℝ)` of all possible displacement lists at `zL`, `zR` in `E`
      let ZL : Set Ω := Set.range (fun τ : E ≃ₐ[ℂ] E => (τ PE.zL : Ω))
      let ZR : Set Ω := Set.range (fun τ : E ≃ₐ[ℂ] E => (τ PE.zR : Ω))
      have hZL_fin : ZL.Finite := Set.finite_range _
      have hZR_fin : ZR.Finite := Set.finite_range _
      have hΛL_fin := UltrafilterField.chainWord_dispList_finite_of_finite_endpoints S a hIH (PE.zL : Ω) ZL hZL_fin
      have hΛR_fin := UltrafilterField.chainWord_dispList_finite_of_finite_endpoints S a hIH (PE.zR : Ω) ZR hZR_fin
      let ΛL : Finset (List ℝ) := hΛL_fin.toFinset
      let ΛR : Finset (List ℝ) := hΛR_fin.toFinset
      have hmem_ΛL : ∀ {τ : E ≃ₐ[ℂ] E} (g : GapInField E a),
          g.word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) →
          g.leftEnd = PE.zL → g.rightEnd = τ PE.zL → g.word.dispList ∈ ΛL := by
        intro τ g hgS hgl hgr
        exact hΛL_fin.mem_toFinset.mpr
          ⟨g.word, g.tuple, hgS, g.isTuple, g.left_eq.symm.trans (congrArg Subtype.val hgl),
            ⟨τ, (g.right_eq.symm.trans (congrArg Subtype.val hgr)).symm⟩, rfl⟩
      have hmem_ΛR : ∀ {τ : E ≃ₐ[ℂ] E} (g : GapInField E a),
          g.word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) →
          g.leftEnd = PE.zR → g.rightEnd = τ PE.zR → g.word.dispList ∈ ΛR := by
        intro τ g hgS hgl hgr
        exact hΛR_fin.mem_toFinset.mpr
          ⟨g.word, g.tuple, hgS, g.isTuple, g.left_eq.symm.trans (congrArg Subtype.val hgl),
            ⟨τ, (g.right_eq.symm.trans (congrArg Subtype.val hgr)).symm⟩, rfl⟩
      -- Inner strong induction on `score = lexScore ΛL (endActionDisp hL) + lexScore ΛR (endActionDisp hR)` at FIXED `E`!
      suffices hscore : ∀ (sc : ℕ) (sL sR : E ≃ₐ[ℂ] E)
          (hL : EndAction E a PE.zL sL) (hR : EndAction E a PE.zR sR)
          (_hL_in : hL.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
          (_hR_in : hR.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
          (_hsc : lexScore ΛL (endActionDisp hL) + lexScore ΛR (endActionDisp hR) = sc),
          False by
        exact hscore _ sL sR hL hR hL_in hR_in rfl
      intro sc
      induction sc using Nat.strong_induction_on with
      | h sc ihScore =>
        intro sL sR hL hR hL_in hR_in hsc
        -- First rule out `(k = 0, rotation, rotation)` (could arise after fold -> rotation conversion!)
        have hNot0 : NotK0TwoRot PE hL hR := by
          by_cases hpos : 0 < PE.len
          · exact Or.inl hpos
          · have hlen0 : PE.len = 0 := by omega
            cases hL with
            | fold _ _ _ _ => exact Or.inr (Or.inl trivial)
            | rotation RL hRL hactL =>
              cases hR with
              | fold _ _ _ _ => exact Or.inr (Or.inr trivial)
              | rotation RR hRR hactR =>
                rcases PE.zeroConnector hlen0 with ⟨J0, hJ0, hJ0_eq⟩
                exact absurd (Set.toFinite _) (prop_5_2_k0_two_rotations E PE.zL PE.zR PE.zL_trans
                  J0 hJ0 hJ0_eq sL sR RL RR hRL hRR hactL hactR)
        let H : Subgroup (E ≃ₐ[ℂ] E) := Subgroup.closure ({sL, sR} : Set (E ≃ₐ[ℂ] E))
        let _ : Fintype H := Fintype.ofFinite H
        -- Base slot coordinates `baseSlots : Fin (PE.len + 1) → E`
        let baseSlots : Fin (PE.len + 1) → E := fun i =>
          if hi0 : i.1 = 0 then PE.zL
          else (PE.gaps ⟨i.1 - 1, by omega⟩).rightEnd
        have hbase_trans : ∀ i : Fin (PE.len + 1), Transcendental ℂ (baseSlots i : Ω) := by
          intro i
          dsimp [baseSlots]
          split_ifs with hi0
          · exact PE.zL_trans
          · rw [(PE.gaps ⟨i.1 - 1, by omega⟩).right_eq]
            intro halg
            exact (PE.gaps ⟨i.1 - 1, by omega⟩).isTuple.transcendental_all _ (IsAlgebraic.of_pow a.pos halg)
        let slotSub : H → Fin (PE.len + 1) → IntermediateField ℂ Ω := fun g i =>
          IntermediateField.adjoin ℂ ({(g.1 (baseSlots i) : Ω)} : Set Ω)
        have hslot_le_E : ∀ g i, slotSub g i ≤ E := by
          intro g i
          rw [IntermediateField.adjoin_le_iff]
          rintro _ rfl
          exact (g.1 (baseSlots i)).2
        -- Check `E_orb := ⨆ (g : H) (i : Fin (PE.len + 1)), slotSub g i ≤ E`
        let V : Finset (IntermediateField ℂ Ω) :=
          Finset.univ.image (fun p : H × Fin (PE.len + 1) => slotSub p.1 p.2)
        let genField : Finset (IntermediateField ℂ Ω) → IntermediateField ℂ Ω :=
          fun U => U.sup id
        let Eorb : IntermediateField ℂ Ω := genField V
        have hEorb_le : Eorb ≤ E := by
          dsimp [Eorb, genField]
          rw [Finset.sup_le_iff]
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨⟨g, i⟩, _, rfl⟩
          exact hslot_le_E g i
        -- Verify every slot endpoint (and `PE.zL`, `PE.zR`, all gap endpoints) belongs to `slotSub g i`
        have hslot_aut_trans : ∀ (g : E ≃ₐ[ℂ] E) (x : E),
            Transcendental ℂ (x : Ω) → Transcendental ℂ (g x : Ω) := by
          intro g x hx ⟨Q, hQ_ne, hQ_eval⟩
          apply hx
          refine ⟨Q, hQ_ne, ?_⟩
          have h1 : (E.val.comp g.toAlgHom) (Polynomial.aeval x Q) = 0 := by
            rw [← Polynomial.aeval_algHom_apply]
            exact hQ_eval
          have h2 : Polynomial.aeval x Q = 0 :=
            (E.val.comp g.toAlgHom).injective (h1.trans (map_zero _).symm)
          have h3 := congrArg E.val h2
          rw [map_zero, ← Polynomial.aeval_algHom_apply] at h3
          exact h3
        have hslot_left_eq : ∀ (g : H) (j : Fin PE.len),
            IntermediateField.adjoin ℂ ({(g.1 (PE.gaps j).leftEnd : Ω)} : Set Ω) =
              slotSub g j.castSucc := by
          intro g j
          by_cases hj0 : j.1 = 0
          · have hposPE : 0 < PE.len := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
            have hj_eq : j = ⟨0, hposPE⟩ := Fin.ext hj0
            have hJL := PE.jLeft_eq hposPE
            rw [← hj_eq] at hJL
            have hmap : (g.1 (PE.gaps j).leftEnd : Ω) = (PE.jLeft hposPE).evalField (g.1 PE.zL : Ω) := by
              have hEqE : (PE.gaps j).leftEnd = (PE.jLeft hposPE).evalField PE.zL := Subtype.ext (by
                have h1 := DiskAut.map_evalField E.val (PE.jLeft hposPE) PE.zL
                change ((PE.gaps j).leftEnd : Ω) = E.val ((PE.jLeft hposPE).evalField PE.zL)
                rw [h1]; exact hJL)
              have h2 := DiskAut.map_evalField (E.val.comp g.1.toAlgHom) (PE.jLeft hposPE) PE.zL
              rw [← hEqE] at h2
              exact h2
            rw [hmap, DiskAut.adjoin_evalField_eq _ (hslot_aut_trans g.1 PE.zL PE.zL_trans)]
            dsimp [slotSub, baseSlots, Fin.castSucc]
            simp only [hj0, ↓reduceDIte]
          · let j' : Fin PE.len := ⟨j.1 - 1, by omega⟩
            have hj'lt : j'.1 + 1 < PE.len := by dsimp [j']; omega
            have hJM := PE.jMid_eq j' hj'lt
            have hidx : (⟨j'.1 + 1, hj'lt⟩ : Fin PE.len) = j := Fin.ext (by dsimp [j']; omega)
            rw [hidx] at hJM
            have hmap : (g.1 (PE.gaps j).leftEnd : Ω) =
                (PE.jMid j' hj'lt).evalField (g.1 (PE.gaps j').rightEnd : Ω) := by
              have hEqE : (PE.gaps j).leftEnd = (PE.jMid j' hj'lt).evalField (PE.gaps j').rightEnd := Subtype.ext (by
                have h1 := DiskAut.map_evalField E.val (PE.jMid j' hj'lt) (PE.gaps j').rightEnd
                change ((PE.gaps j).leftEnd : Ω) = E.val ((PE.jMid j' hj'lt).evalField _)
                rw [h1]; exact hJM)
              have h2 := DiskAut.map_evalField (E.val.comp g.1.toAlgHom) (PE.jMid j' hj'lt) (PE.gaps j').rightEnd
              rw [← hEqE] at h2
              exact h2
            have hr_trans : Transcendental ℂ ((PE.gaps j').rightEnd : Ω) := by
              rw [(PE.gaps j').right_eq]
              intro halg
              exact (PE.gaps j').isTuple.transcendental_all _ (IsAlgebraic.of_pow a.pos halg)
            rw [hmap, DiskAut.adjoin_evalField_eq _ (hslot_aut_trans g.1 _ hr_trans)]
            dsimp [slotSub, baseSlots, Fin.castSucc, j']
            simp only [hj0, ↓reduceDIte]
        have hslot_right_eq : ∀ (g : H) (j : Fin PE.len),
            IntermediateField.adjoin ℂ ({(g.1 (PE.gaps j).rightEnd : Ω)} : Set Ω) =
              slotSub g j.succ := by
          intro g j
          dsimp [slotSub, baseSlots]
        have hslot_zR_eq : ∀ (g : H),
            IntermediateField.adjoin ℂ ({(g.1 PE.zR : Ω)} : Set Ω) =
              slotSub g (Fin.last PE.len) := by
          intro g
          by_cases hpos : 0 < PE.len
          · have hJR := PE.jRight_eq hpos
            have hmap : (g.1 (PE.gaps ⟨PE.len - 1, by omega⟩).rightEnd : Ω) =
                (PE.jRight hpos).evalField (g.1 PE.zR : Ω) := by
              have hEqE : (PE.gaps ⟨PE.len - 1, by omega⟩).rightEnd = (PE.jRight hpos).evalField PE.zR := Subtype.ext (by
                have h1 := DiskAut.map_evalField E.val (PE.jRight hpos) PE.zR
                change ((PE.gaps ⟨PE.len - 1, by omega⟩).rightEnd : Ω) = E.val ((PE.jRight hpos).evalField PE.zR)
                rw [h1]; exact hJR)
              have h2 := DiskAut.map_evalField (E.val.comp g.1.toAlgHom) (PE.jRight hpos) PE.zR
              rw [← hEqE] at h2
              exact h2
            have h1 := DiskAut.adjoin_evalField_eq (PE.jRight hpos) (hslot_aut_trans g.1 PE.zR PE.zR_trans)
            rw [← hmap] at h1
            rw [← h1]
            have hne0 : PE.len ≠ 0 := by omega
            dsimp [slotSub, baseSlots]
            simp only [hne0, ↓reduceDIte]
          · have hlen0 : PE.len = 0 := by omega
            rcases PE.zeroConnector hlen0 with ⟨J0, _, hJ0_eq⟩
            have hmap : (g.1 PE.zR : Ω) = J0.evalField (g.1 PE.zL : Ω) := by
              have hEqE : PE.zR = J0.evalField PE.zL := Subtype.ext (by
                have h1 := DiskAut.map_evalField E.val J0 PE.zL
                change (PE.zR : Ω) = E.val (J0.evalField PE.zL)
                rw [h1]; exact hJ0_eq)
              have h2 := DiskAut.map_evalField (E.val.comp g.1.toAlgHom) J0 PE.zL
              rw [← hEqE] at h2
              exact h2
            rw [hmap, DiskAut.adjoin_evalField_eq J0 (hslot_aut_trans g.1 PE.zL PE.zL_trans)]
            dsimp [slotSub, baseSlots]
            simp only [hlen0, ↓reduceDIte]
        -- Helper: `Eorb` contains all endpoints of `P` and is `H`-invariant!
        have hslot_le_Eorb : ∀ g i, slotSub g i ≤ Eorb := fun g i =>
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨(g, i), Finset.mem_univ _, rfl⟩)
        have hEorb_zL : (P.zL : Ω) ∈ Eorb := by
          have : (PE.zL : Ω) ∈ slotSub 1 0 := by
            dsimp [slotSub, baseSlots]
            exact IntermediateField.subset_adjoin ℂ _ rfl
          exact hslot_le_Eorb 1 0 this
        have hEorb_zR : (P.zR : Ω) ∈ Eorb := by
          have : (PE.zR : Ω) ∈ slotSub 1 (Fin.last PE.len) := by
            have h1 := hslot_zR_eq 1
            simp only [OneMemClass.coe_one, AlgEquiv.one_apply] at h1
            rw [← h1]
            exact IntermediateField.subset_adjoin ℂ _ rfl
          exact hslot_le_Eorb 1 (Fin.last PE.len) this
        have hEorb_gL : ∀ j : Fin P.len, ((P.gaps j).leftEnd : Ω) ∈ Eorb := by
          intro j
          let jE : Fin PE.len := j
          have : ((PE.gaps jE).leftEnd : Ω) ∈ slotSub 1 jE.castSucc := by
            have h1 := hslot_left_eq 1 jE
            simp only [OneMemClass.coe_one, AlgEquiv.one_apply] at h1
            rw [← h1]
            exact IntermediateField.subset_adjoin ℂ _ rfl
          exact hslot_le_Eorb 1 jE.castSucc this
        have hEorb_gR : ∀ j : Fin P.len, ((P.gaps j).rightEnd : Ω) ∈ Eorb := by
          intro j
          let jE : Fin PE.len := j
          have : ((PE.gaps jE).rightEnd : Ω) ∈ slotSub 1 jE.succ := by
            have h1 := hslot_right_eq 1 jE
            simp only [OneMemClass.coe_one, AlgEquiv.one_apply] at h1
            rw [← h1]
            exact IntermediateField.subset_adjoin ℂ _ rfl
          exact hslot_le_Eorb 1 jE.succ this
        have hEorb_H_inv : ∀ (h : H) (x : Eorb), (h.1 ⟨x.1, hEorb_le x.2⟩ : Ω) ∈ Eorb := by
          intro h x
          let T : IntermediateField ℂ Ω :=
            { carrier := { y : Ω | ∃ hyE : y ∈ E, (h.1 ⟨y, hyE⟩ : Ω) ∈ Eorb }
              mul_mem' := by
                rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
                refine ⟨E.mul_mem ha hb, ?_⟩
                have hmul : h.1 ⟨a * b, E.mul_mem ha hb⟩ = h.1 ⟨a, ha⟩ * h.1 ⟨b, hb⟩ :=
                  map_mul h.1 ⟨a, ha⟩ ⟨b, hb⟩
                change (h.1 ⟨a * b, E.mul_mem ha hb⟩ : Ω) ∈ Eorb
                rw [hmul]
                exact Eorb.mul_mem ha' hb'
              one_mem' := ⟨E.one_mem, by
                have h1 : (h.1 1 : Ω) = 1 := congrArg Subtype.val (map_one h.1)
                change (h.1 1 : Ω) ∈ Eorb; rw [h1]; exact Eorb.one_mem⟩
              add_mem' := by
                rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
                refine ⟨E.add_mem ha hb, ?_⟩
                have hadd : h.1 ⟨a + b, E.add_mem ha hb⟩ = h.1 ⟨a, ha⟩ + h.1 ⟨b, hb⟩ :=
                  map_add h.1 ⟨a, ha⟩ ⟨b, hb⟩
                change (h.1 ⟨a + b, E.add_mem ha hb⟩ : Ω) ∈ Eorb
                rw [hadd]
                exact Eorb.add_mem ha' hb'
              zero_mem' := ⟨E.zero_mem, by
                have h0 : (h.1 0 : Ω) = 0 := congrArg Subtype.val (map_zero h.1)
                change (h.1 0 : Ω) ∈ Eorb; rw [h0]; exact Eorb.zero_mem⟩
              inv_mem' := by
                rintro a ⟨ha, ha'⟩
                refine ⟨E.inv_mem ha, ?_⟩
                have hinv : h.1 ⟨a⁻¹, E.inv_mem ha⟩ = (h.1 ⟨a, ha⟩)⁻¹ := map_inv₀ h.1 ⟨a, ha⟩
                change (h.1 ⟨a⁻¹, E.inv_mem ha⟩ : Ω) ∈ Eorb
                rw [hinv]
                exact Eorb.inv_mem ha'
              algebraMap_mem' := fun c => ⟨E.algebraMap_mem c, by
                have hc : (h.1 (algebraMap ℂ E c) : Ω) = algebraMap ℂ Ω c :=
                  congrArg Subtype.val (h.1.commutes c)
                change (h.1 (algebraMap ℂ E c) : Ω) ∈ Eorb
                rw [hc]
                exact Eorb.algebraMap_mem c⟩ }
          have hleT : Eorb ≤ T := by
            dsimp [Eorb, genField]
            rw [Finset.sup_le_iff]
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨⟨g, i⟩, _, rfl⟩
            dsimp only [id_eq]
            rw [IntermediateField.adjoin_le_iff]
            rintro _ rfl
            refine ⟨(g.1 (baseSlots i)).2, ?_⟩
            have hmem : ((h * g).1 (baseSlots i) : Ω) ∈ slotSub (h * g) i :=
              IntermediateField.subset_adjoin ℂ _ rfl
            exact hslot_le_Eorb (h * g) i hmem
          rcases hleT x.2 with ⟨_, hx'⟩
          exact hx'
        -- If `Eorb < E`, drop to the OUTER induction on `d`!
        by_cases hEorb_lt : Eorb < E
        · have hd_lt : Module.finrank (IntermediateField.adjoin ℂ ({(⟨P.zL, hEorb_zL⟩ : Eorb)} : Set Eorb)) Eorb < d :=
            hd ▸ finrank_lt_of_strict_subfield hEorb_lt hEorb_zL hE_fin
          let sL_H : H := ⟨sL, Subgroup.subset_closure (Or.inl rfl)⟩
          let sR_H : H := ⟨sR, Subgroup.subset_closure (Or.inr rfl)⟩
          let sL' : Eorb ≃ₐ[ℂ] Eorb :=
            restrictAut hEorb_le sL (hEorb_H_inv sL_H) (hEorb_H_inv sL_H⁻¹)
          let sR' : Eorb ≃ₐ[ℂ] Eorb :=
            restrictAut hEorb_le sR (hEorb_H_inv sR_H) (hEorb_H_inv sR_H⁻¹)
          let hL' := endActionRestrict hEorb_le hEorb_zL (hEorb_H_inv sL_H) (hEorb_H_inv sL_H⁻¹) hL
          let hR' := endActionRestrict hEorb_le hEorb_zR (hEorb_H_inv sR_H) (hEorb_H_inv sR_H⁻¹) hR
          -- Image of `H` in `Aut_ℂ(Eorb)` is finite (since `H` is finite)
          have hfin' : (Subgroup.closure ({sL', sR'} : Set (Eorb ≃ₐ[ℂ] Eorb)) : Set (Eorb ≃ₐ[ℂ] Eorb)).Finite := by
            let resHom : H →* (Eorb ≃ₐ[ℂ] Eorb) :=
              { toFun := fun g => restrictAut hEorb_le g.1 (hEorb_H_inv g) (hEorb_H_inv g⁻¹)
                map_one' := by ext x; rfl
                map_mul' := fun g₁ g₂ => by ext x; rfl }
            have hle_range : Subgroup.closure ({sL', sR'} : Set (Eorb ≃ₐ[ℂ] Eorb)) ≤ resHom.range := by
              rw [Subgroup.closure_le]
              rintro _ (rfl | rfl)
              · exact ⟨sL_H, rfl⟩
              · exact ⟨sR_H, rfl⟩
            exact (Set.finite_range resHom).subset hle_range
          exact ihDeg _ hd_lt Eorb (le_trans hEorb_le hEF) hEorb_zL hEorb_zR hEorb_gL hEorb_gR
            rfl sL' sR' hL' hR'
            (endActionRestrict_inLevels hEorb_le hEorb_zL _ _ hL hL_in)
            (endActionRestrict_inLevels hEorb_le hEorb_zR _ _ hR hR_in) hfin'
        · -- Otherwise `Eorb = E`! Build the connected finite graph on `V`!
          have hE_eq_Eorb : E = Eorb := ((eq_or_lt_of_le hEorb_le).resolve_right hEorb_lt).symm
          let sL_H : H := ⟨sL, Subgroup.subset_closure (Or.inl rfl)⟩
          let sR_H : H := ⟨sR, Subgroup.subset_closure (Or.inr rfl)⟩
          -- Adjacency `adj v₁ v₂` via original gaps and fold end-action edges
          let isFoldL : Prop := match hL with | .fold _ _ _ _ => True | .rotation _ _ _ => False
          let isFoldR : Prop := match hR with | .fold _ _ _ _ => True | .rotation _ _ _ => False
          let adj : IntermediateField ℂ Ω → IntermediateField ℂ Ω → Prop := fun v₁ v₂ =>
            (∃ (g : H) (j : Fin PE.len),
              (v₁ = slotSub g j.castSucc ∧ v₂ = slotSub g j.succ) ∨
              (v₁ = slotSub g j.succ ∧ v₂ = slotSub g j.castSucc)) ∨
            (isFoldL ∧ ∃ g : H,
              (v₁ = slotSub g 0 ∧ v₂ = slotSub (g * sL_H) 0) ∨
              (v₁ = slotSub (g * sL_H) 0 ∧ v₂ = slotSub g 0)) ∨
            (isFoldR ∧ ∃ g : H,
              (v₁ = slotSub g (Fin.last PE.len) ∧ v₂ = slotSub (g * sR_H) (Fin.last PE.len)) ∨
              (v₁ = slotSub (g * sR_H) (Fin.last PE.len) ∧ v₂ = slotSub g (Fin.last PE.len)))
          have hadj_sym : ∀ v₁ v₂, adj v₁ v₂ → adj v₂ v₁ := by
            rintro v₁ v₂ (⟨g, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
              ⟨hF, g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hF, g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
            · exact Or.inl ⟨g, j, Or.inr ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨g, j, Or.inl ⟨rfl, rfl⟩⟩
            · exact Or.inr (Or.inl ⟨hF, g, Or.inr ⟨rfl, rfl⟩⟩)
            · exact Or.inr (Or.inl ⟨hF, g, Or.inl ⟨rfl, rfl⟩⟩)
            · exact Or.inr (Or.inr ⟨hF, g, Or.inr ⟨rfl, rfl⟩⟩)
            · exact Or.inr (Or.inr ⟨hF, g, Or.inl ⟨rfl, rfl⟩⟩)
          have hmemV : ∀ g i, slotSub g i ∈ V := fun g i =>
            Finset.mem_image.mpr ⟨(g, i), Finset.mem_univ _, rfl⟩
          -- Prove `ConnectedIn adj V`!
          have hreach_slot_zero : ∀ (g : H) (i : Fin (PE.len + 1)),
              ∃ n, ReachIn adj V (slotSub g 0) (slotSub g i) n := by
            intro g i
            have hstep : ∀ (m : ℕ) (hm : m ≤ PE.len),
                ∃ n, ReachIn adj V (slotSub g 0) (slotSub g ⟨m, by omega⟩) n := by
              intro m
              induction m with
              | zero => intro _; exact ⟨0, ReachIn.refl (hmemV g 0)⟩
              | succ m ih =>
                intro hm
                obtain ⟨n, hn⟩ := ih (Nat.le_of_lt hm)
                refine ⟨n + 1, ReachIn.step hn (hmemV g ⟨m + 1, by omega⟩) ?_⟩
                exact Or.inl ⟨g, ⟨m, hm⟩, Or.inl ⟨rfl, rfl⟩⟩
            exact hstep i.1 (Nat.lt_succ_iff.mp i.2)
          have hreach_mul_sL : ∀ g : H,
              ∃ n, ReachIn adj V (slotSub g 0) (slotSub (g * sL_H) 0) n := by
            intro g
            cases hL with
            | fold _ _ _ _ =>
              exact ⟨1, ReachIn.step (ReachIn.refl (hmemV g 0)) (hmemV (g * sL_H) 0)
                (Or.inr (Or.inl ⟨trivial, g, Or.inl ⟨rfl, rfl⟩⟩))⟩
            | rotation RL _ hactL =>
              have heq : slotSub (g * sL_H) 0 = slotSub g 0 := by
                have h1 : ((g * sL_H).1 PE.zL : Ω) = (DiskAut.ofCircle RL).evalField (g.1 PE.zL : Ω) := by
                  have hEqE : sL PE.zL = (DiskAut.ofCircle RL).evalField PE.zL := Subtype.ext (by
                    change (sL PE.zL : Ω) = E.val ((DiskAut.ofCircle RL).evalField PE.zL)
                    rw [DiskAut.map_evalField E.val, DiskAut.evalField_ofCircle]; exact hactL)
                  have hmap := DiskAut.map_evalField (E.val.comp g.1.toAlgHom) (DiskAut.ofCircle RL) PE.zL
                  rw [← hEqE] at hmap
                  exact hmap
                change IntermediateField.adjoin ℂ ({((g * sL_H).1 PE.zL : Ω)} : Set Ω) =
                  IntermediateField.adjoin ℂ ({(g.1 PE.zL : Ω)} : Set Ω)
                rw [h1, DiskAut.adjoin_evalField_eq _ (hslot_aut_trans g.1 PE.zL PE.zL_trans)]
              rw [heq]
              exact ⟨0, ReachIn.refl (hmemV g 0)⟩
          have hreach_mul_sR : ∀ g : H,
              ∃ n, ReachIn adj V (slotSub g (Fin.last PE.len)) (slotSub (g * sR_H) (Fin.last PE.len)) n := by
            intro g
            cases hR with
            | fold _ _ _ _ =>
              exact ⟨1, ReachIn.step (ReachIn.refl (hmemV g (Fin.last PE.len)))
                (hmemV (g * sR_H) (Fin.last PE.len))
                (Or.inr (Or.inr ⟨trivial, g, Or.inl ⟨rfl, rfl⟩⟩))⟩
            | rotation RR _ hactR =>
              have heq : slotSub (g * sR_H) (Fin.last PE.len) = slotSub g (Fin.last PE.len) := by
                rw [← hslot_zR_eq (g * sR_H), ← hslot_zR_eq g]
                have h1 : ((g * sR_H).1 PE.zR : Ω) = (DiskAut.ofCircle RR).evalField (g.1 PE.zR : Ω) := by
                  have hEqE : sR PE.zR = (DiskAut.ofCircle RR).evalField PE.zR := Subtype.ext (by
                    change (sR PE.zR : Ω) = E.val ((DiskAut.ofCircle RR).evalField PE.zR)
                    rw [DiskAut.map_evalField E.val, DiskAut.evalField_ofCircle]; exact hactR)
                  have hmap := DiskAut.map_evalField (E.val.comp g.1.toAlgHom) (DiskAut.ofCircle RR) PE.zR
                  rw [← hEqE] at hmap
                  exact hmap
                rw [h1, DiskAut.adjoin_evalField_eq _ (hslot_aut_trans g.1 PE.zR PE.zR_trans)]
              rw [heq]
              exact ⟨0, ReachIn.refl (hmemV g (Fin.last PE.len))⟩
          have hreach_from_1 : ∀ g : H, ∃ n, ReachIn adj V (slotSub 1 0) (slotSub g 0) n := by
            -- Induct on `g.1 ∈ Subgroup.closure {sL, sR}` via right multiplication by generators!
            have hgen_reach : ∀ x : E ≃ₐ[ℂ] E, (hx : x ∈ H) →
                ∃ n, ReachIn adj V (slotSub 1 0) (slotSub ⟨x, hx⟩ 0) n := by
              intro x hx
              induction hx using Subgroup.closure_induction with
              | mem y hy =>
                rcases hy with rfl | rfl
                · simpa using hreach_mul_sL 1
                · obtain ⟨n1, hr1⟩ := hreach_slot_zero 1 (Fin.last PE.len)
                  obtain ⟨n2, hr2⟩ := hreach_mul_sR 1
                  obtain ⟨n3, hr3⟩ := hreach_slot_zero sR_H (Fin.last PE.len)
                  exact ⟨n1 + n2 + n3, reachIn_trans (reachIn_trans hr1 hr2) (reachIn_symm hadj_sym hr3)⟩
              | one => exact ⟨0, ReachIn.refl (hmemV 1 0)⟩
              | mul x y hx hy ihx ihy =>
                -- Left-multiply the path `1 ~> y` by `x`!
                have hleft_mul : ∀ (a : H) {u v : IntermediateField ℂ Ω} {n : ℕ},
                    ReachIn adj V u v n →
                    ∀ (g₁ g₂ : H) (i₁ i₂ : Fin (PE.len + 1)),
                      u = slotSub g₁ i₁ → v = slotSub g₂ i₂ →
                      ∃ m, ReachIn adj V (slotSub (a * g₁) i₁) (slotSub (a * g₂) i₂) m := by
                  intro a u v n hr
                  induction hr with
                  | refl _ =>
                    intro g₁ g₂ i₁ i₂ hu hv
                    have heq : slotSub g₁ i₁ = slotSub g₂ i₂ := hu.symm.trans hv
                    -- Since `a.1` is an automorphism of `E`, `slotSub (a * g₁) i₁ = slotSub (a * g₂) i₂`!
                    have ha_eq : slotSub (a * g₁) i₁ = slotSub (a * g₂) i₂ := by
                      let aMap : IntermediateField ℂ Ω → IntermediateField ℂ Ω := fun K =>
                        IntermediateField.adjoin ℂ (Set.range (fun z : { y : E // (y : Ω) ∈ K } => (a.1 z.1 : Ω)))
                      -- Direct containment both ways using `g₁(baseSlots i₁) ∈ ℂ(g₂(baseSlots i₂))`
                      have hsub_tr : ∀ (p₁ p₂ : H) (k₁ k₂ : Fin (PE.len + 1)),
                          slotSub p₁ k₁ ≤ slotSub p₂ k₂ → slotSub (a * p₁) k₁ ≤ slotSub (a * p₂) k₂ := by
                        intro p₁ p₂ k₁ k₂ hle
                        rw [IntermediateField.adjoin_le_iff]
                        rintro _ rfl
                        have hmem : (p₁.1 (baseSlots k₁) : Ω) ∈ slotSub p₂ k₂ :=
                          hle (IntermediateField.subset_adjoin ℂ _ rfl)
                        let T : IntermediateField ℂ Ω :=
                          { carrier := { z : Ω | ∃ hzE : z ∈ E, (a.1 ⟨z, hzE⟩ : Ω) ∈ slotSub (a * p₂) k₂ }
                            mul_mem' := by
                              rintro x y ⟨h1, h1'⟩ ⟨h2, h2'⟩
                              refine ⟨E.mul_mem h1 h2, ?_⟩
                              have hm : a.1 ⟨x * y, E.mul_mem h1 h2⟩ = a.1 ⟨x, h1⟩ * a.1 ⟨y, h2⟩ :=
                                map_mul a.1 ⟨x, h1⟩ ⟨y, h2⟩
                              change (a.1 ⟨x * y, E.mul_mem h1 h2⟩ : Ω) ∈ _; rw [hm]; exact (slotSub _ _).mul_mem h1' h2'
                            one_mem' := ⟨E.one_mem, by
                              have h1 : (a.1 1 : Ω) = 1 := congrArg Subtype.val (map_one a.1)
                              change (a.1 1 : Ω) ∈ _; rw [h1]; exact (slotSub _ _).one_mem⟩
                            add_mem' := by
                              rintro x y ⟨h1, h1'⟩ ⟨h2, h2'⟩
                              refine ⟨E.add_mem h1 h2, ?_⟩
                              have ha1 : a.1 ⟨x + y, E.add_mem h1 h2⟩ = a.1 ⟨x, h1⟩ + a.1 ⟨y, h2⟩ :=
                                map_add a.1 ⟨x, h1⟩ ⟨y, h2⟩
                              change (a.1 ⟨x + y, E.add_mem h1 h2⟩ : Ω) ∈ _; rw [ha1]; exact (slotSub _ _).add_mem h1' h2'
                            zero_mem' := ⟨E.zero_mem, by
                              have h0 : (a.1 0 : Ω) = 0 := congrArg Subtype.val (map_zero a.1)
                              change (a.1 0 : Ω) ∈ _; rw [h0]; exact (slotSub _ _).zero_mem⟩
                            inv_mem' := by
                              rintro x ⟨h1, h1'⟩
                              refine ⟨E.inv_mem h1, ?_⟩
                              have hi : a.1 ⟨x⁻¹, E.inv_mem h1⟩ = (a.1 ⟨x, h1⟩)⁻¹ := map_inv₀ a.1 ⟨x, h1⟩
                              change (a.1 ⟨x⁻¹, E.inv_mem h1⟩ : Ω) ∈ _; rw [hi]; exact (slotSub _ _).inv_mem h1'
                            algebraMap_mem' := fun c => ⟨E.algebraMap_mem c, by
                              have hc : (a.1 (algebraMap ℂ E c) : Ω) = algebraMap ℂ Ω c :=
                                congrArg Subtype.val (a.1.commutes c)
                              change (a.1 (algebraMap ℂ E c) : Ω) ∈ _; rw [hc]; exact (slotSub _ _).algebraMap_mem c⟩ }
                        have hleT : slotSub p₂ k₂ ≤ T := by
                          rw [IntermediateField.adjoin_le_iff]
                          rintro _ rfl
                          exact ⟨(p₂.1 (baseSlots k₂)).2, IntermediateField.subset_adjoin ℂ _ rfl⟩
                        exact (hleT hmem).2
                      exact le_antisymm (hsub_tr g₁ g₂ i₁ i₂ heq.le) (hsub_tr g₂ g₁ i₂ i₁ heq.symm.le)
                    rw [ha_eq]
                    exact ⟨0, ReachIn.refl (hmemV (a * g₂) i₂)⟩
                  | @step v_mid _ _ huv hw hadj ih =>
                    intro g₁ g₂ i₁ i₂ hu hv
                    have hv_mem : v_mid ∈ V := by
                      cases huv with
                      | refl h => exact h
                      | step _ h _ => exact h
                    rcases Finset.mem_image.mp hv_mem with ⟨⟨gm, im⟩, _, hgm⟩
                    obtain ⟨m1, hm1⟩ := ih g₁ gm i₁ im hu hgm.symm
                    -- Transport the single edge `slotSub gm im --adj--> slotSub g₂ i₂` by left-multiplying by `a`!
                    have hadj_a : adj (slotSub (a * gm) im) (slotSub (a * g₂) i₂) := by
                      have ha_cong : ∀ (p₁ p₂ : H) (k₁ k₂ : Fin (PE.len + 1)),
                          slotSub p₁ k₁ = slotSub p₂ k₂ → slotSub (a * p₁) k₁ = slotSub (a * p₂) k₂ := by
                        intro p₁ p₂ k₁ k₂ heq
                        have hsub_tr : ∀ (q₁ q₂ : H) (r₁ r₂ : Fin (PE.len + 1)),
                            slotSub q₁ r₁ ≤ slotSub q₂ r₂ → slotSub (a * q₁) r₁ ≤ slotSub (a * q₂) r₂ := by
                          intro q₁ q₂ r₁ r₂ hle
                          rw [IntermediateField.adjoin_le_iff]
                          rintro _ rfl
                          have hmem : (q₁.1 (baseSlots r₁) : Ω) ∈ slotSub q₂ r₂ :=
                            hle (IntermediateField.subset_adjoin ℂ _ rfl)
                          let T : IntermediateField ℂ Ω :=
                            { carrier := { z : Ω | ∃ hzE : z ∈ E, (a.1 ⟨z, hzE⟩ : Ω) ∈ slotSub (a * q₂) r₂ }
                              mul_mem' := by
                                rintro x y ⟨h1, h1'⟩ ⟨h2, h2'⟩
                                refine ⟨E.mul_mem h1 h2, ?_⟩
                                have hm : a.1 ⟨x * y, E.mul_mem h1 h2⟩ = a.1 ⟨x, h1⟩ * a.1 ⟨y, h2⟩ :=
                                  map_mul a.1 ⟨x, h1⟩ ⟨y, h2⟩
                                change (a.1 ⟨x * y, E.mul_mem h1 h2⟩ : Ω) ∈ _; rw [hm]; exact (slotSub _ _).mul_mem h1' h2'
                              one_mem' := ⟨E.one_mem, by
                                have h1 : (a.1 1 : Ω) = 1 := congrArg Subtype.val (map_one a.1)
                                change (a.1 1 : Ω) ∈ _; rw [h1]; exact (slotSub _ _).one_mem⟩
                              add_mem' := by
                                rintro x y ⟨h1, h1'⟩ ⟨h2, h2'⟩
                                refine ⟨E.add_mem h1 h2, ?_⟩
                                have ha1 : a.1 ⟨x + y, E.add_mem h1 h2⟩ = a.1 ⟨x, h1⟩ + a.1 ⟨y, h2⟩ :=
                                  map_add a.1 ⟨x, h1⟩ ⟨y, h2⟩
                                change (a.1 ⟨x + y, E.add_mem h1 h2⟩ : Ω) ∈ _; rw [ha1]; exact (slotSub _ _).add_mem h1' h2'
                              zero_mem' := ⟨E.zero_mem, by
                                have h0 : (a.1 0 : Ω) = 0 := congrArg Subtype.val (map_zero a.1)
                                change (a.1 0 : Ω) ∈ _; rw [h0]; exact (slotSub _ _).zero_mem⟩
                              inv_mem' := by
                                rintro x ⟨h1, h1'⟩
                                refine ⟨E.inv_mem h1, ?_⟩
                                have hi : a.1 ⟨x⁻¹, E.inv_mem h1⟩ = (a.1 ⟨x, h1⟩)⁻¹ := map_inv₀ a.1 ⟨x, h1⟩
                                change (a.1 ⟨x⁻¹, E.inv_mem h1⟩ : Ω) ∈ _; rw [hi]; exact (slotSub _ _).inv_mem h1'
                              algebraMap_mem' := fun c => ⟨E.algebraMap_mem c, by
                                have hc : (a.1 (algebraMap ℂ E c) : Ω) = algebraMap ℂ Ω c :=
                                  congrArg Subtype.val (a.1.commutes c)
                                change (a.1 (algebraMap ℂ E c) : Ω) ∈ _; rw [hc]; exact (slotSub _ _).algebraMap_mem c⟩ }
                          have hleT : slotSub q₂ r₂ ≤ T := by
                            rw [IntermediateField.adjoin_le_iff]
                            rintro _ rfl
                            exact ⟨(q₂.1 (baseSlots r₂)).2, IntermediateField.subset_adjoin ℂ _ rfl⟩
                          exact (hleT hmem).2
                        exact le_antisymm (hsub_tr p₁ p₂ k₁ k₂ heq.le) (hsub_tr p₂ p₁ k₂ k₁ heq.symm.le)
                      rw [← hgm, hv] at hadj
                      rcases hadj with ⟨g, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
                        ⟨hF, g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hF, g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                      · exact Or.inl ⟨a * g, j, Or.inl ⟨ha_cong _ _ _ _ h1, ha_cong _ _ _ _ h2⟩⟩
                      · exact Or.inl ⟨a * g, j, Or.inr ⟨ha_cong _ _ _ _ h1, ha_cong _ _ _ _ h2⟩⟩
                      · exact Or.inr (Or.inl ⟨hF, a * g, Or.inl
                          ⟨ha_cong _ _ _ _ h1, by rw [mul_assoc]; exact ha_cong _ _ _ _ h2⟩⟩)
                      · exact Or.inr (Or.inl ⟨hF, a * g, Or.inr
                          ⟨by rw [mul_assoc]; exact ha_cong _ _ _ _ h1, ha_cong _ _ _ _ h2⟩⟩)
                      · exact Or.inr (Or.inr ⟨hF, a * g, Or.inl
                          ⟨ha_cong _ _ _ _ h1, by rw [mul_assoc]; exact ha_cong _ _ _ _ h2⟩⟩)
                      · exact Or.inr (Or.inr ⟨hF, a * g, Or.inr
                          ⟨by rw [mul_assoc]; exact ha_cong _ _ _ _ h1, ha_cong _ _ _ _ h2⟩⟩)
                    exact ⟨m1 + 1, ReachIn.step hm1 (hmemV (a * g₂) i₂) hadj_a⟩
                obtain ⟨n1, hr1⟩ := ihx
                obtain ⟨n2, hr2⟩ := ihy
                obtain ⟨n3, hr3⟩ := hleft_mul ⟨x, hx⟩ hr2 1 ⟨y, hy⟩ 0 0 rfl rfl
                rw [mul_one] at hr3
                exact ⟨n1 + n3, reachIn_trans hr1 hr3⟩
              | inv x hx ihx =>
                -- Left-multiply the reversed path `x ~> 1` by `x⁻¹`!
                obtain ⟨n1, hr1⟩ := ihx
                have hrev := reachIn_symm hadj_sym hr1
                have hleft_inv : ∀ {u v : IntermediateField ℂ Ω} {n : ℕ},
                    ReachIn adj V u v n →
                    ∀ (g₁ g₂ : H) (i₁ i₂ : Fin (PE.len + 1)),
                      u = slotSub g₁ i₁ → v = slotSub g₂ i₂ →
                      ∃ m, ReachIn adj V (slotSub (⟨x, hx⟩⁻¹ * g₁) i₁) (slotSub (⟨x, hx⟩⁻¹ * g₂) i₂) m := by
                  let aH : H := ⟨x, hx⟩⁻¹
                  intro u v n hr
                  have ha_cong : ∀ (p₁ p₂ : H) (k₁ k₂ : Fin (PE.len + 1)),
                      slotSub p₁ k₁ = slotSub p₂ k₂ → slotSub (aH * p₁) k₁ = slotSub (aH * p₂) k₂ := by
                    intro p₁ p₂ k₁ k₂ heq
                    have hsub_tr : ∀ (q₁ q₂ : H) (r₁ r₂ : Fin (PE.len + 1)),
                        slotSub q₁ r₁ ≤ slotSub q₂ r₂ → slotSub (aH * q₁) r₁ ≤ slotSub (aH * q₂) r₂ := by
                      intro q₁ q₂ r₁ r₂ hle
                      rw [IntermediateField.adjoin_le_iff]
                      rintro _ rfl
                      have hmem : (q₁.1 (baseSlots r₁) : Ω) ∈ slotSub q₂ r₂ :=
                        hle (IntermediateField.subset_adjoin ℂ _ rfl)
                      let T : IntermediateField ℂ Ω :=
                        { carrier := { z : Ω | ∃ hzE : z ∈ E, (aH.1 ⟨z, hzE⟩ : Ω) ∈ slotSub (aH * q₂) r₂ }
                          mul_mem' := by
                            rintro x y ⟨h1, h1'⟩ ⟨h2, h2'⟩
                            refine ⟨E.mul_mem h1 h2, ?_⟩
                            have hm : aH.1 ⟨x * y, E.mul_mem h1 h2⟩ = aH.1 ⟨x, h1⟩ * aH.1 ⟨y, h2⟩ :=
                              map_mul aH.1 ⟨x, h1⟩ ⟨y, h2⟩
                            change (aH.1 ⟨x * y, E.mul_mem h1 h2⟩ : Ω) ∈ _; rw [hm]; exact (slotSub _ _).mul_mem h1' h2'
                          one_mem' := ⟨E.one_mem, by
                            have h1 : (aH.1 1 : Ω) = 1 := congrArg Subtype.val (map_one aH.1)
                            change (aH.1 1 : Ω) ∈ _; rw [h1]; exact (slotSub _ _).one_mem⟩
                          add_mem' := by
                            rintro x y ⟨h1, h1'⟩ ⟨h2, h2'⟩
                            refine ⟨E.add_mem h1 h2, ?_⟩
                            have ha1 : aH.1 ⟨x + y, E.add_mem h1 h2⟩ = aH.1 ⟨x, h1⟩ + aH.1 ⟨y, h2⟩ :=
                              map_add aH.1 ⟨x, h1⟩ ⟨y, h2⟩
                            change (aH.1 ⟨x + y, E.add_mem h1 h2⟩ : Ω) ∈ _; rw [ha1]; exact (slotSub _ _).add_mem h1' h2'
                          zero_mem' := ⟨E.zero_mem, by
                            have h0 : (aH.1 0 : Ω) = 0 := congrArg Subtype.val (map_zero aH.1)
                            change (aH.1 0 : Ω) ∈ _; rw [h0]; exact (slotSub _ _).zero_mem⟩
                          inv_mem' := by
                            rintro x ⟨h1, h1'⟩
                            refine ⟨E.inv_mem h1, ?_⟩
                            have hi : aH.1 ⟨x⁻¹, E.inv_mem h1⟩ = (aH.1 ⟨x, h1⟩)⁻¹ := map_inv₀ aH.1 ⟨x, h1⟩
                            change (aH.1 ⟨x⁻¹, E.inv_mem h1⟩ : Ω) ∈ _; rw [hi]; exact (slotSub _ _).inv_mem h1'
                          algebraMap_mem' := fun c => ⟨E.algebraMap_mem c, by
                            have hc : (aH.1 (algebraMap ℂ E c) : Ω) = algebraMap ℂ Ω c :=
                              congrArg Subtype.val (aH.1.commutes c)
                            change (aH.1 (algebraMap ℂ E c) : Ω) ∈ _; rw [hc]; exact (slotSub _ _).algebraMap_mem c⟩ }
                      have hleT : slotSub q₂ r₂ ≤ T := by
                        rw [IntermediateField.adjoin_le_iff]
                        rintro _ rfl
                        exact ⟨(q₂.1 (baseSlots r₂)).2, IntermediateField.subset_adjoin ℂ _ rfl⟩
                      exact (hleT hmem).2
                    exact le_antisymm (hsub_tr p₁ p₂ k₁ k₂ heq.le) (hsub_tr p₂ p₁ k₂ k₁ heq.symm.le)
                  induction hr with
                  | refl _ =>
                    intro g₁ g₂ i₁ i₂ hu hv
                    rw [ha_cong g₁ g₂ i₁ i₂ (hu.symm.trans hv)]
                    exact ⟨0, ReachIn.refl (hmemV (aH * g₂) i₂)⟩
                  | @step v_mid _ _ huv _ hadj ih =>
                    intro g₁ g₂ i₁ i₂ hu hv
                    have hv_mem : v_mid ∈ V := by
                      cases huv with | refl h => exact h | step _ h _ => exact h
                    rcases Finset.mem_image.mp hv_mem with ⟨⟨gm, im⟩, _, hgm⟩
                    obtain ⟨m1, hm1⟩ := ih g₁ gm i₁ im hu hgm.symm
                    rw [← hgm, hv] at hadj
                    have hadj_a : adj (slotSub (aH * gm) im) (slotSub (aH * g₂) i₂) := by
                      rcases hadj with ⟨g, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
                        ⟨hF, g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hF, g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                      · exact Or.inl ⟨aH * g, j, Or.inl ⟨ha_cong _ _ _ _ h1, ha_cong _ _ _ _ h2⟩⟩
                      · exact Or.inl ⟨aH * g, j, Or.inr ⟨ha_cong _ _ _ _ h1, ha_cong _ _ _ _ h2⟩⟩
                      · exact Or.inr (Or.inl ⟨hF, aH * g, Or.inl
                          ⟨ha_cong _ _ _ _ h1, by rw [mul_assoc]; exact ha_cong _ _ _ _ h2⟩⟩)
                      · exact Or.inr (Or.inl ⟨hF, aH * g, Or.inr
                          ⟨by rw [mul_assoc]; exact ha_cong _ _ _ _ h1, ha_cong _ _ _ _ h2⟩⟩)
                      · exact Or.inr (Or.inr ⟨hF, aH * g, Or.inl
                          ⟨ha_cong _ _ _ _ h1, by rw [mul_assoc]; exact ha_cong _ _ _ _ h2⟩⟩)
                      · exact Or.inr (Or.inr ⟨hF, aH * g, Or.inr
                          ⟨by rw [mul_assoc]; exact ha_cong _ _ _ _ h1, ha_cong _ _ _ _ h2⟩⟩)
                    exact ⟨m1 + 1, ReachIn.step hm1 (hmemV (aH * g₂) i₂) hadj_a⟩
                obtain ⟨m, hm⟩ := hleft_inv hrev ⟨x, hx⟩ 1 0 0 rfl rfl
                rw [inv_mul_cancel, mul_one] at hm
                exact ⟨m, hm⟩
            intro g
            exact hgen_reach g.1 g.2
          have hV_conn : ConnectedIn adj V := by
            intro u hu v hv
            rcases Finset.mem_image.mp hu with ⟨⟨g₁, i₁⟩, _, rfl⟩
            rcases Finset.mem_image.mp hv with ⟨⟨g₂, i₂⟩, _, rfl⟩
            obtain ⟨n1, hr1⟩ := hreach_from_1 g₁
            obtain ⟨n2, hr2⟩ := hreach_slot_zero g₁ i₁
            obtain ⟨n3, hr3⟩ := hreach_from_1 g₂
            obtain ⟨n4, hr4⟩ := hreach_slot_zero g₂ i₂
            exact ⟨(n1 + n2) + (n3 + n4),
              reachIn_trans (reachIn_symm hadj_sym (reachIn_trans hr1 hr2)) (reachIn_trans hr3 hr4)⟩
          -- Pick a minimal connected generating subset `U ⊆ V` by `U.card`!
          have hex_U : ∃ n : ℕ, ∃ U : Finset (IntermediateField ℂ Ω),
              U ⊆ V ∧ U.Nonempty ∧ ConnectedIn adj U ∧ genField U = E ∧ U.card = n :=
            ⟨V.card, V, Finset.Subset.refl V, ⟨slotSub 1 0, hmemV 1 0⟩, hV_conn, hE_eq_Eorb.symm, rfl⟩
          let nMin := Nat.find hex_U
          obtain ⟨U, hUV, hUne, hUconn, hUgen, hUcard⟩ := Nat.find_spec hex_U
          have hUmin : ∀ U' : Finset (IntermediateField ℂ Ω),
              U' ⊆ V → U'.Nonempty → ConnectedIn adj U' → genField U' = E → nMin ≤ U'.card :=
            fun U' h1 h2 h3 h4 => Nat.find_min' hex_U ⟨U', h1, h2, h3, h4, rfl⟩
          -- Rule out `U.card = 1` via `rational_field_genus_zero` vs `2 ≤ CT.genus E hE_ff`!
          have hUge2 : 2 ≤ U.card := by
            by_contra hlt2
            have hcard1 : U.card = 1 := by
              have hpos := Finset.card_pos.mpr hUne
              omega
            obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard1
            have hwV : w ∈ V := hUV (Finset.mem_singleton_self w)
            rcases Finset.mem_image.mp hwV with ⟨⟨g, i⟩, _, rfl⟩
            have hEq_rat : IntermediateField.adjoin ℂ ({(g.1 (baseSlots i) : Ω)} : Set Ω) = E := by
              simpa [genField] using hUgen
            have htrans_E : Transcendental ℂ (g.1 (baseSlots i)) := by
              intro ⟨Q, hQ_ne, hQ_eval⟩
              apply hslot_aut_trans g.1 (baseSlots i) (hbase_trans i)
              refine ⟨Q, hQ_ne, ?_⟩
              have hcomm : E.val (Polynomial.aeval (g.1 (baseSlots i)) Q) =
                  Polynomial.aeval (g.1 (baseSlots i) : Ω) Q :=
                (Polynomial.aeval_algHom_apply E.val _ Q).symm
              rw [← hcomm, hQ_eval, map_zero]
            have hgen0 : CT.genus E hE_ff = 0 :=
              rational_field_genus_zero CT E hE_ff (g.1 (baseSlots i)) htrans_E hEq_rat
            omega
          -- Extract a leaf `w_leaf ∈ U` and parent `w_parent ∈ U.erase w_leaf`!
          obtain ⟨w_leaf, hw_leaf, w_parent, hw_parent, hadj_leaf, hconn_er⟩ :=
            finset_connected_exists_leaf adj hadj_sym U hUge2 hUconn
          let Q : IntermediateField ℂ Ω := genField (U.erase w_leaf)
          have hQ_le_E : Q ≤ E := by
            rw [← hUgen]
            exact Finset.sup_mono (Finset.erase_subset w_leaf U)
          have hQ_ne_E : Q ≠ E := by
            intro hQE
            have hne_er : (U.erase w_leaf).Nonempty := ⟨w_parent, hw_parent⟩
            have hle := hUmin (U.erase w_leaf) (Finset.Subset.trans (Finset.erase_subset _ _) hUV)
              hne_er hconn_er hQE
            have hlt_card : (U.erase w_leaf).card < U.card := Finset.card_erase_lt_of_mem hw_leaf
            omega
          have hE_eq_Q_sup : E = Q ⊔ w_leaf := by
            conv_lhs => rw [← hUgen, ← Finset.insert_erase hw_leaf]
            dsimp [Q, genField]
            rw [Finset.sup_insert, sup_comm]
            rfl
          have hw_parent_le_Q : w_parent ≤ Q := Finset.le_sup (f := id) hw_parent
          -- Case split on the leaf edge `hadj_leaf : adj w_parent w_leaf`!
          rcases hadj_leaf with ⟨g, j, ⟨hp_eq, hl_eq⟩ | ⟨hp_eq, hl_eq⟩⟩ |
            ⟨_, g, ⟨hp_eq, hl_eq⟩ | ⟨hp_eq, hl_eq⟩⟩ |
            ⟨_, g, ⟨hp_eq, hl_eq⟩ | ⟨hp_eq, hl_eq⟩⟩
          · -- CASE 1a: Original gap `orig g j` oriented forward (`j.castSucc -> j.succ`)
            obtain ⟨gg, hgg_w, hgg_L, hgg_R⟩ := (PE.gaps j).exists_mapByAut g.1
            have hyQ : (gg.leftEnd : Ω) ∈ Q := by
              rw [hgg_L]
              apply hw_parent_le_Q
              rw [hp_eq, ← hslot_left_eq g j]
              exact IntermediateField.subset_adjoin ℂ _ rfl
            have hgen_leaf : E = Q ⊔ IntermediateField.adjoin ℂ ({(gg.rightEnd : Ω)} : Set Ω) := by
              conv_lhs => rw [hE_eq_Q_sup, hl_eq]
              rw [hgg_R, hslot_right_eq g j]
            obtain ⟨σ, ea_leaf, hea_in, _⟩ := leaf_action_from_lemma_4_1 S a hIH E Q hQ_le_E hQ_ne_E
              gg (hgg_w ▸ hPE_in j) hyQ hgen_leaf
            let hea_at : EndAction E a (g.1 (PE.gaps j).rightEnd) σ := endActionCast hgg_R ea_leaf
            have hea_at_in : hea_at.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) :=
              (endActionCast_inLevels hgg_R ea_leaf).mpr hea_in
            obtain ⟨ea_conj, hea_conj_in, _⟩ := endAction_exists_conjByAut g.1 hea_at hea_at_in
            let Psuf : PathData E a := pathSuffix PE j
            have hsuf_lt : Psuf.len < k := by dsimp [Psuf, pathSuffix]; have := j.2; omega
            have hsuf_in : ∀ i : Fin Psuf.len, (Psuf.gaps i).word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) :=
              fun i => hPE_in ⟨j.1 + 1 + i.1, by have hi := i.2; dsimp [Psuf, pathSuffix] at hi; omega⟩
            exact ihLen Psuf.len hsuf_lt E hE_ff Psuf rfl hsuf_in (g.1⁻¹ * σ * g.1) sR
              ea_conj hR hea_conj_in hR_in (Set.toFinite _)
          · -- CASE 1b: Original gap `orig g j` oriented backward (`j.succ -> j.castSucc`)
            obtain ⟨gg, hgg_w, hgg_L, hgg_R⟩ := (PE.gaps j).rev.exists_mapByAut g.1
            have hyQ : (gg.leftEnd : Ω) ∈ Q := by
              rw [hgg_L]
              apply hw_parent_le_Q
              rw [hp_eq]
              change (g.1 (PE.gaps j).rightEnd : Ω) ∈ slotSub g j.succ
              rw [← hslot_right_eq g j]
              exact IntermediateField.subset_adjoin ℂ _ rfl
            have hgen_leaf : E = Q ⊔ IntermediateField.adjoin ℂ ({(gg.rightEnd : Ω)} : Set Ω) := by
              conv_lhs => rw [hE_eq_Q_sup, hl_eq]
              rw [hgg_R]
              change Q ⊔ slotSub g j.castSucc = Q ⊔ IntermediateField.adjoin ℂ ({(g.1 (PE.gaps j).leftEnd : Ω)} : Set Ω)
              rw [hslot_left_eq g j]
            obtain ⟨σ, ea_leaf, hea_in, _⟩ := leaf_action_from_lemma_4_1 S a hIH E Q hQ_le_E hQ_ne_E
              gg (hgg_w ▸ (PE.gaps j).word.rev_inLevels (hPE_in j)) hyQ hgen_leaf
            have hgg_R' : gg.rightEnd = g.1 (PE.gaps j).leftEnd := hgg_R
            let hea_at : EndAction E a (g.1 (PE.gaps j).leftEnd) σ := endActionCast hgg_R' ea_leaf
            have hea_at_in : hea_at.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) :=
              (endActionCast_inLevels hgg_R' ea_leaf).mpr hea_in
            obtain ⟨ea_conj, hea_conj_in, _⟩ := endAction_exists_conjByAut g.1 hea_at hea_at_in
            let Ppre : PathData E a := pathPrefix PE j
            have hpre_lt : Ppre.len < k := by dsimp [Ppre, pathPrefix]; have := j.2; omega
            have hpre_in : ∀ i : Fin Ppre.len, (Ppre.gaps i).word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) :=
              fun i => hPE_in ⟨i.1, lt_trans i.2 j.2⟩
            exact ihLen Ppre.len hpre_lt E hE_ff Ppre rfl hpre_in sL (g.1⁻¹ * σ * g.1)
              hL ea_conj hL_in hea_conj_in (Set.toFinite _)
          · -- CASE 2a: Inserted left fold `insL g` oriented forward (`g 0 -> g * sL 0`)
            cases hL with
            | rotation _ _ _ => exact False.elim (by assumption)
            | fold gL hgL_fold hLL hLR =>
              obtain ⟨gg, hgg_w, hgg_L, hgg_R⟩ := gL.exists_mapByAut g.1
              have hgg_L' : gg.leftEnd = g.1 PE.zL := by rw [hgg_L, hLL]
              have hgg_R' : gg.rightEnd = (g * sL_H).1 PE.zL := by rw [hgg_R, hLR]; rfl
              have hyQ : (gg.leftEnd : Ω) ∈ Q := by
                rw [hgg_L']
                apply hw_parent_le_Q
                rw [hp_eq]
                exact IntermediateField.subset_adjoin ℂ _ rfl
              have hgen_leaf : E = Q ⊔ IntermediateField.adjoin ℂ ({(gg.rightEnd : Ω)} : Set Ω) := by
                conv_lhs => rw [hE_eq_Q_sup, hl_eq]
                rw [hgg_R']; rfl
              obtain ⟨σ, ea_leaf, hea_in, hlex_leaf⟩ := leaf_action_from_lemma_4_1 S a hIH E Q hQ_le_E hQ_ne_E
                gg (hgg_w ▸ hL_in) hyQ hgen_leaf
              let hea_at : EndAction E a ((g * sL_H).1 PE.zL) σ := endActionCast hgg_R' ea_leaf
              have hea_at_in : hea_at.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) :=
                (endActionCast_inLevels hgg_R' ea_leaf).mpr hea_in
              obtain ⟨ea_new, hea_new_in, hea_disp⟩ :=
                endAction_exists_conjByAut (g * sL_H).1 hea_at hea_at_in
              have hdisp_eq : endActionDisp ea_new = endActionDisp ea_leaf :=
                hea_disp.trans (endActionCast_disp hgg_R' ea_leaf)
              have hsc_lt : lexScore ΛL (endActionDisp ea_new) + lexScore ΛR (endActionDisp hR) < sc := by
                rw [← hsc, hdisp_eq]
                suffices hltL : lexScore ΛL (endActionDisp ea_leaf) < lexScore ΛL (some gL.word.dispList) by
                  change lexScore ΛL (endActionDisp ea_leaf) + lexScore ΛR (endActionDisp hR) <
                    lexScore ΛL (some gL.word.dispList) + lexScore ΛR (endActionDisp hR)
                  omega
                cases ea_leaf with
                | rotation _ _ _ => exact lexScore_none_lt_some ΛL _
                | fold gFold hff hfL hfR =>
                  have hpal : gL.word.dispList.reverse = gL.word.dispList :=
                    prop_5_5_fold_palindromic_and_lex_growth_proved.1 gL.word hgL_fold
                  have hlt_disp : List.Lex (· < ·) gL.word.dispList gFold.word.dispList := by
                    simpa [hgg_w, hpal] using hlex_leaf
                  have hmem_fold : gFold.word.dispList ∈ ΛL := by
                    cases hea_new_cases : ea_new with
                    | rotation _ _ _ =>
                      rw [hea_new_cases] at hdisp_eq
                      simp [endActionDisp] at hdisp_eq
                    | fold gN _ hNL hNR =>
                      rw [hea_new_cases] at hdisp_eq hea_new_in
                      simp only [endActionDisp, Option.some.injEq] at hdisp_eq
                      rw [← hdisp_eq]
                      exact hmem_ΛL gN hea_new_in hNL hNR
                  exact prop_5_5_lex_score_lt ΛL hmem_fold hlt_disp
              exact ihScore _ hsc_lt ((g * sL_H).1⁻¹ * σ * (g * sL_H).1) sR ea_new hR hea_new_in hR_in rfl
          · -- CASE 2b: Inserted left fold `insL g` oriented backward (`g * sL 0 -> g 0`)
            cases hL with
            | rotation _ _ _ => exact False.elim (by assumption)
            | fold gL hgL_fold hLL hLR =>
              obtain ⟨gg, hgg_w, hgg_L, hgg_R⟩ := gL.rev.exists_mapByAut g.1
              have hgg_L' : gg.leftEnd = (g * sL_H).1 PE.zL := by rw [hgg_L]; change g.1 gL.rightEnd = _; rw [hLR]; rfl
              have hgg_R' : gg.rightEnd = g.1 PE.zL := by rw [hgg_R]; change g.1 gL.leftEnd = _; rw [hLL]
              have hyQ : (gg.leftEnd : Ω) ∈ Q := by
                rw [hgg_L']
                apply hw_parent_le_Q
                rw [hp_eq]
                exact IntermediateField.subset_adjoin ℂ _ rfl
              have hgen_leaf : E = Q ⊔ IntermediateField.adjoin ℂ ({(gg.rightEnd : Ω)} : Set Ω) := by
                conv_lhs => rw [hE_eq_Q_sup, hl_eq]
                rw [hgg_R']; rfl
              obtain ⟨σ, ea_leaf, hea_in, hlex_leaf⟩ := leaf_action_from_lemma_4_1 S a hIH E Q hQ_le_E hQ_ne_E
                gg (hgg_w ▸ gL.word.rev_inLevels hL_in) hyQ hgen_leaf
              let hea_at : EndAction E a (g.1 PE.zL) σ := endActionCast hgg_R' ea_leaf
              have hea_at_in : hea_at.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) :=
                (endActionCast_inLevels hgg_R' ea_leaf).mpr hea_in
              obtain ⟨ea_new, hea_new_in, hea_disp⟩ :=
                endAction_exists_conjByAut g.1 hea_at hea_at_in
              have hdisp_eq : endActionDisp ea_new = endActionDisp ea_leaf :=
                hea_disp.trans (endActionCast_disp hgg_R' ea_leaf)
              have hsc_lt : lexScore ΛL (endActionDisp ea_new) + lexScore ΛR (endActionDisp hR) < sc := by
                rw [← hsc, hdisp_eq]
                suffices hltL : lexScore ΛL (endActionDisp ea_leaf) < lexScore ΛL (some gL.word.dispList) by
                  change lexScore ΛL (endActionDisp ea_leaf) + lexScore ΛR (endActionDisp hR) <
                    lexScore ΛL (some gL.word.dispList) + lexScore ΛR (endActionDisp hR)
                  omega
                cases ea_leaf with
                | rotation _ _ _ => exact lexScore_none_lt_some ΛL _
                | fold gFold hff hfL hfR =>
                  have hlt_disp : List.Lex (· < ·) gL.word.dispList gFold.word.dispList := by
                    have hrev2 : gg.word.dispList.reverse = gL.word.dispList := by
                      rw [hgg_w]
                      change gL.word.rev.dispList.reverse = gL.word.dispList
                      rw [gL.word.rev_dispList, List.reverse_reverse]
                    rwa [hrev2] at hlex_leaf
                  have hmem_fold : gFold.word.dispList ∈ ΛL := by
                    cases hea_new_cases : ea_new with
                    | rotation _ _ _ =>
                      rw [hea_new_cases] at hdisp_eq
                      simp [endActionDisp] at hdisp_eq
                    | fold gN _ hNL hNR =>
                      rw [hea_new_cases] at hdisp_eq hea_new_in
                      simp only [endActionDisp, Option.some.injEq] at hdisp_eq
                      rw [← hdisp_eq]
                      exact hmem_ΛL gN hea_new_in hNL hNR
                  exact prop_5_5_lex_score_lt ΛL hmem_fold hlt_disp
              exact ihScore _ hsc_lt (g.1⁻¹ * σ * g.1) sR ea_new hR hea_new_in hR_in rfl
          · -- CASE 3a: Inserted right fold `insR g` oriented forward (`g last -> g * sR last`)
            cases hR with
            | rotation _ _ _ => exact False.elim (by assumption)
            | fold gR hgR_fold hRL hRR =>
              obtain ⟨gg, hgg_w, hgg_L, hgg_R⟩ := gR.exists_mapByAut g.1
              have hgg_L' : gg.leftEnd = g.1 PE.zR := by rw [hgg_L, hRL]
              have hgg_R' : gg.rightEnd = (g * sR_H).1 PE.zR := by rw [hgg_R, hRR]; rfl
              have hyQ : (gg.leftEnd : Ω) ∈ Q := by
                rw [hgg_L']
                apply hw_parent_le_Q
                rw [hp_eq, ← hslot_zR_eq g]
                exact IntermediateField.subset_adjoin ℂ _ rfl
              have hgen_leaf : E = Q ⊔ IntermediateField.adjoin ℂ ({(gg.rightEnd : Ω)} : Set Ω) := by
                conv_lhs => rw [hE_eq_Q_sup, hl_eq]
                rw [hgg_R', hslot_zR_eq (g * sR_H)]
              obtain ⟨σ, ea_leaf, hea_in, hlex_leaf⟩ := leaf_action_from_lemma_4_1 S a hIH E Q hQ_le_E hQ_ne_E
                gg (hgg_w ▸ hR_in) hyQ hgen_leaf
              let hea_at : EndAction E a ((g * sR_H).1 PE.zR) σ := endActionCast hgg_R' ea_leaf
              have hea_at_in : hea_at.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) :=
                (endActionCast_inLevels hgg_R' ea_leaf).mpr hea_in
              obtain ⟨ea_new, hea_new_in, hea_disp⟩ :=
                endAction_exists_conjByAut (g * sR_H).1 hea_at hea_at_in
              have hdisp_eq : endActionDisp ea_new = endActionDisp ea_leaf :=
                hea_disp.trans (endActionCast_disp hgg_R' ea_leaf)
              have hsc_lt : lexScore ΛL (endActionDisp hL) + lexScore ΛR (endActionDisp ea_new) < sc := by
                rw [← hsc, hdisp_eq]
                suffices hltR : lexScore ΛR (endActionDisp ea_leaf) < lexScore ΛR (some gR.word.dispList) by
                  change lexScore ΛL (endActionDisp hL) + lexScore ΛR (endActionDisp ea_leaf) <
                    lexScore ΛL (endActionDisp hL) + lexScore ΛR (some gR.word.dispList)
                  omega
                cases ea_leaf with
                | rotation _ _ _ => exact lexScore_none_lt_some ΛR _
                | fold gFold hff hfL hfR =>
                  have hpal : gR.word.dispList.reverse = gR.word.dispList :=
                    prop_5_5_fold_palindromic_and_lex_growth_proved.1 gR.word hgR_fold
                  have hlt_disp : List.Lex (· < ·) gR.word.dispList gFold.word.dispList := by
                    simpa [hgg_w, hpal] using hlex_leaf
                  have hmem_fold : gFold.word.dispList ∈ ΛR := by
                    cases hea_new_cases : ea_new with
                    | rotation _ _ _ =>
                      rw [hea_new_cases] at hdisp_eq
                      simp [endActionDisp] at hdisp_eq
                    | fold gN _ hNL hNR =>
                      rw [hea_new_cases] at hdisp_eq hea_new_in
                      simp only [endActionDisp, Option.some.injEq] at hdisp_eq
                      rw [← hdisp_eq]
                      exact hmem_ΛR gN hea_new_in hNL hNR
                  exact prop_5_5_lex_score_lt ΛR hmem_fold hlt_disp
              exact ihScore _ hsc_lt sL ((g * sR_H).1⁻¹ * σ * (g * sR_H).1) hL ea_new hL_in hea_new_in rfl
          · -- CASE 3b: Inserted right fold `insR g` oriented backward (`g * sR last -> g last`)
            cases hR with
            | rotation _ _ _ => exact False.elim (by assumption)
            | fold gR hgR_fold hRL hRR =>
              obtain ⟨gg, hgg_w, hgg_L, hgg_R⟩ := gR.rev.exists_mapByAut g.1
              have hgg_L' : gg.leftEnd = (g * sR_H).1 PE.zR := by rw [hgg_L]; change g.1 gR.rightEnd = _; rw [hRR]; rfl
              have hgg_R' : gg.rightEnd = g.1 PE.zR := by rw [hgg_R]; change g.1 gR.leftEnd = _; rw [hRL]
              have hyQ : (gg.leftEnd : Ω) ∈ Q := by
                rw [hgg_L']
                apply hw_parent_le_Q
                rw [hp_eq, ← hslot_zR_eq (g * sR_H)]
                exact IntermediateField.subset_adjoin ℂ _ rfl
              have hgen_leaf : E = Q ⊔ IntermediateField.adjoin ℂ ({(gg.rightEnd : Ω)} : Set Ω) := by
                conv_lhs => rw [hE_eq_Q_sup, hl_eq]
                rw [hgg_R', hslot_zR_eq g]
              obtain ⟨σ, ea_leaf, hea_in, hlex_leaf⟩ := leaf_action_from_lemma_4_1 S a hIH E Q hQ_le_E hQ_ne_E
                gg (hgg_w ▸ gR.word.rev_inLevels hR_in) hyQ hgen_leaf
              let hea_at : EndAction E a (g.1 PE.zR) σ := endActionCast hgg_R' ea_leaf
              have hea_at_in : hea_at.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) :=
                (endActionCast_inLevels hgg_R' ea_leaf).mpr hea_in
              obtain ⟨ea_new, hea_new_in, hea_disp⟩ :=
                endAction_exists_conjByAut g.1 hea_at hea_at_in
              have hdisp_eq : endActionDisp ea_new = endActionDisp ea_leaf :=
                hea_disp.trans (endActionCast_disp hgg_R' ea_leaf)
              have hsc_lt : lexScore ΛL (endActionDisp hL) + lexScore ΛR (endActionDisp ea_new) < sc := by
                rw [← hsc, hdisp_eq]
                suffices hltR : lexScore ΛR (endActionDisp ea_leaf) < lexScore ΛR (some gR.word.dispList) by
                  change lexScore ΛL (endActionDisp hL) + lexScore ΛR (endActionDisp ea_leaf) <
                    lexScore ΛL (endActionDisp hL) + lexScore ΛR (some gR.word.dispList)
                  omega
                cases ea_leaf with
                | rotation _ _ _ => exact lexScore_none_lt_some ΛR _
                | fold gFold hff hfL hfR =>
                  have hlt_disp : List.Lex (· < ·) gR.word.dispList gFold.word.dispList := by
                    have hrev2 : gg.word.dispList.reverse = gR.word.dispList := by
                      rw [hgg_w]
                      change gR.word.rev.dispList.reverse = gR.word.dispList
                      rw [gR.word.rev_dispList, List.reverse_reverse]
                    rwa [hrev2] at hlex_leaf
                  have hmem_fold : gFold.word.dispList ∈ ΛR := by
                    cases hea_new_cases : ea_new with
                    | rotation _ _ _ =>
                      rw [hea_new_cases] at hdisp_eq
                      simp [endActionDisp] at hdisp_eq
                    | fold gN _ hNL hNR =>
                      rw [hea_new_cases] at hdisp_eq hea_new_in
                      simp only [endActionDisp, Option.some.injEq] at hdisp_eq
                      rw [← hdisp_eq]
                      exact hmem_ΛR gN hea_new_in hNL hNR
                  exact prop_5_5_lex_score_lt ΛR hmem_fold hlt_disp
              exact ihScore _ hsc_lt sL (g.1⁻¹ * σ * g.1) hL ea_new hL_in hea_new_in rfl

end PathInduction

end

end MobiusLifts
