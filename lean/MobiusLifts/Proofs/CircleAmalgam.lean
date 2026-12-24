/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import MobiusLifts.Defs.CircleLine
public import MobiusLifts.Defs.CurveInterface
public import MobiusLifts.Defs.PathDefs
public import MobiusLifts.Proofs.CircleLift
public import MobiusLifts.Proofs.AmalgamCore
public import MobiusLifts.Proofs.DiskEngines
public import MobiusLifts.Proofs.KummerEndAction
public import MobiusLifts.Proofs.GapGenus
public import MobiusLifts.Proofs.UltrafilterField
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Section 6: Closing the Circle (`theorem_1_1_circle_amalgam`)

Completes the finite-level induction for Theorem 1.1 (`Function.Injective circleAmalgamHom`),
parameterized cleanly by:
- `Proposition51Hyp` (the statement of `proposition_5_1_path`), and
- the explicit polymorphic `CurveTheory Ω` hypothesis (`CurveTheoryHyp`).

All group-theoretic, analytic, ultrafilter-germ, Kummer end-action, and Riemann–Hurwitz /
adjacent-gap components are imported from `AmalgamCore`, `CircleLift`, `UltrafilterField`,
`KummerEndAction`, `GapGenus`, and `DiskEngines`; this module combines them into Section 6:
1. Empty-set base case `circleAmalgamSubHom_empty_injective`.
2. Cyclic reduction & rotation: any kernel element over a finite level set `S` yields a
   cyclically reduced product-1 word ending at `a = min S`.
3. Splitting at every occurrence of `a` into a cycle of `n ≥ 1` nonempty gaps over `S \ {a}`
   and `n` connectors realized inside `UFAlg` (`CycleData`).
4. Building the one-variable function field `F = ℂ(ℓ_k, r_k) ≤ UFAlg` and intermediate powers.
5. `n = 1` contradiction via `corollary_3_4_gap_strict_gt_endpoint_proved`.
6. `n ≥ 2`: genus `≥ 2` (`corollary_3_4_adjacent_gaps_proved`) ⇒ finite `Aut_ℂ(F)` (Hurwitz),
   shortest generating arc `1 ≤ m ≤ n - 1` (`prop_6_shortest_arc_bounds_proved`), two end actions
   via `lemma_4_1_end_action_proved`, complementary path of length `k = n - m ≥ 1`, and
   contradiction with `Proposition51Hyp`.
-/

@[expose] public section

open Complex Set Polynomial Monoid Monoid.PushoutI Monoid.CoprodI
open scoped ComplexConjugate

namespace MobiusLifts

namespace CircleAmalgam

open UltrafilterField AmalgamCore

noncomputable section

/-- The statement of `proposition_5_1_path` as a proposition, so that `CircleAmalgam` builds
independently and plugs directly into `PathInduction`. -/
abbrev Proposition51Hyp : Prop :=
  ∀ {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (_CT : CurveTheory Ω)
    (S : Finset ℕ+) (a : ℕ+)
    (_hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (F : IntermediateField ℂ Ω) (_hF : IsFunctionField1 F)
    (P : PathData F a)
    (_hP_in : ∀ j : Fin P.len, (P.gaps j).word.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (sL sR : F ≃ₐ[ℂ] F)
    (hL : EndAction F a P.zL sL) (hR : EndAction F a P.zR sR)
    (_hL_in : hL.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+))
    (_hR_in : hR.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+)),
    ¬ (Subgroup.closure ({sL, sR} : Set (F ≃ₐ[ℂ] F)) : Set (F ≃ₐ[ℂ] F)).Finite

/-! ### Part 1: Empty level set, cyclic reduction, and rotation to end at `a = min S` -/

/-- Base case: `circleAmalgamSubHom ∅` is injective (no nonempty words over `∅`). -/
private lemma circleAmalgamSubHom_empty_injective :
    Function.Injective (circleAmalgamSubHom ((∅ : Finset ℕ+) : Set ℕ+)) := by
  have hbase : Function.Injective ((circleAmalgamSubHom ((∅ : Finset ℕ+) : Set ℕ+)).comp
      (base (fun m : ((∅ : Finset ℕ+) : Set ℕ+) => rotationToLiftGroup m.1))) := by
    convert rotationHom_injective using 1
    ext ρ v; rfl
  rw [lift_injective_iff_no_reduced_base
    (fun m : ((∅ : Finset ℕ+) : Set ℕ+) => rotationToLiftGroup_injective m.1)
    (circleAmalgamSubHom ((∅ : Finset ℕ+) : Set ℕ+)) hbase]
  intro w _ hne _
  cases hl : w.toList with
  | nil =>
      apply hne
      apply CoprodI.Word.ext
      exact hl
  | cons p _ =>
      exact absurd p.1.2 (by simp)

/-- Group helper: `a * b = 1 → b * a = 1`. -/
private lemma mul_eq_one_comm {G : Type*} [Group G] {a b : G} (h : a * b = 1) : b * a = 1 := by
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [hb, inv_mul_cancel]

/-- From a nontrivial kernel element in `circleAmalgamSubHom S` (with `hIH` on `S.erase a`),
extract a cyclically reduced product-1 sequence of length `L ≥ 2` whose last letter has level `a`. -/
private lemma exists_cyclic_relation_ending_at_min
    (S : Finset ℕ+) (hS : S.Nonempty)
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase (S.min' hS) : Finset ℕ+) : Set ℕ+)))
    (hnot : ¬ Function.Injective (circleAmalgamSubHom (S : Set ℕ+))) :
    let a : ℕ+ := S.min' hS
    ∃ (L : ℕ) (_hL : 2 ≤ L) (ms : Fin L → ℕ+) (fs : ∀ t : Fin L, liftGroup (ms t)),
      (∀ t : Fin L, ms t ∈ S) ∧
      ms ⟨L - 1, by omega⟩ = a ∧
      (∀ t : Fin L, ms t ≠ ms ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ t : Fin L, (fs t : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup) ∧
      (List.ofFn fun t : Fin L => (fs t : DiffOmegaPosCircle)).reverse.prod = 1 := by
  intro a
  have hof : ∀ m : (S : Set ℕ+), Function.Injective
      ((circleAmalgamSubHom (S : Set ℕ+)).comp
        (of (φ := fun n : (S : Set ℕ+) => rotationToLiftGroup n.1) m)) := by
    intro m g₁ g₂ h
    exact Subtype.ext h
  have hbase : Function.Injective ((circleAmalgamSubHom (S : Set ℕ+)).comp
      (base (fun m : (S : Set ℕ+) => rotationToLiftGroup m.1))) := by
    convert rotationHom_injective using 1
    ext ρ v; rfl
  obtain ⟨l, hrot, hl_ge2, hl_chain, hl_red, hl_cyc, hl_prod⟩ :=
    exists_cyclically_reduced_of_not_injective
      (fun m : (S : Set ℕ+) => rotationToLiftGroup_injective m.1)
      (circleAmalgamSubHom (S : Set ℕ+)) hof hbase hnot
  cases hl_eq : l with
  | nil => rw [hl_eq] at hl_ge2; simp at hl_ge2
  | cons p0 rest =>
      have hl_prod' : DiffOmegaPosCircle.rotation hrot *
          ((p0.2 : DiffOmegaPosCircle) *
            (rest.map fun p => (p.2 : DiffOmegaPosCircle)).prod) = 1 := by
        rw [hl_eq, map_mul, List.map_cons, List.prod_cons, map_mul, map_list_prod] at hl_prod
        simpa [circleAmalgamSubHom, DiffOmegaPosCircle.rotationHom, List.map_map,
          Function.comp_def] using hl_prod
      let p0' : Σ m : (S : Set ℕ+), liftGroup m.1 := ⟨p0.1, rotationToLiftGroup p0.1.1 hrot * p0.2⟩
      let l1 : List (Σ m : (S : Set ℕ+), liftGroup m.1) := p0' :: rest
      have hl1_len : l1.length = l.length := by simp [l1, hl_eq]
      have hl1_ge2 : 2 ≤ l1.length := by omega
      have hl1_chain : l1.IsChain (fun x y => x.1 ≠ y.1) := by
        rw [hl_eq] at hl_chain
        cases rest with
        | nil => simp [l1]
        | cons p1 tl =>
            rw [List.isChain_cons_cons] at hl_chain ⊢
            exact ⟨hl_chain.1, hl_chain.2⟩
      have hl1_notrot : ∀ p ∈ l1, (p.2 : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · rintro ⟨ρ, hρ⟩
          have hp0_red : p0.2 ∉ (rotationToLiftGroup p0.1.1).range :=
            hl_red p0 (by rw [hl_eq]; exact List.mem_cons_self)
          rw [mem_rotationToLiftGroup_range_iff] at hp0_red
          apply hp0_red
          refine ⟨hrot⁻¹ * ρ, ?_⟩
          change DiffOmegaPosCircle.rotation (hrot⁻¹ * ρ) = (p0.2 : DiffOmegaPosCircle)
          have h1 : DiffOmegaPosCircle.rotation hrot * (p0.2 : DiffOmegaPosCircle) =
              DiffOmegaPosCircle.rotation ρ := hρ.symm
          calc DiffOmegaPosCircle.rotation (hrot⁻¹ * ρ)
              = DiffOmegaPosCircle.rotation hrot⁻¹ * DiffOmegaPosCircle.rotation ρ :=
                DiffOmegaPosCircle.rotationHom.map_mul _ _
            _ = (DiffOmegaPosCircle.rotation hrot)⁻¹ *
                  (DiffOmegaPosCircle.rotation hrot * (p0.2 : DiffOmegaPosCircle)) := by
                rw [← h1]; congr 1; exact DiffOmegaPosCircle.rotationHom.map_inv hrot
            _ = (p0.2 : DiffOmegaPosCircle) := inv_mul_cancel_left _ _
        · have hp_red := hl_red p (by rw [hl_eq]; exact List.mem_cons_of_mem _ hrest)
          rwa [mem_rotationToLiftGroup_range_iff] at hp_red
      have hl1_cyc : ∀ (hl1_ne : l1 ≠ []), (l1.head hl1_ne).1 ≠ (l1.getLast hl1_ne).1 := by
        intro hl1_ne
        have hl_ne : l ≠ [] := by rw [hl_eq]; simp
        have hhead : (l1.head hl1_ne).1 = (l.head hl_ne).1 := by simp [l1, hl_eq, p0']
        have hlast : (l1.getLast hl1_ne).1 = (l.getLast hl_ne).1 := by
          cases hrest : rest with
          | nil => rw [hl_eq, hrest] at hl_ge2; simp at hl_ge2
          | cons _ _ => simp [l1, hl_eq, hrest]
        rw [hhead, hlast]
        exact hl_cyc hl_ne
      have hl1_prod : (l1.map fun p => (p.2 : DiffOmegaPosCircle)).prod = 1 := by
        simp only [l1, p0', List.map_cons, List.prod_cons, Subgroup.coe_mul]
        change DiffOmegaPosCircle.rotation hrot * (p0.2 : DiffOmegaPosCircle) *
            (rest.map fun p => (p.2 : DiffOmegaPosCircle)).prod = 1
        rw [mul_assoc]
        exact hl_prod'
      have hex_a : ∃ p ∈ l1, p.1.1 = a := by
        by_contra hno_a
        push Not at hno_a
        let l' : List (Σ m : ((S.erase a : Finset ℕ+) : Set ℕ+), liftGroup m.1) :=
          l1.attach.map fun ⟨p, hp⟩ =>
            ⟨⟨p.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hno_a p hp, Finset.mem_coe.mp p.1.2⟩)⟩, p.2⟩
        have hl'_len : l'.length = l1.length := by simp [l']
        have hl'_chain : l'.IsChain (fun x y => x.1 ≠ y.1) := by
          rw [List.isChain_iff_getElem]
          intro k hk
          have hk1 : k + 1 < l1.length := by simpa [hl'_len] using hk
          have hc := List.isChain_iff_getElem.mp hl1_chain k hk1
          intro heq
          apply hc
          apply Subtype.ext
          have h1 : (l'[k]'(by omega)).1.1 = (l1[k]'(by omega)).1.1 := by simp [l']
          have h2 : (l'[k + 1]'hk).1.1 = (l1[k + 1]'hk1).1.1 := by simp [l']
          rw [← h1, ← h2]
          exact congrArg Subtype.val heq
        have hl'_red : ∀ q ∈ l', q.2 ∉ (rotationToLiftGroup q.1.1).range := by
          intro q hq
          simp only [l', List.mem_map, List.mem_attach, true_and, Subtype.exists] at hq
          rcases hq with ⟨p, hp, rfl⟩
          rw [mem_rotationToLiftGroup_range_iff]
          exact hl1_notrot p hp
        have hl'_ne1 : ∀ q ∈ l', q.2 ≠ 1 := fun q hq h0 =>
          hl'_red q hq (h0 ▸ (rotationToLiftGroup q.1.1).range.one_mem)
        have hbase' : Function.Injective ((circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)).comp
            (base (fun m : ((S.erase a : Finset ℕ+) : Set ℕ+) => rotationToLiftGroup m.1))) := by
          convert rotationHom_injective using 1
          ext ρ v; rfl
        have hno := (lift_injective_iff_no_reduced_base
          (fun m : ((S.erase a : Finset ℕ+) : Set ℕ+) => rotationToLiftGroup_injective m.1)
          (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)) hbase').mp hIH
        have hw_ne : wordOfList l' hl'_chain hl'_ne1 ≠ Word.empty := by
          intro heq
          have := congrArg (fun w : Word (fun m : ((S.erase a : Finset ℕ+) : Set ℕ+) => liftGroup m.1) =>
            w.toList.length) heq
          simp only [wordOfList, Word.empty, hl'_len, List.length_nil] at this
          omega
        have hprod' : circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)
            (ofCoprodI (wordOfList l' hl'_chain hl'_ne1).prod) = 1 := by
          rw [ofCoprodI_wordOfList_prod, map_list_prod, List.map_map]
          have hmap : (l'.map (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+) ∘
              fun p => of (φ := fun m : ((S.erase a : Finset ℕ+) : Set ℕ+) => rotationToLiftGroup m.1) p.1 p.2)) =
              l1.map (fun p => (p.2 : DiffOmegaPosCircle)) := by
            apply List.ext_getElem
            · simp [l']
            · intro k hk1 hk2
              simp [l', circleAmalgamSubHom]
          rw [hmap]
          exact hl1_prod
        apply hno (wordOfList l' hl'_chain hl'_ne1) hl'_red hw_ne
        refine ⟨1, ?_⟩
        rw [hprod']
        simp [circleAmalgamSubHom]
      let L_app : List (Σ m : (S : Set ℕ+), liftGroup m.1) := l1.reverse
      let L : ℕ := L_app.length
      have hL_ge2 : 2 ≤ L := by simpa [L, L_app] using hl1_ge2
      have hL_pos : 0 < L := by omega
      have hex_idx : ∃ idx : Fin L, (L_app[idx.1]'idx.2).1.1 = a := by
        rcases hex_a with ⟨p, hp, hpa⟩
        have hp' : p ∈ L_app := List.mem_reverse.mpr hp
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp'
        exact ⟨⟨idx, hidx⟩, hpa⟩
      rcases hex_idx with ⟨idx, hidx_a⟩
      let rot : List (Σ m : (S : Set ℕ+), liftGroup m.1) :=
        L_app.drop (idx.1 + 1) ++ L_app.take (idx.1 + 1)
      have hrot_len : rot.length = L := by
        simp only [rot, List.length_append, List.length_drop, List.length_take]
        have := idx.2
        omega
      have hrot_get : ∀ t : Fin L,
          rot[t.1]'(by rw [hrot_len]; exact t.2) =
            L_app[(idx.1 + 1 + t.1) % L]'(Nat.mod_lt _ hL_pos) := by
        intro t
        have hdrop_len : (L_app.drop (idx.1 + 1)).length = L - (idx.1 + 1) := by simp [L]
        by_cases hlt : t.1 < L - (idx.1 + 1)
        · rw [List.getElem_append_left (by omega), List.getElem_drop]
          congr 1
          rw [Nat.mod_eq_of_lt (by omega)]
        · rw [List.getElem_append_right (by omega), List.getElem_take]
          congr 1
          have h1 : idx.1 + 1 + t.1 = L + (t.1 - (L - (idx.1 + 1))) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hdrop_len]
      have hLapp_cyc : ∀ i : Fin L,
          (L_app[i.1]'i.2).1 ≠ (L_app[(i.1 + 1) % L]'(Nat.mod_lt _ hL_pos)).1 := by
        intro i
        by_cases hlast : i.1 + 1 < L
        · have hget_mod : L_app[(i.1 + 1) % L]'(Nat.mod_lt _ hL_pos) = L_app[i.1 + 1]'hlast := by
            congr 1; exact Nat.mod_eq_of_lt hlast
          rw [hget_mod]
          have hrev1 : L_app[i.1]'i.2 = l1[L - 1 - i.1]'(by simp [L, L_app]; omega) := by
            simp [L_app, L]
          have hrev2 : L_app[i.1 + 1]'hlast = l1[L - 1 - (i.1 + 1)]'(by simp [L, L_app]; omega) := by
            simp [L_app, L]
          rw [hrev1, hrev2]
          have hc := List.isChain_iff_getElem.mp hl1_chain (L - 1 - (i.1 + 1))
            (by simp [L, L_app]; omega)
          have heq_idx : L - 1 - (i.1 + 1) + 1 = L - 1 - i.1 := by omega
          have hget : l1[L - 1 - (i.1 + 1) + 1]'(by simp [L, L_app]; omega) =
              l1[L - 1 - i.1]'(by simp [L, L_app]; omega) := by congr 1
          rw [hget] at hc
          exact hc.symm
        · have hi_eq : i.1 + 1 = L := by omega
          have hmod0 : (i.1 + 1) % L = 0 := by rw [hi_eq, Nat.mod_self]
          have h0 : L_app[(i.1 + 1) % L]'(Nat.mod_lt _ hL_pos) = L_app[0]'hL_pos := by congr 1
          rw [h0]
          have hl1_ne : l1 ≠ [] := by intro h; rw [h] at hl1_ge2; simp at hl1_ge2
          have h1 : L_app[i.1]'i.2 = l1.head hl1_ne := by
            have hrev : L_app[i.1]'i.2 = l1[L - 1 - i.1]'(by simp [L, L_app]; omega) := by
              simp [L_app, L]
            rw [hrev, List.head_eq_getElem_zero]
            congr 1; omega
          have h2 : L_app[0]'hL_pos = l1.getLast hl1_ne := by
            have hrev : L_app[0]'hL_pos = l1[L - 1 - 0]'(by simp [L, L_app]; omega) := by
              simp [L_app, L]
            rw [hrev, List.getLast_eq_getElem]
            congr 1; simp [L, L_app]
          rw [h1, h2]
          exact hl1_cyc hl1_ne
      let ms : Fin L → ℕ+ := fun t => (rot[t.1]'(by rw [hrot_len]; exact t.2)).1.1
      let fs : ∀ t : Fin L, liftGroup (ms t) := fun t => (rot[t.1]'(by rw [hrot_len]; exact t.2)).2
      refine ⟨L, hL_ge2, ms, fs, ?_, ?_, ?_, ?_, ?_⟩
      · intro t
        exact Finset.mem_coe.mp (rot[t.1]'(by rw [hrot_len]; exact t.2)).1.2
      · simp only [ms]
        rw [hrot_get ⟨L - 1, by omega⟩]
        have hmod : (idx.1 + 1 + (L - 1)) % L = idx.1 := by
          have : idx.1 + 1 + (L - 1) = idx.1 + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt idx.2]
        have hget : L_app[(idx.1 + 1 + (L - 1)) % L]'(Nat.mod_lt _ hL_pos) = L_app[idx.1]'idx.2 := by
          congr 1
        rw [hget]
        exact hidx_a
      · intro t heq
        have h1 := hrot_get t
        have h2 := hrot_get ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩
        have hcyc_t := hLapp_cyc ⟨(idx.1 + 1 + t.1) % L, Nat.mod_lt _ hL_pos⟩
        have hmod_step : ((idx.1 + 1 + t.1) % L + 1) % L = (idx.1 + 1 + (t.1 + 1) % L) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
        have hget2 : L_app[((idx.1 + 1 + t.1) % L + 1) % L]'(Nat.mod_lt _ hL_pos) =
            L_app[(idx.1 + 1 + (t.1 + 1) % L) % L]'(Nat.mod_lt _ hL_pos) := by congr 1
        apply hcyc_t
        rw [hget2, ← h1, ← h2]
        exact Subtype.ext heq
      · intro t
        have hmem : rot[t.1]'(by rw [hrot_len]; exact t.2) ∈ l1 := by
          have h1 : rot[t.1]'(by rw [hrot_len]; exact t.2) ∈ rot := List.getElem_mem _
          have h2 : rot[t.1]'(by rw [hrot_len]; exact t.2) ∈ L_app := by
            rcases List.mem_append.mp h1 with h | h
            · exact List.mem_of_mem_drop h
            · exact List.mem_of_mem_take h
          exact List.mem_reverse.mp h2
        exact hl1_notrot _ hmem
      · have hofFn : (List.ofFn fun t : Fin L => (fs t : DiffOmegaPosCircle)) =
            rot.map (fun p => (p.2 : DiffOmegaPosCircle)) := by
          apply List.ext_getElem
          · simp [hrot_len]
          · intro k hk1 hk2
            simp [fs]
        rw [hofFn, ← List.map_reverse]
        have hrot_rev : rot.reverse =
            (L_app.take (idx.1 + 1)).reverse ++ (L_app.drop (idx.1 + 1)).reverse := by
          simp [rot, List.reverse_append]
        rw [hrot_rev, List.map_append, List.prod_append]
        apply mul_eq_one_comm
        rw [← List.prod_append, ← List.map_append, ← List.reverse_append, List.take_append_drop,
          List.reverse_reverse]
        exact hl1_prod

/-! ### Part 2: Germ lift equation, finite algebraic generation, and fold helpers -/

/-- General germ lift equation: for any `g : DiffOmegaPosCircle` lifting `M` at level `m`,
`(circleGerm (g * G))^m = M.evalField ((circleGerm G)^m)`. -/
private lemma circleGerm_evalField_lift (m : ℕ+) (M : DiskAut)
    (g : DiffOmegaPosCircle)
    (hg : ∀ v : Circle, (g v) ^ (m : ℕ) = M.evalCircle (v ^ (m : ℕ)))
    (G : DiffOmegaPosCircle) :
    (circleGerm (g * G)) ^ (m : ℕ) = M.evalField ((circleGerm G) ^ (m : ℕ)) := by
  have hpow : ∀ (H : DiffOmegaPosCircle),
      (circleGerm H) ^ (m : ℕ) = ((fun x : ℝ => ((H (Real.fourierChar x) : ℂ)) ^ (m : ℕ)) : UF) := by
    intro H
    change (((fun x : ℝ => (H (Real.fourierChar x) : ℂ)) : UF)) ^ (m : ℕ) = _
    induction (m : ℕ) with
    | zero => rfl
    | succ k ih => rw [pow_succ, ih]; rfl
  rw [hpow, hpow]
  unfold DiskAut.evalField
  have hden_ne : ∀ x : ℝ,
      1 + conj (M.shift : ℂ) * ((G (Real.fourierChar x) : ℂ)) ^ (m : ℕ) ≠ 0 := by
    intro x
    have hnorm : ‖((G (Real.fourierChar x) : ℂ)) ^ (m : ℕ)‖ ≤ 1 := by
      rw [norm_pow, Circle.norm_coe, one_pow]
    exact DiskAut.denom_ne_zero_of_norm_le_one M.shift hnorm
  have hden_germ_ne :
      (1 : UF) + algebraMap ℂ UF (conj (M.shift : ℂ)) *
        ((fun x : ℝ => ((G (Real.fourierChar x) : ℂ)) ^ (m : ℕ)) : UF) ≠ 0 := by
    intro h0
    have hev : {x : ℝ | 1 + conj (M.shift : ℂ) * ((G (Real.fourierChar x) : ℂ)) ^ (m : ℕ) = 0} ∈
        (ufZero : Filter ℝ) := Filter.Germ.coe_eq.mp h0
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hev
    exact hden_ne x hx
  rw [eq_div_iff hden_germ_ne]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards with x
  have hlift := hg (G (Real.fourierChar x))
  have hliftC : (((g (G (Real.fourierChar x)) : Circle) : ℂ)) ^ (m : ℕ) =
      M.evalC (((G (Real.fourierChar x) : ℂ)) ^ (m : ℕ)) := by
    have h1 := congrArg Subtype.val hlift
    simpa [DiskAut.evalCircle] using h1
  change (((g (G (Real.fourierChar x)) : Circle) : ℂ)) ^ (m : ℕ) *
      (1 + conj (M.shift : ℂ) * ((G (Real.fourierChar x) : ℂ)) ^ (m : ℕ)) =
    (M.rot : ℂ) * (((G (Real.fourierChar x) : ℂ)) ^ (m : ℕ) + (M.shift : ℂ))
  rw [hliftC]
  unfold DiskAut.evalC
  exact div_mul_cancel₀ _ (hden_ne x)

/-- Adjoining finitely many algebraic elements over a subfield `K ≤ L` yields a finite extension. -/
private lemma finite_adjoin_finset_of_isIntegral {L : Type*} [Field L]
    (K : Subfield L) (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    Module.Finite K (IntermediateField.adjoin K (s : Set L)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hbot : IntermediateField.adjoin K ((∅ : Finset L) : Set L) = ⊥ := by simp
      rw [hbot]
      let e : K ≃ₗ[K] (⊥ : IntermediateField K L) :=
        { toFun := fun c => ⟨c.1, IntermediateField.algebraMap_mem ⊥ c⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨y.1, by
            rcases (IntermediateField.mem_bot.mp y.2) with ⟨c, hc⟩
            exact hc ▸ c.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
      exact Module.Finite.equiv e
  | insert a s ha ih =>
      have _ : Module.Finite K (IntermediateField.adjoin K (s : Set L)) :=
        ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      let M : IntermediateField K L := IntermediateField.adjoin K (s : Set L)
      have haM : IsIntegral M a := by
        rcases hs a (Finset.mem_insert_self a s) with ⟨P, hP_monic, hP_eval⟩
        refine ⟨P.map (algebraMap K M), hP_monic.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        exact hP_eval
      let N : IntermediateField M L := IntermediateField.adjoin M ({a} : Set L)
      have _ : Module.Finite M N := IntermediateField.adjoin.finiteDimensional haM
      have _ : Module.Finite K N := Module.Finite.trans M N
      have hmem_eq : ∀ y : L, y ∈ IntermediateField.adjoin K ((insert a s : Finset L) : Set L) ↔
          y ∈ N := by
        intro y
        constructor
        · intro hy
          let N_K : IntermediateField K L :=
            { carrier := (N : Set L)
              mul_mem' := N.mul_mem
              one_mem' := N.one_mem
              add_mem' := N.add_mem
              zero_mem' := N.zero_mem
              algebraMap_mem' := fun c => by
                have hc : algebraMap K L c = algebraMap M L (algebraMap K M c) := rfl
                rw [hc]
                exact N.algebraMap_mem _
              inv_mem' := fun _ hx => N.inv_mem hx }
          have hle : IntermediateField.adjoin K ((insert a s : Finset L) : Set L) ≤ N_K := by
            rw [IntermediateField.adjoin_le_iff]
            intro z hz
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
            rcases hz with hza | hzs
            · rw [hza]; exact IntermediateField.subset_adjoin M ({a} : Set L) rfl
            · have hzM : z ∈ M := IntermediateField.subset_adjoin K (s : Set L) hzs
              exact N.algebraMap_mem ⟨z, hzM⟩
          exact hle hy
        · intro hy
          let T_M : IntermediateField M L :=
            { carrier := (IntermediateField.adjoin K ((insert a s : Finset L) : Set L) : Set L)
              mul_mem' := (IntermediateField.adjoin K _).mul_mem
              one_mem' := (IntermediateField.adjoin K _).one_mem
              add_mem' := (IntermediateField.adjoin K _).add_mem
              zero_mem' := (IntermediateField.adjoin K _).zero_mem
              algebraMap_mem' := fun c => by
                have hle : M ≤ IntermediateField.adjoin K ((insert a s : Finset L) : Set L) :=
                  IntermediateField.adjoin.mono K _ _ (by
                    simp only [Finset.coe_insert]; exact Set.subset_insert _ _)
                exact hle c.2
              inv_mem' := fun _ hx => (IntermediateField.adjoin K _).inv_mem hx }
          have hle : N ≤ T_M := by
            rw [IntermediateField.adjoin_le_iff]
            intro z hz
            rw [Set.mem_singleton_iff.mp hz]
            exact IntermediateField.subset_adjoin K _ (by simp)
          exact hle hy
      let e : N ≃ₗ[K] IntermediateField.adjoin K ((insert a s : Finset L) : Set L) :=
        { toFun := fun y => ⟨y.1, (hmem_eq y.1).mpr y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨y.1, (hmem_eq y.1).mp y.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
      exact Module.Finite.equiv e

private lemma isAlgebraic_of_pow_pos {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {x : Ω} {m : ℕ} (hm : 0 < m) (hxm : IsAlgebraic K (x ^ m)) : IsAlgebraic K x := by
  rcases hxm with ⟨P, hP_ne, hP_eval⟩
  refine ⟨P.comp (Polynomial.X ^ m), ?_, ?_⟩
  · intro hcomp
    rcases Polynomial.comp_eq_zero_iff.mp hcomp with rfl | ⟨_, hC⟩
    · exact hP_ne rfl
    · have hd := congrArg Polynomial.natDegree hC
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hd
      omega
  · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    exact hP_eval

private lemma isAlgebraic_evalField {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (K : IntermediateField ℂ Ω) (M : DiskAut) {z : Ω} (hz : IsAlgebraic K z) :
    IsAlgebraic K (M.evalField z) := by
  have halgC : ∀ c : ℂ, IsAlgebraic K (algebraMap ℂ Ω c) := fun c =>
    isAlgebraic_algebraMap (⟨algebraMap ℂ Ω c, K.algebraMap_mem c⟩ : K)
  unfold DiskAut.evalField
  rw [div_eq_mul_inv]
  exact ((halgC _).mul (hz.add (halgC _))).mul
    ((isAlgebraic_one (R := K)).add ((halgC _).mul hz)).inv

private lemma reverse_isChainTuple {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (w : ChainWord) (v : Fin (w.len + 1) → Ω) (hv : w.IsChainTuple v) :
    w.reverse.IsChainTuple (fun k : Fin (w.reverse.len + 1) => v ⟨w.len - k.1, by omega⟩) := by
  have hv_all : ∀ k : Fin (w.len + 1), Transcendental ℂ (v k) :=
    ChainWord.IsChainTuple.transcendental_all hv
  refine ⟨hv_all ⟨w.len, by omega⟩, fun j => ?_⟩
  have hj_lt : j.1 < w.len := j.2
  let k : Fin w.len := ⟨w.len - 1 - j.1, by omega⟩
  have hsucc : (⟨w.len - j.succ.1, by omega⟩ : Fin (w.len + 1)) = k.castSucc :=
    Fin.ext (by simp [k]; omega)
  have hcast : (⟨w.len - j.castSucc.1, by omega⟩ : Fin (w.len + 1)) = k.succ :=
    Fin.ext (by simp [k]; omega)
  have hstep := hv.2 k
  have hinv := DiskAut.inv_evalField_evalField (w.maps k) hstep.1
  change (1 : Ω) + algebraMap ℂ Ω (conj (((w.maps k)⁻¹).shift : ℂ)) *
      (v ⟨w.len - j.castSucc.1, by omega⟩) ^ (w.levels k : ℕ) ≠ 0 ∧
    (v ⟨w.len - j.succ.1, by omega⟩) ^ (w.levels k : ℕ) =
      (w.maps k)⁻¹.evalField ((v ⟨w.len - j.castSucc.1, by omega⟩) ^ (w.levels k : ℕ))
  rw [hsucc, hcast, hstep.2]
  exact ⟨hinv.1, hinv.2.symm⟩

private lemma reverse_above {w : ChainWord} {a : ℕ+} (hwa : w.Above a) :
    w.reverse.Above a := fun j =>
  have hj : j.1 < w.len := j.2
  hwa ⟨w.len - 1 - j.1, by omega⟩

private lemma reverse_inLevels {w : ChainWord} {S : Set ℕ+} (hwS : w.InLevels S) :
    w.reverse.InLevels S := fun j =>
  have hj : j.1 < w.len := j.2
  hwS ⟨w.len - 1 - j.1, by omega⟩

private lemma reverse_junctionGcd_eq (w : ChainWord) (a : ℕ+) (j : Fin (w.reverse.len + 1)) :
    w.reverse.junctionGcd a j = w.junctionGcd a ⟨w.len - j.1, by have hj : j.1 < w.len + 1 := j.2; omega⟩ := by
  have hj_lt : j.1 < w.len + 1 := j.2
  have hext : ∀ k : Fin (w.reverse.len + 2),
      w.reverse.extLevel a k = w.extLevel a ⟨w.len + 1 - k.1, by have hk : k.1 < w.len + 2 := k.2; omega⟩ := by
    intro k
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
  unfold ChainWord.junctionGcd
  rw [hext j.castSucc, hext j.succ, Nat.gcd_comm]
  have h1 : (⟨w.len + 1 - j.succ.1, by omega⟩ : Fin (w.len + 2)) =
      (⟨w.len - j.1, by omega⟩ : Fin (w.len + 1)).castSucc := Fin.ext (by simp)
  have h2 : (⟨w.len + 1 - j.castSucc.1, by omega⟩ : Fin (w.len + 2)) =
      (⟨w.len - j.1, by omega⟩ : Fin (w.len + 1)).succ := Fin.ext (by simp; omega)
  rw [h1, h2]

private lemma foldFromGap_isFold (w : ChainWord) (i : Fin w.len)
    (D : DiskAut) (hD : D.IsConnector) :
    (w.foldFromGap i D hD).IsFold := by
  set t : ℕ := w.len - 1 - i.1
  refine ⟨t, rfl, fun k => ?_⟩
  have hk_lt : k.1 < t := k.2
  have hidx_L : ChainWord.foldIdx w i (t - 1 - k.1) (by omega) =
      ⟨w.len - 1 - (t - 1 - k.1), by omega⟩ := by
    unfold ChainWord.foldIdx
    have h1 : t - 1 - k.1 < t := by omega
    simp [t, h1]
  have hidx_R : ChainWord.foldIdx w i (t + 1 + k.1) (by omega) =
      ⟨i.1 + (t + 1 + k.1 - t), by omega⟩ := by
    unfold ChainWord.foldIdx
    have h1 : ¬ (t + 1 + k.1 < t) := by omega
    have h2 : ¬ (t + 1 + k.1 = t) := by omega
    simp [t, h1, h2]
  have hidx_eq : ChainWord.foldIdx w i (t - 1 - k.1) (by omega) =
      ChainWord.foldIdx w i (t + 1 + k.1) (by omega) := by
    rw [hidx_L, hidx_R]
    exact Fin.ext (by dsimp; omega)
  dsimp only [ChainWord.foldFromGap]
  have hL1 : t - 1 - k.1 < t := by omega
  have hR1 : ¬ (t + 1 + k.1 < t) := by omega
  have hR2 : ¬ (t + 1 + k.1 = t) := by omega
  constructor
  · exact congrArg w.levels hidx_eq
  · simp only [show w.len - 1 - i.1 = t from rfl, hL1, hR1, hR2, ↓reduceIte, hidx_eq]

private lemma foldFromGap_above (w : ChainWord) (i : Fin w.len)
    (D : DiskAut) (hD : D.IsConnector) {a : ℕ+} (hwa : w.Above a) :
    (w.foldFromGap i D hD).Above a := fun j =>
  hwa (ChainWord.foldIdx w i j.1 j.2)

private lemma foldFromGap_inLevels (w : ChainWord) (i : Fin w.len)
    (D : DiskAut) (hD : D.IsConnector) {S : Set ℕ+} (hwS : w.InLevels S) :
    (w.foldFromGap i D hD).InLevels S := fun j =>
  hwS (ChainWord.foldIdx w i j.1 j.2)

/-- Package `lemma_4_1_end_action_proved` directly into an `EndAction F a z σ` with levels in `S'`. -/
private lemma endAction_from_gap {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (S' : Set ℕ+) (a : ℕ+) (w : ChainWord) (hwa : w.Above a) (hwS : w.InLevels S')
    (v : Fin (w.len + 1) → Ω) (hv : w.IsChainTuple v)
    (F Q : IntermediateField ℂ Ω) (hQF : Q ≤ F) (hprop : Q ≠ F)
    (huF : ∀ j : Fin (w.len + 1), (v j) ^ (w.junctionGcd a j) ∈ F)
    (hyQ : (v 0) ^ (a : ℕ) ∈ Q)
    (z : F) (hz_eq : (z : Ω) = (v (Fin.last w.len)) ^ (a : ℕ))
    (hzGen : ∀ x : Ω, x ∈ F ↔ x ∈ IntermediateField.adjoin ℂ ((Q : Set Ω) ∪ {(z : Ω)})) :
    ∃ (σ : F ≃ₐ[ℂ] F), Nonempty { ea : EndAction F a z σ // ea.InLevels S' } := by
  obtain ⟨σ, _, _, hdisj⟩ :=
    lemma_4_1_end_action_proved a w hwa v hv F Q hQF hprop huF hyQ z hz_eq hzGen
  refine ⟨σ, ?_⟩
  rcases hdisj with ⟨lam, _, _, hlam_ne, _, hact⟩ |
    ⟨i, _, _, lam, _, _, _, _, _, hD, vFold, hvFold, hL_eq, hR_eq⟩
  · exact ⟨⟨EndAction.rotation lam hlam_ne hact, trivial⟩⟩
  · let g : GapInField F a :=
      { word := w.foldFromGap i (w.maps i * DiskAut.ofCircle lam * (w.maps i)⁻¹) hD
        above := foldFromGap_above w i _ hD hwa
        tuple := vFold
        isTuple := hvFold
        leftEnd := z
        rightEnd := σ z
        left_eq := hL_eq.symm
        right_eq := hR_eq.symm }
    exact ⟨⟨EndAction.fold g (foldFromGap_isFold w i _ hD) rfl rfl,
      foldFromGap_inLevels w i _ hD hwS⟩⟩

/-! ### Part 3: Bundled Cycle Data from a Minimal Cyclic Relation -/

/-- A cycle of `n ≥ 1` nonempty gaps over `S.erase a` joined by connectors `J k` in `UFAlg`. -/
private structure CycleData (S : Finset ℕ+) (a : ℕ+) where
  n : ℕ
  hn_pos : 0 < n
  w : Fin n → ChainWord
  hw_inS' : ∀ k : Fin n, (w k).InLevels ((S.erase a : Finset ℕ+) : Set ℕ+)
  hw_above : ∀ k : Fin n, (w k).Above a
  v : ∀ k : Fin n, Fin ((w k).len + 1) → UFAlg
  hv_tuple : ∀ k : Fin n, (w k).IsChainTuple (v k)
  J : Fin n → DiskAut
  hJ_conn : ∀ k : Fin n, (J k).IsConnector
  hconn : ∀ k : Fin n,
    (v ⟨(k.1 + 1) % n, Nat.mod_lt _ hn_pos⟩ 0) ^ (a : ℕ) =
      (J k).evalField ((v k (Fin.last (w k).len)) ^ (a : ℕ))
  hall_alg :
    let K0 : IntermediateField ℂ UFAlg :=
      IntermediateField.adjoin ℂ ({(v ⟨0, hn_pos⟩ 0) ^ (a : ℕ)} : Set UFAlg)
    ∀ k : Fin n, IsAlgebraic K0 ((v k 0) ^ (a : ℕ)) ∧
      IsAlgebraic K0 ((v k (Fin.last (w k).len)) ^ (a : ℕ))

/-- Step A: turn a cyclically reduced product-1 circle relation into connectors `Ms` and
closed-loop germs `x : Fin (L + 1) → UFAlg` (`x L = x 0`, all transcendental & algebraic over `K0`). -/
private lemma build_germs_from_relation
    (a : ℕ+) (L : ℕ) (ms : Fin L → ℕ+) (fs : ∀ t : Fin L, liftGroup (ms t))
    (hfs_notrot : ∀ t : Fin L, (fs t : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup)
    (hprod1 : (List.ofFn fun t : Fin L => (fs t : DiffOmegaPosCircle)).reverse.prod = 1) :
    ∃ (Ms : Fin L → DiskAut) (x : Fin (L + 1) → UFAlg),
      (∀ t : Fin L, (Ms t).IsConnector) ∧
      x (Fin.last L) = x 0 ∧
      (∀ t : Fin L, (x t.succ) ^ (ms t : ℕ) = (Ms t).evalField ((x t.castSucc) ^ (ms t : ℕ))) ∧
      (∀ t : Fin (L + 1), Transcendental ℂ (x t)) ∧
      (∀ t : Fin (L + 1),
        IsAlgebraic (IntermediateField.adjoin ℂ ({(x 0) ^ (a : ℕ)} : Set UFAlg)) (x t)) := by
  classical
  have hMs_ex : ∀ t : Fin L, ∃ M : DiskAut, M.IsConnector ∧
      ∀ v : Circle, ((fs t : DiffOmegaPosCircle) v) ^ (ms t : ℕ) = M.evalCircle (v ^ (ms t : ℕ)) := by
    intro t
    rcases (fs t).2 with ⟨M, hM⟩
    have hnot_rot : ¬ M.IsRotation := by
      rw [← CircleLift.prop_lift_mem_rotation_iff_proved (ms t) M (fs t : DiffOmegaPosCircle) hM]
      exact hfs_notrot t
    exact ⟨M, (DiskAut.isConnector_iff_shift_ne_zero M).mpr hnot_rot, hM⟩
  choose Ms hMs_conn hMs_lift using hMs_ex
  let FcumNat : ℕ → DiffOmegaPosCircle := Nat.rec 1 fun t prev =>
    if h : t < L then (fs ⟨t, h⟩ : DiffOmegaPosCircle) * prev else prev
  have hFcum_step : ∀ t : Fin L,
      FcumNat (t.1 + 1) = (fs t : DiffOmegaPosCircle) * FcumNat t.1 := by
    intro t
    change (if h : t.1 < L then (fs ⟨t.1, h⟩ : DiffOmegaPosCircle) * FcumNat t.1 else FcumNat t.1) = _
    simp [t.2]
  have hFcum_take : ∀ t ≤ L,
      FcumNat t = ((List.ofFn fun i : Fin L => (fs i : DiffOmegaPosCircle)).take t).reverse.prod := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        have hlt : t < L := by omega
        rw [hFcum_step ⟨t, hlt⟩, ih (by omega)]
        have htake : (List.ofFn fun i : Fin L => (fs i : DiffOmegaPosCircle)).take (t + 1) =
            (List.ofFn fun i : Fin L => (fs i : DiffOmegaPosCircle)).take t ++
              [(fs ⟨t, hlt⟩ : DiffOmegaPosCircle)] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        rw [htake, List.reverse_append, List.prod_append]
        simp
  have hFcum_last : FcumNat L = 1 := by
    rw [hFcum_take L (le_refl L), List.take_of_length_le (by simp)]
    exact hprod1
  let x : Fin (L + 1) → UFAlg := fun t => ufToAlg (circleGerm (FcumNat t.1))
  have hx0_trans : Transcendental ℂ (x 0) := by
    have h1 : circleGerm (FcumNat 0) = fourierGerm := rfl
    simpa [x, h1] using transcendental_fourierGerm_alg
  have hx_last : x (Fin.last L) = x 0 := by
    simp only [x, Fin.val_last, Fin.val_zero, hFcum_last]; rfl
  have hx_step : ∀ t : Fin L,
      (x t.succ) ^ (ms t : ℕ) = (Ms t).evalField ((x t.castSucc) ^ (ms t : ℕ)) := by
    intro t
    simp only [x, Fin.val_succ, Fin.val_castSucc, hFcum_step t]
    rw [← map_pow, ← map_pow, ← DiskAut.map_evalField ufToAlg]
    exact congrArg ufToAlg (circleGerm_evalField_lift (ms t) (Ms t)
      (fs t : DiffOmegaPosCircle) (hMs_lift t) (FcumNat t.1))
  have hx_trans : ∀ t : Fin (L + 1), Transcendental ℂ (x t) := by
    intro t
    induction t using Fin.induction with
    | zero => exact hx0_trans
    | succ t ih =>
        have h1 : Transcendental ℂ ((x t.castSucc) ^ (ms t : ℕ)) :=
          (transcendental_pow_iff (ms t).pos).mpr ih
        have h2 : Transcendental ℂ ((x t.succ) ^ (ms t : ℕ)) :=
          (hx_step t).symm ▸ transcendental_evalField (Ms t) h1
        exact (transcendental_pow_iff (ms t).pos).mp h2
  let K0 : IntermediateField ℂ UFAlg := IntermediateField.adjoin ℂ ({(x 0) ^ (a : ℕ)} : Set UFAlg)
  have hx_algK0 : ∀ t : Fin (L + 1), IsAlgebraic K0 (x t) := by
    intro t
    induction t using Fin.induction with
    | zero =>
        apply isAlgebraic_of_pow_pos a.pos
        exact isAlgebraic_algebraMap (⟨(x 0) ^ (a : ℕ), IntermediateField.subset_adjoin ℂ _ rfl⟩ : K0)
    | succ t ih =>
        have h1 : IsAlgebraic K0 ((x t.castSucc) ^ (ms t : ℕ)) := ih.pow _
        have h2 : IsAlgebraic K0 ((x t.succ) ^ (ms t : ℕ)) :=
          (hx_step t).symm ▸ isAlgebraic_evalField K0 (Ms t) h1
        exact isAlgebraic_of_pow_pos (ms t).pos h2
  exact ⟨Ms, x, hMs_conn, hx_last, hx_step, hx_trans, hx_algK0⟩

/-- Step B: split opaque closed-loop germs `x` at every occurrence of `a = min S` into `CycleData S a`. -/
private lemma split_germs_at_min
    (S : Finset ℕ+) (hS : S.Nonempty)
    (L : ℕ) (hL_ge2 : 2 ≤ L) (ms : Fin L → ℕ+)
    (hmsS : ∀ t : Fin L, ms t ∈ S)
    (hms_last : ms ⟨L - 1, by omega⟩ = S.min' hS)
    (hms_cyc : ∀ t : Fin L, ms t ≠ ms ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (Ms : Fin L → DiskAut) (x : Fin (L + 1) → UFAlg)
    (hMs_conn : ∀ t : Fin L, (Ms t).IsConnector)
    (hx_last : x (Fin.last L) = x 0)
    (hx_step : ∀ t : Fin L, (x t.succ) ^ (ms t : ℕ) = (Ms t).evalField ((x t.castSucc) ^ (ms t : ℕ)))
    (hx_trans : ∀ t : Fin (L + 1), Transcendental ℂ (x t))
    (hx_algK0 : ∀ t : Fin (L + 1),
      IsAlgebraic (IntermediateField.adjoin ℂ ({(x 0) ^ (S.min' hS : ℕ)} : Set UFAlg)) (x t)) :
    Nonempty (CycleData S (S.min' hS)) := by
  classical
  set a : ℕ+ := S.min' hS
  have hS_min : ∀ m ∈ S, a ≤ m := fun m hm => Finset.min'_le S m hm
  have hL_pos : 0 < L := by omega
  let K0 : IntermediateField ℂ UFAlg := IntermediateField.adjoin ℂ ({(x 0) ^ (a : ℕ)} : Set UFAlg)
  -- Extract the strictly increasing list `pos` of level-`a` positions:
  let isA : ℕ → Bool := fun t => if h : t < L then decide (ms ⟨t, h⟩ = a) else false
  let pos : List ℕ := (List.range L).filter isA
  have hpos_mem : ∀ t : ℕ, t ∈ pos ↔ ∃ h : t < L, ms ⟨t, h⟩ = a := by
    intro t
    simp only [pos, List.mem_filter, List.mem_range, isA]
    constructor
    · rintro ⟨ht, hb⟩
      simp only [ht, ↓reduceDIte, decide_eq_true_eq] at hb
      exact ⟨ht, hb⟩
    · rintro ⟨ht, hms⟩
      exact ⟨ht, by simp [ht, hms]⟩
  have hpos_pw : pos.Pairwise (· < ·) := List.pairwise_lt_range.filter isA
  have hlast_mem : L - 1 ∈ pos := (hpos_mem (L - 1)).mpr ⟨by omega, hms_last⟩
  let n : ℕ := pos.length
  have hn_pos : 0 < n := List.length_pos_iff.mpr (List.ne_nil_of_mem hlast_mem)
  have hpos_lt : ∀ (i : ℕ) (hi : i < n), pos[i]'hi < L := fun i hi =>
    ((hpos_mem _).mp (List.getElem_mem hi)).1
  have hpos_eqA : ∀ (i : ℕ) (hi : i < n), ms ⟨pos[i]'hi, hpos_lt i hi⟩ = a := fun i hi =>
    ((hpos_mem _).mp (List.getElem_mem hi)).2
  have hpos_mono : ∀ {i j : ℕ} (hi : i < n) (hj : j < n), i < j → pos[i]'hi < pos[j]'hj :=
    fun hi hj hij => List.pairwise_iff_getElem.mp hpos_pw _ _ hi hj hij
  have hpos_last : pos[n - 1]'(by omega) = L - 1 := by
    have hlt_last : pos[n - 1]'(by omega) < L := hpos_lt (n - 1) (by omega)
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hlast_mem
    by_cases heq : idx = n - 1
    · have hget : pos[n - 1]'(by omega) = pos[idx]'hidx := by congr 1; exact heq.symm
      rw [hget]; exact hval
    · have hgt := hpos_mono hidx (by omega : n - 1 < n) (by omega)
      omega
  have hpos_zero_ne : ms ⟨0, hL_pos⟩ ≠ a := by
    have hc := hms_cyc ⟨L - 1, by omega⟩
    have hmod : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
    have hget : ms ⟨(L - 1 + 1) % L, Nat.mod_lt _ hL_pos⟩ = ms ⟨0, hL_pos⟩ := by
      congr 1; exact Fin.ext hmod
    rw [hget, hms_last] at hc
    exact hc.symm
  have hpos_first_pos : 0 < pos[0]'hn_pos := by
    by_contra h0
    have heq0 : pos[0]'hn_pos = 0 := by omega
    have hA := hpos_eqA 0 hn_pos
    have hfin : (⟨pos[0]'hn_pos, hpos_lt 0 hn_pos⟩ : Fin L) = ⟨0, hL_pos⟩ := Fin.ext heq0
    rw [hfin] at hA
    exact hpos_zero_ne hA
  have hpos_gap : ∀ (k : ℕ) (hk : k + 1 < n), pos[k]'(by omega) + 1 < pos[k + 1]'hk := by
    intro k hk
    have hlt := hpos_mono (by omega : k < n) hk (by omega)
    by_contra hle
    have heq : pos[k + 1]'hk = pos[k]'(by omega) + 1 := by omega
    have hpk_lt : pos[k]'(by omega) < L := hpos_lt k (by omega)
    have hc := hms_cyc ⟨pos[k]'(by omega), hpk_lt⟩
    have hmod : (pos[k]'(by omega) + 1) % L = pos[k + 1]'hk := by
      rw [← heq, Nat.mod_eq_of_lt (by have := hpos_lt (k + 1) hk; omega)]
    have hget : ms ⟨(pos[k]'(by omega) + 1) % L, Nat.mod_lt _ hL_pos⟩ =
        ms ⟨pos[k + 1]'hk, hpos_lt (k + 1) hk⟩ := by congr 1; exact Fin.ext hmod
    rw [hget, hpos_eqA k (by omega), hpos_eqA (k + 1) hk] at hc
    exact hc rfl
  let startPos : Fin n → ℕ := fun k => if h0 : k.1 = 0 then 0 else pos[k.1 - 1]'(by omega) + 1
  let endPos : Fin n → ℕ := fun k => pos[k.1]'k.2
  have hend_lt : ∀ k : Fin n, endPos k < L := fun k => hpos_lt k.1 k.2
  have hstart_lt_end : ∀ k : Fin n, startPos k < endPos k := by
    intro k
    by_cases h0 : k.1 = 0
    · simp only [startPos, endPos, h0, ↓reduceDIte]
      exact hpos_first_pos
    · simp only [startPos, endPos, h0, ↓reduceDIte]
      have h := hpos_gap (k.1 - 1) (by omega)
      have hget : pos[k.1 - 1 + 1]'(by omega) = pos[k.1]'k.2 := by congr 1; omega
      rw [← hget]; exact h
  have hgap_neA : ∀ (k : Fin n) (t : ℕ) (htL : t < L),
      startPos k ≤ t → t < endPos k → ms ⟨t, htL⟩ ≠ a := by
    intro k t htL hlo hhi hta
    have ht_mem : t ∈ pos := (hpos_mem t).mpr ⟨htL, hta⟩
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem ht_mem
    have hidx_lt : idx < k.1 := by
      by_contra hge
      by_cases heq : idx = k.1
      · have h1 : pos[idx]'hidx = endPos k := by simp only [endPos]; congr 1
        omega
      · have hgt := hpos_mono k.2 hidx (by omega)
        have h1 : pos[k.1]'k.2 = endPos k := rfl
        omega
    by_cases hk0 : k.1 = 0
    · omega
    · have hle_prev : pos[idx]'hidx ≤ pos[k.1 - 1]'(by omega) := by
        by_cases heq : idx = k.1 - 1
        · have h1 : pos[idx]'hidx = pos[k.1 - 1]'(by omega) := by congr 1
          omega
        · exact le_of_lt (hpos_mono hidx (by omega : k.1 - 1 < n) (by omega))
      simp only [startPos, hk0, ↓reduceDIte] at hlo
      omega
  let w : Fin n → ChainWord := fun k =>
    { len := endPos k - startPos k
      len_pos := by have := hstart_lt_end k; omega
      levels := fun j => ms ⟨startPos k + j.1, by have := hend_lt k; omega⟩
      maps := fun j => Ms ⟨startPos k + j.1, by have := hend_lt k; omega⟩
      distinct_adj := by
        intro j hj
        have hend := hend_lt k
        have hc := hms_cyc ⟨startPos k + j.1, by omega⟩
        have hmod : (startPos k + j.1 + 1) % L = startPos k + (j.1 + 1) :=
          Nat.mod_eq_of_lt (by omega)
        have hget : ms ⟨(startPos k + j.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ =
            ms ⟨startPos k + (j.1 + 1), by omega⟩ := by congr 1; exact Fin.ext hmod
        rw [hget] at hc
        exact hc
      all_connectors := fun j =>
        hMs_conn ⟨startPos k + j.1, by have := hend_lt k; omega⟩ }
  have hw_len : ∀ k : Fin n, (w k).len = endPos k - startPos k := fun _ => rfl
  have hw_inS' : ∀ k : Fin n, (w k).InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) := by
    intro k j
    have hend := hend_lt k
    have hj_lt : j.1 < endPos k - startPos k := j.2
    have hne : ms ⟨startPos k + j.1, by omega⟩ ≠ a :=
      hgap_neA k (startPos k + j.1) (by omega) (by omega) (by omega)
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hmsS _⟩)
  have hw_above : ∀ k : Fin n, (w k).Above a := by
    intro k j
    have hmem : (w k).levels j ∈ S.erase a := Finset.mem_coe.mp (hw_inS' k j)
    rcases Finset.mem_erase.mp hmem with ⟨hne, hmS⟩
    exact lt_of_le_of_ne (hS_min _ hmS) hne.symm
  let v : ∀ k : Fin n, Fin ((w k).len + 1) → UFAlg := fun k j =>
    x ⟨startPos k + j.1, by
      have hend := hend_lt k
      have hst := hstart_lt_end k
      have hj_lt : j.1 < endPos k - startPos k + 1 := j.2
      omega⟩
  have hv_tuple : ∀ k : Fin n, (w k).IsChainTuple (v k) := by
    intro k
    refine ⟨hx_trans _, fun j => ?_⟩
    have hend := hend_lt k
    have hst := hstart_lt_end k
    have hj_lt : j.1 < endPos k - startPos k := j.2
    let idx : Fin L := ⟨startPos k + j.1, by omega⟩
    have htr : Transcendental ℂ ((v k j.castSucc) ^ ((w k).levels j : ℕ)) :=
      (transcendental_pow_iff ((w k).levels j).pos).mpr (hx_trans _)
    refine ⟨((w k).maps j).denom_evalField_ne_zero htr, ?_⟩
    have hstep := hx_step idx
    have h1 : (⟨startPos k + j.succ.1, by
        have : j.succ.1 < endPos k - startPos k + 1 := j.succ.2; omega⟩ : Fin (L + 1)) = idx.succ :=
      Fin.ext (by simp [idx]; omega)
    have h2 : (⟨startPos k + j.castSucc.1, by
        have : j.castSucc.1 < endPos k - startPos k + 1 := j.castSucc.2; omega⟩ : Fin (L + 1)) = idx.castSucc :=
      Fin.ext (by simp [idx])
    change (x ⟨startPos k + j.succ.1, by
        have : j.succ.1 < endPos k - startPos k + 1 := j.succ.2; omega⟩) ^ (ms idx : ℕ) =
      (Ms idx).evalField ((x ⟨startPos k + j.castSucc.1, by
        have : j.castSucc.1 < endPos k - startPos k + 1 := j.castSucc.2; omega⟩) ^ (ms idx : ℕ))
    rw [h1, h2]
    exact hstep
  let J : Fin n → DiskAut := fun k => Ms ⟨endPos k, hend_lt k⟩
  have hJ_conn : ∀ k : Fin n, (J k).IsConnector := fun k => hMs_conn ⟨endPos k, hend_lt k⟩
  have hx_congr : ∀ {i j : Fin (L + 1)}, i.1 = j.1 → x i = x j := fun h => congrArg x (Fin.ext h)
  have hconn : ∀ k : Fin n,
      (v ⟨(k.1 + 1) % n, Nat.mod_lt _ hn_pos⟩ 0) ^ (a : ℕ) =
        (J k).evalField ((v k (Fin.last (w k).len)) ^ (a : ℕ)) := by
    intro k
    have hend := hend_lt k
    have hstep := hx_step ⟨endPos k, hend⟩
    have hms_a : ms ⟨endPos k, hend⟩ = a := hpos_eqA k.1 k.2
    rw [hms_a] at hstep
    have hr_eq : (v k (Fin.last (w k).len)) ^ (a : ℕ) = (x ⟨endPos k, by omega⟩) ^ (a : ℕ) := by
      apply congrArg (· ^ (a : ℕ))
      exact hx_congr (by dsimp [w]; have := hstart_lt_end k; omega)
    have hl_eq : (v ⟨(k.1 + 1) % n, Nat.mod_lt _ hn_pos⟩ 0) ^ (a : ℕ) =
        (x ⟨endPos k + 1, by omega⟩) ^ (a : ℕ) := by
      by_cases hkn : k.1 + 1 < n
      · have hmod : (k.1 + 1) % n = k.1 + 1 := Nat.mod_eq_of_lt hkn
        apply congrArg (· ^ (a : ℕ))
        exact hx_congr (by
          have hk1_ne : (k.1 + 1) % n ≠ 0 := by omega
          simp only [Fin.val_zero, add_zero, startPos, hk1_ne, ↓reduceDIte, endPos]
          congr 2; omega)
      · have hkn_eq : k.1 = n - 1 := by omega
        have hmod : (k.1 + 1) % n = 0 := by rw [show k.1 + 1 = n by omega, Nat.mod_self]
        have hend_last : endPos k = L - 1 := by
          have : pos[k.1]'k.2 = pos[n - 1]'(by omega) := by congr 1
          exact this.trans hpos_last
        have hx_end : x ⟨endPos k + 1, by omega⟩ = x 0 := by
          have hfin : (⟨endPos k + 1, by omega⟩ : Fin (L + 1)) = Fin.last L :=
            Fin.ext (by simp [hend_last]; omega)
          rw [hfin, hx_last]
        rw [hx_end]
        apply congrArg (· ^ (a : ℕ))
        exact hx_congr (by simp [startPos, hmod])
    rw [hr_eq, hl_eq]
    exact hstep
  have hv0_eq_x0 : v ⟨0, hn_pos⟩ 0 = x 0 :=
    hx_congr (by simp [startPos])
  have hx_algK0' : ∀ t : Fin (L + 1),
      IsAlgebraic (IntermediateField.adjoin ℂ ({(v ⟨0, hn_pos⟩ 0) ^ (a : ℕ)} : Set UFAlg)) (x t) := by
    intro t
    have hK0_eq : IntermediateField.adjoin ℂ ({(v ⟨0, hn_pos⟩ 0) ^ (a : ℕ)} : Set UFAlg) = K0 := by
      dsimp only [K0]; rw [hv0_eq_x0]
    exact hK0_eq.symm ▸ hx_algK0 t
  refine ⟨⟨n, hn_pos, w, hw_inS', hw_above, v, hv_tuple, J, hJ_conn, hconn, ?_⟩⟩
  intro _ k
  exact ⟨(hx_algK0' _).pow _, (hx_algK0' _).pow _⟩

/-! ### Part 4: Function Field `F` of a `CycleData` & Contradictions for `n = 1` and `n ≥ 2` -/

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Build `IsFunctionField1 F` for `F = ℂ(range ell ∪ range rEnd)` from a `CycleData`. -/
private lemma cycleData_isFunctionField1 {S : Finset ℕ+} {a : ℕ+} (C : CycleData S a) :
    let ell : Fin C.n → UFAlg := fun k => (C.v k 0) ^ (a : ℕ)
    let rEnd : Fin C.n → UFAlg := fun k => (C.v k (Fin.last (C.w k).len)) ^ (a : ℕ)
    IsFunctionField1 (IntermediateField.adjoin ℂ (Set.range ell ∪ Set.range rEnd)) := by
  classical
  intro ell rEnd
  let F : IntermediateField ℂ UFAlg := IntermediateField.adjoin ℂ (Set.range ell ∪ Set.range rEnd)
  let ellF : Fin C.n → F := fun k => ⟨ell k, IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨k, rfl⟩)⟩
  let rF : Fin C.n → F := fun k => ⟨rEnd k, IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨k, rfl⟩)⟩
  let x0F : F := ellF ⟨0, C.hn_pos⟩
  have hx0F_trans : Transcendental ℂ x0F := by
    rw [← transcendental_coe_iff]
    exact (transcendental_pow_iff a.pos).mpr (C.hv_tuple ⟨0, C.hn_pos⟩).1
  refine ⟨x0F, hx0F_trans, ?_⟩
  let K0 : IntermediateField ℂ UFAlg := IntermediateField.adjoin ℂ ({(x0F : UFAlg)} : Set UFAlg)
  let KF : IntermediateField ℂ F := IntermediateField.adjoin ℂ ({x0F} : Set F)
  let genSet : Finset F := Finset.univ.image ellF ∪ Finset.univ.image rF
  have hK0_eq : ∀ z : UFAlg, z ∈ K0 → ∃ w : KF, ((w : F) : UFAlg) = z := by
    intro z hz
    let S_K : IntermediateField ℂ UFAlg :=
      { carrier := { u : UFAlg | ∃ w : KF, ((w : F) : UFAlg) = u }
        mul_mem' := by rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ * w₂, rfl⟩
        one_mem' := ⟨1, rfl⟩
        add_mem' := by rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, rfl⟩
        zero_mem' := ⟨0, rfl⟩
        algebraMap_mem' := fun c => ⟨algebraMap ℂ KF c, rfl⟩
        inv_mem' := by rintro _ ⟨w, rfl⟩; exact ⟨w⁻¹, rfl⟩ }
    have hle : K0 ≤ S_K := by
      rw [IntermediateField.adjoin_le_iff]
      intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      exact ⟨⟨x0F, IntermediateField.subset_adjoin ℂ _ rfl⟩, rfl⟩
    exact hle hz
  let φ : K0 →+* KF.toSubfield :=
    { toFun := fun c => ⟨(hK0_eq c.1 c.2).choose.1, (hK0_eq c.1 c.2).choose.2⟩
      map_one' := Subtype.ext (Subtype.ext ((hK0_eq (1 : K0).1 (1 : K0).2).choose_spec))
      map_mul' := fun c₁ c₂ => Subtype.ext (Subtype.ext (by
        have h1 := (hK0_eq (c₁ * c₂).1 (c₁ * c₂).2).choose_spec
        have h2 := (hK0_eq c₁.1 c₁.2).choose_spec
        have h3 := (hK0_eq c₂.1 c₂.2).choose_spec
        calc (((hK0_eq (c₁ * c₂).1 (c₁ * c₂).2).choose : F) : UFAlg) = (c₁ * c₂).1 := h1
          _ = c₁.1 * c₂.1 := rfl
          _ = (((hK0_eq c₁.1 c₁.2).choose : F) : UFAlg) * (((hK0_eq c₂.1 c₂.2).choose : F) : UFAlg) := by
                rw [h2, h3]))
      map_zero' := Subtype.ext (Subtype.ext ((hK0_eq (0 : K0).1 (0 : K0).2).choose_spec))
      map_add' := fun c₁ c₂ => Subtype.ext (Subtype.ext (by
        have h1 := (hK0_eq (c₁ + c₂).1 (c₁ + c₂).2).choose_spec
        have h2 := (hK0_eq c₁.1 c₁.2).choose_spec
        have h3 := (hK0_eq c₂.1 c₂.2).choose_spec
        calc (((hK0_eq (c₁ + c₂).1 (c₁ + c₂).2).choose : F) : UFAlg) = (c₁ + c₂).1 := h1
          _ = c₁.1 + c₂.1 := rfl
          _ = (((hK0_eq c₁.1 c₁.2).choose : F) : UFAlg) + (((hK0_eq c₂.1 c₂.2).choose : F) : UFAlg) := by
                rw [h2, h3])) }
  have hφ_val : ∀ c : K0, (((φ c : KF.toSubfield) : F) : UFAlg) = c.1 := fun c =>
    (hK0_eq c.1 c.2).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ h
    apply Subtype.ext
    rw [← hφ_val c₁, ← hφ_val c₂, h]
  have hgen_int : ∀ y ∈ genSet, IsIntegral KF.toSubfield y := by
    intro y hy
    have hy_algK0 : IsAlgebraic K0 (y : UFAlg) := by
      rcases Finset.mem_union.mp hy with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
        exact (C.hall_alg k).1
      · rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
        exact (C.hall_alg k).2
    rcases hy_algK0 with ⟨P, hP_ne, hP_eval⟩
    have hPm_ne : P.map φ ≠ 0 := by
      intro h0
      exact hP_ne (Polynomial.map_injective φ hφ_inj (h0.trans (Polynomial.map_zero φ).symm))
    have hPm_eval : Polynomial.aeval y (P.map φ) = 0 := by
      apply F.val.injective
      rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map]
      change F.val.toRingHom (Polynomial.eval₂ ((algebraMap KF.toSubfield F).comp φ) y P) = 0
      rw [Polynomial.hom_eval₂]
      have hring : F.val.toRingHom.comp ((algebraMap KF.toSubfield F).comp φ) = algebraMap K0 UFAlg := by
        ext c; exact hφ_val c
      rw [hring]
      exact hP_eval
    exact isAlgebraic_iff_isIntegral.mp ⟨P.map φ, hPm_ne, hPm_eval⟩
  have hfin_adjoin : Module.Finite KF.toSubfield
      (IntermediateField.adjoin KF.toSubfield (genSet : Set F)) :=
    finite_adjoin_finset_of_isIntegral KF.toSubfield genSet hgen_int
  have htop : IntermediateField.adjoin KF.toSubfield (genSet : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let T : IntermediateField ℂ UFAlg :=
      { carrier := { z : UFAlg | ∃ w : IntermediateField.adjoin KF.toSubfield (genSet : Set F),
          ((w : F) : UFAlg) = z }
        mul_mem' := by rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ * w₂, rfl⟩
        one_mem' := ⟨1, rfl⟩
        add_mem' := by rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, rfl⟩
        zero_mem' := ⟨0, rfl⟩
        algebraMap_mem' := fun c =>
          ⟨algebraMap KF.toSubfield _ ⟨algebraMap ℂ F c, KF.algebraMap_mem c⟩, rfl⟩
        inv_mem' := by rintro _ ⟨w, rfl⟩; exact ⟨w⁻¹, rfl⟩ }
    have hle : F ≤ T := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨⟨ellF k, IntermediateField.subset_adjoin _ _ (by simp [genSet])⟩, rfl⟩
      · exact ⟨⟨rF k, IntermediateField.subset_adjoin _ _ (by simp [genSet])⟩, rfl⟩
    rcases hle y.2 with ⟨w, hw⟩
    have hwy : (w : F) = y := Subtype.ext hw
    exact hwy ▸ w.2
  let e : IntermediateField.adjoin KF.toSubfield (genSet : Set F) ≃ₗ[KF] F :=
    { toFun := fun y => (y : F)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨y, htop.symm ▸ IntermediateField.mem_top⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  have _ : Module.Finite KF (IntermediateField.adjoin KF.toSubfield (genSet : Set F)) := hfin_adjoin
  exact Module.Finite.equiv e

/-- Extract the two boundary end actions (`sL` at `ellF (start % n)`, `sR` at `rF ((start + m - 1) % n)`)
from a shortest generating arc of length `1 ≤ m ≤ n - 1`. -/
private lemma shortest_arc_end_actions
    (CT : CurveTheory UFAlg) {S : Finset ℕ+} {a : ℕ+} (C : CycleData S a)
    (hn2 : 2 ≤ C.n)
    (F : IntermediateField ℂ UFAlg) (hF : IsFunctionField1 F)
    (ellF rF : Fin C.n → F)
    (hellF : ∀ k, (ellF k : UFAlg) = (C.v k 0) ^ (a : ℕ))
    (hrF : ∀ k, (rF k : UFAlg) = (C.v k (Fin.last (C.w k).len)) ^ (a : ℕ))
    (u : ∀ k : Fin C.n, Fin ((C.w k).len + 1) → F)
    (hu_eq : ∀ k j, (u k j : UFAlg) = (C.v k j) ^ ((C.w k).junctionGcd a j))
    (hu_trans : ∀ k, Transcendental ℂ (u k 0))
    (hu_pow : ∀ k (j : Fin (C.w k).len),
      ((u k j.succ : UFAlg) ^ (((C.w k).levels j : ℕ) / (C.w k).junctionGcd a j.succ)) =
        ((C.w k).maps j).evalField
          ((u k j.castSucc : UFAlg) ^ (((C.w k).levels j : ℕ) / (C.w k).junctionGcd a j.castSucc)))
    (hu_left : ∀ k, ((u k 0 : UFAlg) ^ ((a : ℕ) / (C.w k).junctionGcd a 0)) = (ellF k : UFAlg))
    (hu_right : ∀ k, ((u k (Fin.last (C.w k).len) : UFAlg) ^
      ((a : ℕ) / (C.w k).junctionGcd a (Fin.last (C.w k).len))) = (rF k : UFAlg))
    (start m : ℕ) (hm1 : 1 ≤ m)
    (hgen_arc : IntermediateField.adjoin ℂ
      ({ x : UFAlg | ∃ j : Fin m,
        x = (ellF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∨
        x = (rF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) }) = F)
    (hmin_arc : ∀ (start' m' : ℕ), 1 ≤ m' → m' < m →
      IntermediateField.adjoin ℂ
        ({ x : UFAlg | ∃ j : Fin m',
          x = (ellF ⟨(start' + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∨
          x = (rF ⟨(start' + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) }) ≠ F) :
    let idxL : Fin C.n := ⟨start % C.n, Nat.mod_lt _ C.hn_pos⟩
    let idxR : Fin C.n := ⟨(start + (m - 1)) % C.n, Nat.mod_lt _ C.hn_pos⟩
    (∃ (sL : F ≃ₐ[ℂ] F),
      Nonempty { ea : EndAction F a (ellF idxL) sL // ea.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) }) ∧
    (∃ (sR : F ≃ₐ[ℂ] F),
      Nonempty { ea : EndAction F a (rF idxR) sR // ea.InLevels ((S.erase a : Finset ℕ+) : Set ℕ+) }) := by
  intro idxL idxR
  constructor
  · -- Left boundary end action `sL` at `ellF idxL` via reversed gap `(C.w idxL).reverse`:
    let wL : ChainWord := (C.w idxL).reverse
    let vL : Fin (wL.len + 1) → UFAlg := fun j => C.v idxL ⟨(C.w idxL).len - j.1, by omega⟩
    have hvL : wL.IsChainTuple vL := reverse_isChainTuple (C.w idxL) (C.v idxL) (C.hv_tuple idxL)
    have huL : ∀ j : Fin (wL.len + 1), (vL j) ^ (wL.junctionGcd a j) ∈ F := by
      intro j
      rw [reverse_junctionGcd_eq (C.w idxL) a j]
      have hj : j.1 < (C.w idxL).len + 1 := j.2
      rw [← hu_eq idxL ⟨(C.w idxL).len - j.1, by omega⟩]
      exact (u idxL ⟨(C.w idxL).len - j.1, by omega⟩).2
    have hvL_0 : (vL 0) ^ (a : ℕ) = (rF idxL : UFAlg) := by
      rw [hrF idxL]; simp only [vL, Fin.val_zero, Nat.sub_zero]; rfl
    have hvL_last : (ellF idxL : UFAlg) = (vL (Fin.last wL.len)) ^ (a : ℕ) := by
      rw [hellF idxL]; simp only [vL, Fin.val_last]
      congr 2; exact Fin.ext (by dsimp [wL, ChainWord.reverse]; omega)
    by_cases hm_eq1 : m = 1
    · let QL : IntermediateField ℂ UFAlg := IntermediateField.adjoin ℂ ({(rF idxL : UFAlg)} : Set UFAlg)
      have hQL_le : QL ≤ F := by
        rw [IntermediateField.adjoin_le_iff]; intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact (rF idxL).2
      have hQL_ne : QL ≠ F := by
        have h := (corollary_3_4_gap_strict_gt_endpoint_proved CT F hF a (C.w idxL) (C.hw_above idxL)
          (u idxL) (hu_trans idxL) (hu_pow idxL)).2
        rwa [hu_right idxL] at h
      have hzGen : ∀ y : UFAlg, y ∈ F ↔ y ∈ IntermediateField.adjoin ℂ ((QL : Set UFAlg) ∪ {(ellF idxL : UFAlg)}) := by
        intro y
        constructor
        · intro hy
          rw [← hgen_arc] at hy
          have hle : IntermediateField.adjoin ℂ
              ({ x : UFAlg | ∃ j : Fin m,
                x = (ellF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∨
                x = (rF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) }) ≤
              IntermediateField.adjoin ℂ ((QL : Set UFAlg) ∪ {(ellF idxL : UFAlg)}) := by
            rw [IntermediateField.adjoin_le_iff]
            rintro z ⟨j, rfl | rfl⟩
            · have hj0 : j.1 = 0 := by omega
              have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) = idxL :=
                Fin.ext (by simp [idxL, hj0])
              rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)
            · have hj0 : j.1 = 0 := by omega
              have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) = idxL :=
                Fin.ext (by simp [idxL, hj0])
              rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ (Or.inl (IntermediateField.subset_adjoin ℂ _ rfl))
          exact hle hy
        · intro hy
          have hle : IntermediateField.adjoin ℂ ((QL : Set UFAlg) ∪ {(ellF idxL : UFAlg)}) ≤ F := by
            rw [IntermediateField.adjoin_le_iff]; rintro z (hz | rfl); exact hQL_le hz; exact (ellF idxL).2
          exact hle hy
      exact endAction_from_gap _ a wL (reverse_above (C.hw_above idxL)) (reverse_inLevels (C.hw_inS' idxL))
        vL hvL F QL hQL_le hQL_ne huL (by rw [hvL_0]; exact IntermediateField.subset_adjoin ℂ _ rfl)
        (ellF idxL) hvL_last hzGen
    · have hm_ge2 : 2 ≤ m := by omega
      let QL : IntermediateField ℂ UFAlg := IntermediateField.adjoin ℂ
        ({ x : UFAlg | ∃ j : Fin (m - 1),
          x = (ellF ⟨(start + 1 + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∨
          x = (rF ⟨(start + 1 + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) })
      have hQL_le : QL ≤ F := by
        rw [IntermediateField.adjoin_le_iff]; rintro z ⟨j, rfl | rfl⟩; exact (ellF _).2; exact (rF _).2
      have hQL_ne : QL ≠ F := hmin_arc (start + 1) (m - 1) (by omega) (by omega)
      have hrL_in_QL : (rF idxL : UFAlg) ∈ QL := by
        have hell_next : (ellF ⟨(idxL.1 + 1) % C.n, Nat.mod_lt _ C.hn_pos⟩ : UFAlg) ∈ QL := by
          have hfin : (⟨(idxL.1 + 1) % C.n, Nat.mod_lt _ C.hn_pos⟩ : Fin C.n) =
              ⟨(start + 1 + 0) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ := by
            apply Fin.ext; simp only [idxL, add_zero]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ ⟨⟨0, by omega⟩, Or.inl rfl⟩
        have hr_tr : Transcendental ℂ (rF idxL : UFAlg) := by
          rw [hrF idxL]
          exact (transcendental_pow_iff a.pos).mpr ((ChainWord.IsChainTuple.transcendental_all (C.hv_tuple idxL)) _)
        have hinv := (DiskAut.inv_evalField_evalField (C.J idxL) ((C.J idxL).denom_evalField_ne_zero hr_tr)).2
        have hcL : (ellF ⟨(idxL.1 + 1) % C.n, Nat.mod_lt _ C.hn_pos⟩ : UFAlg) =
            (C.J idxL).evalField (rF idxL : UFAlg) := by
          rw [hellF, hrF]; exact C.hconn idxL
        rw [← hinv, ← hcL]
        exact DiskAut.evalField_mem QL (C.J idxL)⁻¹ hell_next
      have hzGen : ∀ y : UFAlg, y ∈ F ↔ y ∈ IntermediateField.adjoin ℂ ((QL : Set UFAlg) ∪ {(ellF idxL : UFAlg)}) := by
        intro y
        constructor
        · intro hy
          rw [← hgen_arc] at hy
          have hle : IntermediateField.adjoin ℂ
              ({ x : UFAlg | ∃ j : Fin m,
                x = (ellF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∨
                x = (rF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) }) ≤
              IntermediateField.adjoin ℂ ((QL : Set UFAlg) ∪ {(ellF idxL : UFAlg)}) := by
            rw [IntermediateField.adjoin_le_iff]
            rintro z ⟨j, rfl | rfl⟩
            · by_cases hj0 : j.1 = 0
              · have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) = idxL :=
                  Fin.ext (by simp [idxL, hj0])
                rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)
              · have hmemQ : (ellF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∈ QL := by
                  have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) =
                      ⟨(start + 1 + (j.1 - 1)) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ :=
                    Fin.ext (by dsimp; congr 1; omega)
                  rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ ⟨⟨j.1 - 1, by omega⟩, Or.inl rfl⟩
                exact IntermediateField.subset_adjoin ℂ _ (Or.inl hmemQ)
            · by_cases hj0 : j.1 = 0
              · have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) = idxL :=
                  Fin.ext (by simp [idxL, hj0])
                rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ (Or.inl hrL_in_QL)
              · have hmemQ : (rF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∈ QL := by
                  have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) =
                      ⟨(start + 1 + (j.1 - 1)) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ :=
                    Fin.ext (by dsimp; congr 1; omega)
                  rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ ⟨⟨j.1 - 1, by omega⟩, Or.inr rfl⟩
                exact IntermediateField.subset_adjoin ℂ _ (Or.inl hmemQ)
          exact hle hy
        · intro hy
          have hle : IntermediateField.adjoin ℂ ((QL : Set UFAlg) ∪ {(ellF idxL : UFAlg)}) ≤ F := by
            rw [IntermediateField.adjoin_le_iff]; rintro z (hz | rfl); exact hQL_le hz; exact (ellF idxL).2
          exact hle hy
      exact endAction_from_gap _ a wL (reverse_above (C.hw_above idxL)) (reverse_inLevels (C.hw_inS' idxL))
        vL hvL F QL hQL_le hQL_ne huL (by rw [hvL_0]; exact hrL_in_QL) (ellF idxL) hvL_last hzGen
  · -- Right boundary end action `sR` at `rF idxR` via forward gap `C.w idxR`:
    have huR : ∀ j : Fin ((C.w idxR).len + 1), (C.v idxR j) ^ ((C.w idxR).junctionGcd a j) ∈ F := fun j => by
      rw [← hu_eq idxR j]; exact (u idxR j).2
    by_cases hm_eq1 : m = 1
    · let QR : IntermediateField ℂ UFAlg := IntermediateField.adjoin ℂ ({(ellF idxR : UFAlg)} : Set UFAlg)
      have hQR_le : QR ≤ F := by
        rw [IntermediateField.adjoin_le_iff]; intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact (ellF idxR).2
      have hQR_ne : QR ≠ F := by
        have h := (corollary_3_4_gap_strict_gt_endpoint_proved CT F hF a (C.w idxR) (C.hw_above idxR)
          (u idxR) (hu_trans idxR) (hu_pow idxR)).1
        rwa [hu_left idxR] at h
      have hzGen : ∀ y : UFAlg, y ∈ F ↔ y ∈ IntermediateField.adjoin ℂ ((QR : Set UFAlg) ∪ {(rF idxR : UFAlg)}) := by
        intro y
        constructor
        · intro hy
          rw [← hgen_arc] at hy
          have hle : IntermediateField.adjoin ℂ
              ({ x : UFAlg | ∃ j : Fin m,
                x = (ellF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∨
                x = (rF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) }) ≤
              IntermediateField.adjoin ℂ ((QR : Set UFAlg) ∪ {(rF idxR : UFAlg)}) := by
            rw [IntermediateField.adjoin_le_iff]
            rintro z ⟨j, rfl | rfl⟩
            · have hj0 : j.1 = 0 := by omega
              have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) = idxR :=
                Fin.ext (by simp [idxR, hj0, hm_eq1])
              rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ (Or.inl (IntermediateField.subset_adjoin ℂ _ rfl))
            · have hj0 : j.1 = 0 := by omega
              have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) = idxR :=
                Fin.ext (by simp [idxR, hj0, hm_eq1])
              rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)
          exact hle hy
        · intro hy
          have hle : IntermediateField.adjoin ℂ ((QR : Set UFAlg) ∪ {(rF idxR : UFAlg)}) ≤ F := by
            rw [IntermediateField.adjoin_le_iff]; rintro z (hz | rfl); exact hQR_le hz; exact (rF idxR).2
          exact hle hy
      exact endAction_from_gap _ a (C.w idxR) (C.hw_above idxR) (C.hw_inS' idxR) (C.v idxR) (C.hv_tuple idxR)
        F QR hQR_le hQR_ne huR (by rw [← hellF idxR]; exact IntermediateField.subset_adjoin ℂ _ rfl)
        (rF idxR) (hrF idxR) hzGen
    · have hm_ge2 : 2 ≤ m := by omega
      let QR : IntermediateField ℂ UFAlg := IntermediateField.adjoin ℂ
        ({ x : UFAlg | ∃ j : Fin (m - 1),
          x = (ellF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∨
          x = (rF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) })
      have hQR_le : QR ≤ F := by
        rw [IntermediateField.adjoin_le_iff]; rintro z ⟨j, rfl | rfl⟩; exact (ellF _).2; exact (rF _).2
      have hQR_ne : QR ≠ F := hmin_arc start (m - 1) (by omega) (by omega)
      have hellR_in_QR : (ellF idxR : UFAlg) ∈ QR := by
        let idxPrev : Fin C.n := ⟨(start + (m - 2)) % C.n, Nat.mod_lt _ C.hn_pos⟩
        have hr_prev : (rF idxPrev : UFAlg) ∈ QR :=
          IntermediateField.subset_adjoin ℂ _ ⟨⟨m - 2, by omega⟩, Or.inr rfl⟩
        have hfin : (⟨(idxPrev.1 + 1) % C.n, Nat.mod_lt _ C.hn_pos⟩ : Fin C.n) = idxR := by
          apply Fin.ext; simp only [idxPrev, idxR]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [← hfin, hellF, C.hconn idxPrev, ← hrF idxPrev]
        exact DiskAut.evalField_mem QR (C.J idxPrev) hr_prev
      have hzGen : ∀ y : UFAlg, y ∈ F ↔ y ∈ IntermediateField.adjoin ℂ ((QR : Set UFAlg) ∪ {(rF idxR : UFAlg)}) := by
        intro y
        constructor
        · intro hy
          rw [← hgen_arc] at hy
          have hle : IntermediateField.adjoin ℂ
              ({ x : UFAlg | ∃ j : Fin m,
                x = (ellF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∨
                x = (rF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) }) ≤
              IntermediateField.adjoin ℂ ((QR : Set UFAlg) ∪ {(rF idxR : UFAlg)}) := by
            rw [IntermediateField.adjoin_le_iff]
            rintro z ⟨j, rfl | rfl⟩
            · by_cases hjl : j.1 = m - 1
              · have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) = idxR :=
                  Fin.ext (by simp [idxR, hjl])
                rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ (Or.inl hellR_in_QR)
              · have hmemQ : (ellF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∈ QR :=
                  IntermediateField.subset_adjoin ℂ _ ⟨⟨j.1, by omega⟩, Or.inl rfl⟩
                exact IntermediateField.subset_adjoin ℂ _ (Or.inl hmemQ)
            · by_cases hjl : j.1 = m - 1
              · have hfin : (⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : Fin C.n) = idxR :=
                  Fin.ext (by simp [idxR, hjl])
                rw [hfin]; exact IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)
              · have hmemQ : (rF ⟨(start + j.1) % C.n, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hn2)⟩ : UFAlg) ∈ QR :=
                  IntermediateField.subset_adjoin ℂ _ ⟨⟨j.1, by omega⟩, Or.inr rfl⟩
                exact IntermediateField.subset_adjoin ℂ _ (Or.inl hmemQ)
          exact hle hy
        · intro hy
          have hle : IntermediateField.adjoin ℂ ((QR : Set UFAlg) ∪ {(rF idxR : UFAlg)}) ≤ F := by
            rw [IntermediateField.adjoin_le_iff]; rintro z (hz | rfl); exact hQR_le hz; exact (rF idxR).2
          exact hle hy
      exact endAction_from_gap _ a (C.w idxR) (C.hw_above idxR) (C.hw_inS' idxR) (C.v idxR) (C.hv_tuple idxR)
        F QR hQR_le hQR_ne huR (by rw [← hellF idxR]; exact hellR_in_QR) (rF idxR) (hrF idxR) hzGen

/-- Any `CycleData S a` under `hIH` contradicts `Proposition51Hyp` + `CurveTheory`. -/
private lemma cycleData_contradiction
    (hPath : Proposition51Hyp) (CT : CurveTheory UFAlg)
    {S : Finset ℕ+} {a : ℕ+}
    (hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)))
    (C : CycleData S a) : False := by
  let ell : Fin C.n → UFAlg := fun k => (C.v k 0) ^ (a : ℕ)
  let rEnd : Fin C.n → UFAlg := fun k => (C.v k (Fin.last (C.w k).len)) ^ (a : ℕ)
  let F : IntermediateField ℂ UFAlg := IntermediateField.adjoin ℂ (Set.range ell ∪ Set.range rEnd)
  let ellF : Fin C.n → F := fun k => ⟨ell k, IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨k, rfl⟩)⟩
  let rF : Fin C.n → F := fun k => ⟨rEnd k, IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨k, rfl⟩)⟩
  have hF : IsFunctionField1 F := cycleData_isFunctionField1 C
  have hu_ex : ∀ k : Fin C.n,
      (∀ j : Fin ((C.w k).len + 1), (C.v k j) ^ ((C.w k).junctionGcd a j) ∈ F) ∧
      (∀ j : Fin (C.w k).len,
        ((C.v k j.succ) ^ ((C.w k).junctionGcd a j.succ)) ^ (((C.w k).levels j : ℕ) / (C.w k).junctionGcd a j.succ) =
          ((C.w k).maps j).evalField
            (((C.v k j.castSucc) ^ ((C.w k).junctionGcd a j.castSucc)) ^
              (((C.w k).levels j : ℕ) / (C.w k).junctionGcd a j.castSucc))) := by
    intro k
    have h32 := lemma_3_2_intermediate_powers_proved S a hIH (C.w k) (C.hw_inS' k) (C.hw_above k)
      (C.v k) (C.hv_tuple k)
    refine ⟨fun j => ?_, h32.2⟩
    have hKleF : IntermediateField.adjoin ℂ ({ell k, rEnd k} : Set UFAlg) ≤ F := by
      rw [IntermediateField.adjoin_le_iff]; rintro z (rfl | rfl); exact (ellF k).2; exact (rF k).2
    exact hKleF (h32.1 j)
  let u : ∀ k : Fin C.n, Fin ((C.w k).len + 1) → F := fun k j =>
    ⟨(C.v k j) ^ ((C.w k).junctionGcd a j), (hu_ex k).1 j⟩
  have hu_trans : ∀ k : Fin C.n, Transcendental ℂ (u k 0) := by
    intro k
    rw [← transcendental_coe_iff]
    have hgpos : 0 < (C.w k).junctionGcd a 0 :=
      Nat.gcd_pos_of_pos_left _ ((C.w k).extLevel a (0 : Fin ((C.w k).len + 1)).castSucc).pos
    exact (transcendental_pow_iff hgpos).mpr (C.hv_tuple k).1
  have hu_left : ∀ k : Fin C.n,
      ((u k 0 : UFAlg) ^ ((a : ℕ) / (C.w k).junctionGcd a 0)) = (ellF k : UFAlg) := by
    intro k
    change ((C.v k 0) ^ ((C.w k).junctionGcd a 0)) ^ ((a : ℕ) / (C.w k).junctionGcd a 0) = (C.v k 0) ^ (a : ℕ)
    rw [← pow_mul]
    have hdvd : (C.w k).junctionGcd a 0 ∣ (a : ℕ) := by
      unfold ChainWord.junctionGcd ChainWord.extLevel
      simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceDIte]
      exact Nat.gcd_dvd_left _ _
    rw [Nat.mul_div_cancel' hdvd]
  have hu_right : ∀ k : Fin C.n,
      ((u k (Fin.last (C.w k).len) : UFAlg) ^ ((a : ℕ) / (C.w k).junctionGcd a (Fin.last (C.w k).len))) =
        (rF k : UFAlg) := by
    intro k
    change ((C.v k (Fin.last (C.w k).len)) ^ ((C.w k).junctionGcd a (Fin.last (C.w k).len))) ^
      ((a : ℕ) / (C.w k).junctionGcd a (Fin.last (C.w k).len)) = (C.v k (Fin.last (C.w k).len)) ^ (a : ℕ)
    rw [← pow_mul]
    have hdvd : (C.w k).junctionGcd a (Fin.last (C.w k).len) ∣ (a : ℕ) := by
      unfold ChainWord.junctionGcd ChainWord.extLevel
      have h1 : ¬ ((C.w k).len + 1 = 0) := by omega
      have h2 : ¬ ((C.w k).len + 1 ≤ (C.w k).len) := by omega
      simp only [Fin.val_succ, Fin.val_last, h1, h2, ↓reduceDIte]
      exact Nat.gcd_dvd_right _ _
    rw [Nat.mul_div_cancel' hdvd]
  by_cases hn1 : C.n = 1
  · let k0 : Fin C.n := ⟨0, C.hn_pos⟩
    have hc0 : ell k0 = (C.J k0).evalField (rEnd k0) := by
      have h := C.hconn k0
      have hmod : (k0.1 + 1) % C.n = 0 := by simp [k0, hn1]
      have hfin : (⟨(k0.1 + 1) % C.n, Nat.mod_lt _ C.hn_pos⟩ : Fin C.n) = k0 := Fin.ext hmod
      rwa [hfin] at h
    have hEqF : IntermediateField.adjoin ℂ ({rEnd k0} : Set UFAlg) = F := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact (rF k0).2
      · rw [IntermediateField.adjoin_le_iff]
        rintro z (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · have hk : k = k0 := Fin.ext (by have := k.2; omega)
          rw [hk, hc0]
          exact DiskAut.evalField_mem _ (C.J k0) (IntermediateField.subset_adjoin ℂ _ rfl)
        · have hk : k = k0 := Fin.ext (by have := k.2; omega)
          rw [hk]; exact IntermediateField.subset_adjoin ℂ _ rfl
    have hneq := (corollary_3_4_gap_strict_gt_endpoint_proved CT F hF a (C.w k0) (C.hw_above k0)
      (u k0) (hu_trans k0) (hu_ex k0).2).2
    rw [hu_right k0] at hneq
    exact hneq hEqF
  · have hn2 : 2 ≤ C.n := by have := C.hn_pos; omega
    have hgenus2 : 2 ≤ CT.genus F hF := by
      have hadj : ((u ⟨1, by omega⟩ 0 : UFAlg) ^ ((a : ℕ) / (C.w ⟨1, by omega⟩).junctionGcd a 0)) =
          (C.J ⟨0, by omega⟩).evalField
            ((u ⟨0, by omega⟩ (Fin.last (C.w ⟨0, by omega⟩).len) : UFAlg) ^
              ((a : ℕ) / (C.w ⟨0, by omega⟩).junctionGcd a (Fin.last (C.w ⟨0, by omega⟩).len))) := by
        rw [hu_left, hu_right]
        have h := C.hconn ⟨0, by omega⟩
        have hmod : (0 + 1) % C.n = 1 := Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨(0 + 1) % C.n, Nat.mod_lt _ C.hn_pos⟩ : Fin C.n) = ⟨1, by omega⟩ := Fin.ext hmod
        rwa [hfin] at h
      exact corollary_3_4_adjacent_gaps_proved CT F hF a
        (C.w ⟨0, by omega⟩) (C.w ⟨1, by omega⟩) (C.hw_above _) (C.hw_above _)
        (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (hu_trans _) (hu_trans _)
        (hu_ex _).2 (hu_ex _).2 (C.J ⟨0, by omega⟩) (C.hJ_conn _) hadj
    have hAut_fin : Finite (F ≃ₐ[ℂ] F) := CT.hurwitz_finite hF hgenus2
    obtain ⟨start, m, hm1, hmn, hgen_arc, hmin_arc⟩ :=
      prop_6_shortest_arc_bounds_proved C.n hn2 F ellF rF C.J (fun k => C.hconn k) rfl
    obtain ⟨⟨sL, ⟨⟨eaL, heaL_in⟩⟩⟩, ⟨sR, ⟨⟨eaR, heaR_in⟩⟩⟩⟩ :=
      shortest_arc_end_actions CT C hn2 F hF ellF rF (fun _ => rfl) (fun _ => rfl)
        u (fun _ _ => rfl) hu_trans (fun k => (hu_ex k).2) hu_left hu_right
        start m hm1 hgen_arc hmin_arc
    let idxL : Fin C.n := ⟨start % C.n, Nat.mod_lt _ C.hn_pos⟩
    let idxR : Fin C.n := ⟨(start + (m - 1)) % C.n, Nat.mod_lt _ C.hn_pos⟩
    let kLen : ℕ := C.n - m
    let compGap : Fin kLen → GapInField F a := fun j =>
      let idx : Fin C.n := ⟨(start + m + j.1) % C.n, Nat.mod_lt _ C.hn_pos⟩
      { word := C.w idx
        above := C.hw_above idx
        tuple := C.v idx
        isTuple := C.hv_tuple idx
        leftEnd := ellF idx
        rightEnd := rF idx
        left_eq := rfl
        right_eq := rfl }
    let P : PathData F a :=
      { len := kLen
        zL := rF idxR
        zR := ellF idxL
        zL_trans := (transcendental_pow_iff a.pos).mpr
          ((ChainWord.IsChainTuple.transcendental_all (C.hv_tuple idxR)) _)
        zR_trans := (transcendental_pow_iff a.pos).mpr (C.hv_tuple idxL).1
        zeroConnector := fun h0 => absurd h0 (by omega)
        gaps := compGap
        jLeft := fun _ => C.J idxR
        jLeft_conn := fun _ => C.hJ_conn idxR
        jLeft_eq := fun _ => by
          have hfin : (⟨(idxR.1 + 1) % C.n, Nat.mod_lt _ C.hn_pos⟩ : Fin C.n) =
              ⟨(start + m + 0) % C.n, Nat.mod_lt _ C.hn_pos⟩ := by
            apply Fin.ext; simp only [idxR, add_zero]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          change ell ⟨(start + m + 0) % C.n, Nat.mod_lt _ C.hn_pos⟩ = (C.J idxR).evalField (rEnd idxR)
          rw [← hfin]; exact C.hconn idxR
        jRight := fun _ => (C.J ⟨(start + m + (kLen - 1)) % C.n, Nat.mod_lt _ C.hn_pos⟩)⁻¹
        jRight_conn := fun _ => (DiskAut.isConnector_inv_iff _).mpr (C.hJ_conn _)
        jRight_eq := fun _ => by
          let idxLast : Fin C.n := ⟨(start + m + (kLen - 1)) % C.n, Nat.mod_lt _ C.hn_pos⟩
          have hfin : (⟨(idxLast.1 + 1) % C.n, Nat.mod_lt _ C.hn_pos⟩ : Fin C.n) = idxL := by
            apply Fin.ext; simp only [idxLast, idxL]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hsum : start + m + (kLen - 1) + 1 = start + C.n := by omega
            rw [hsum, Nat.add_mod_right]
          have hconn_last : (ellF idxL : UFAlg) = (C.J idxLast).evalField (rEnd idxLast) := by
            change ell idxL = (C.J idxLast).evalField (rEnd idxLast)
            rw [← hfin]; exact C.hconn idxLast
          have hr_tr : Transcendental ℂ (rEnd idxLast) :=
            (transcendental_pow_iff a.pos).mpr
              ((ChainWord.IsChainTuple.transcendental_all (C.hv_tuple idxLast)) _)
          have hinv := (DiskAut.inv_evalField_evalField (C.J idxLast)
            ((C.J idxLast).denom_evalField_ne_zero hr_tr)).2
          change rEnd idxLast = (C.J idxLast)⁻¹.evalField (ellF idxL : UFAlg)
          rw [hconn_last, hinv]
        jMid := fun j _ => C.J ⟨(start + m + j.1) % C.n, Nat.mod_lt _ C.hn_pos⟩
        jMid_conn := fun j _ => C.hJ_conn _
        jMid_eq := fun j _ => by
          let idxJ : Fin C.n := ⟨(start + m + j.1) % C.n, Nat.mod_lt _ C.hn_pos⟩
          have hfin : (⟨(idxJ.1 + 1) % C.n, Nat.mod_lt _ C.hn_pos⟩ : Fin C.n) =
              ⟨(start + m + (j.1 + 1)) % C.n, Nat.mod_lt _ C.hn_pos⟩ := by
            apply Fin.ext; dsimp only [idxJ]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            exact congrArg (· % C.n) (by omega)
          change ell ⟨(start + m + (j.1 + 1)) % C.n, Nat.mod_lt _ C.hn_pos⟩ =
            (C.J idxJ).evalField (rEnd idxJ)
          rw [← hfin]; exact C.hconn idxJ }
    have hinf := hPath CT S a hIH F hF P (fun j => C.hw_inS' _) sR sL eaR eaL heaR_in heaL_in
    exact hinf (Set.toFinite _)

/-! ### Part 5: Finite-level induction and Theorem 1.1 -/

/-- Theorem 1.1, proved from `Proposition51Hyp` and `CurveTheoryHyp` by strong induction
on `S.card` for finite level sets `S : Finset ℕ+`. -/
theorem theorem_1_1_circle_amalgam_of_path
    (hPath : Proposition51Hyp)
    (hCurve : ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω], CurveTheory Ω) :
    Function.Injective circleAmalgamHom := by
  apply circleAmalgamHom_injective_of_finset
  have hcard : ∀ (k : ℕ) (S : Finset ℕ+), S.card = k →
      Function.Injective (circleAmalgamSubHom (S : Set ℕ+)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro S hSk
        by_cases hS : S.Nonempty
        · let a : ℕ+ := S.min' hS
          have ha_mem : a ∈ S := Finset.min'_mem S hS
          have hcard_erase : (S.erase a).card < k := by
            rw [Finset.card_erase_of_mem ha_mem, hSk]
            have hpos : 0 < S.card := Finset.Nonempty.card_pos hS
            omega
          have hIH : Function.Injective (circleAmalgamSubHom ((S.erase a : Finset ℕ+) : Set ℕ+)) :=
            ih (S.erase a).card hcard_erase (S.erase a) rfl
          by_contra hnot
          obtain ⟨L, hL_ge2, ms, fs, hmsS, hms_last, hms_cyc, hfs_notrot, hprod1⟩ :=
            exists_cyclic_relation_ending_at_min S hS hIH hnot
          obtain ⟨Ms, x, hMs_conn, hx_last, hx_step, hx_trans, hx_algK0⟩ :=
            build_germs_from_relation a L ms fs hfs_notrot hprod1
          obtain ⟨C⟩ := split_germs_at_min S hS L hL_ge2 ms hmsS hms_last hms_cyc Ms x
            hMs_conn hx_last hx_step hx_trans hx_algK0
          exact cycleData_contradiction hPath (hCurve UFAlg) hIH C
        · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
          exact circleAmalgamSubHom_empty_injective
  intro S
  exact hcard S.card S rfl

end

end CircleAmalgam

end MobiusLifts
