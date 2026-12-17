/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.CircleLine
public import Mathlib.GroupTheory.PushoutI

@[expose] public section

open Monoid Monoid.PushoutI Monoid.PushoutI.NormalWord Monoid.CoprodI

namespace MobiusLifts

namespace AmalgamCore

/-! ### Generic wide amalgamated free product (`Monoid.PushoutI`) engines -/

section Generic

variable {ι : Type*} {G : ι → Type*} {H : Type*} {K : Type*}
variable [∀ i, Group (G i)] [Group H] [Group K]
variable {φ : ∀ i, H →* G i}

/-- Left-multiplying a reduced word by `base φ h` preserves its `NormalWord` index list. -/
lemma exists_normalWord_base_mul_reduced (d : Transversal φ) (h : H) {w : Word G}
    (hw : Reduced φ w) :
    ∃ nw : NormalWord d,
      nw.prod = base φ h * ofCoprodI w.prod ∧
      nw.toList.map Sigma.fst = w.toList.map Sigma.fst := by
  classical
  obtain ⟨nw, hprod, hmap⟩ := hw.exists_normalWord_prod_eq d
  refine ⟨h • nw, ?_, ?_⟩
  · rw [NormalWord.prod_base_smul, hprod]
  · exact hmap

/-- Right-multiplying a reduced word by `base φ h` preserves its `NormalWord` index list. -/
lemma exists_normalWord_reduced_mul_base (d : Transversal φ) {w : Word G}
    (hw : Reduced φ w) (h : H) :
    ∃ nw : NormalWord d,
      nw.prod = ofCoprodI w.prod * base φ h ∧
      nw.toList.map Sigma.fst = w.toList.map Sigma.fst := by
  classical
  induction w using Word.consRecOn generalizing h with
  | empty =>
    refine ⟨⟨Word.empty, h, by simp⟩, ?_, rfl⟩
    simp [NormalWord.prod]
  | cons i g w hIdx hg1 ih =>
    obtain ⟨nw, hprod, hmap⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) h
    have hfst : nw.fstIdx ≠ some i := by
      rw [Word.fstIdx, ← List.head?_map, hmap, List.head?_map]
      exact hIdx
    have hg_not : g ∉ (φ i).range := hw ⟨i, g⟩ List.mem_cons_self
    refine ⟨NormalWord.cons g nw hfst hg_not, ?_, ?_⟩
    · rw [NormalWord.prod_cons, hprod, Word.prod_cons, map_mul, ofCoprodI_of, mul_assoc]
    · simp [hmap]

/-- Two reduced words equal in `PushoutI φ` up to exterior base elements must have the
exact same index sequence (hence equal length and equal factor indices). -/
lemma map_fst_eq_of_reduced_eq (hφ : ∀ i, Function.Injective (φ i))
    {w₁ w₂ : Word G} (hw₁ : Reduced φ w₁) (hw₂ : Reduced φ w₂)
    (h₀ hᵣ : H) (heq : ofCoprodI w₁.prod * base φ h₀ = base φ hᵣ * ofCoprodI w₂.prod) :
    w₁.toList.map Sigma.fst = w₂.toList.map Sigma.fst := by
  obtain ⟨d⟩ := transversal_nonempty φ hφ
  obtain ⟨n₁, hp₁, hm₁⟩ := exists_normalWord_reduced_mul_base d hw₁ h₀
  obtain ⟨n₂, hp₂, hm₂⟩ := exists_normalWord_base_mul_reduced d hᵣ hw₂
  have hneq : n₁ = n₂ := NormalWord.prod_injective (hp₁.trans (heq.trans hp₂.symm))
  rw [← hm₁, ← hm₂, hneq]

/-- Every `NormalWord`'s underlying `CoprodI.Word` is reduced. -/
lemma normalWord_toWord_reduced (d : Transversal φ) (nw : NormalWord d) :
    Reduced φ nw.toWord := by
  intro p hp hmem
  rcases hmem with ⟨h, hh⟩
  have hmem_d : p.2 ∈ d.set p.1 := nw.normalized p.1 p.2 hp
  have hne1 : p.2 ≠ 1 := nw.toWord.ne_one p hp
  have hmem_one : (1 : G p.1) ∈ d.set p.1 := d.one_mem p.1
  have huniq := (d.compl p.1).1
  have heq_pair :
      ((⟨1, (φ p.1).range.one_mem⟩ : (φ p.1).range), (⟨p.2, hmem_d⟩ : d.set p.1)) =
      ((⟨p.2, ⟨h, hh⟩⟩ : (φ p.1).range), (⟨1, hmem_one⟩ : d.set p.1)) :=
    huniq (by simp)
  have heq : p.2 = 1 := congrArg (fun x => (x.2 : G p.1)) heq_pair
  exact hne1 heq

/-- Faithfulness criterion for a homomorphism `ψ : PushoutI φ →* K`: if `ψ ∘ base` is
injective, then `ψ` is injective iff no nonempty reduced word maps into `(ψ ∘ base).range`. -/
theorem lift_injective_iff_no_reduced_base (hφ : ∀ i, Function.Injective (φ i))
    (ψ : PushoutI φ →* K) (hbase : Function.Injective (ψ.comp (base φ))) :
    Function.Injective ψ ↔
      ∀ w : Word G, Reduced φ w → w ≠ Word.empty →
        ψ (ofCoprodI w.prod) ∉ (ψ.comp (base φ)).range := by
  constructor
  · intro hinj w hw hne ⟨h, hh⟩
    have hEq : ofCoprodI w.prod = base φ h := hinj hh.symm
    have hempty := hw.eq_empty_of_mem_range hφ ⟨h, hEq.symm⟩
    exact hne hempty
  · intro hno
    classical
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨d⟩ := transversal_nonempty φ hφ
    let nw : NormalWord d := NormalWord.equiv (d := d) x
    have hnw : nw.prod = x := NormalWord.equiv.left_inv x
    have hred : Reduced φ nw.toWord := normalWord_toWord_reduced d nw
    have hmul : ψ (base φ nw.head) * ψ (ofCoprodI nw.toWord.prod) = 1 := by
      rw [← map_mul]
      have hnp : base φ nw.head * ofCoprodI nw.toWord.prod = nw.prod := rfl
      rw [hnp, hnw, hx]
    have hmem : ψ (ofCoprodI nw.toWord.prod) ∈ (ψ.comp (base φ)).range := by
      refine ⟨nw.head⁻¹, ?_⟩
      change ψ (base φ nw.head⁻¹) = ψ (ofCoprodI nw.toWord.prod)
      rw [map_inv, map_inv]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    have hempty : nw.toWord = Word.empty := by
      by_contra hne
      exact hno nw.toWord hred hne hmem
    have hxb : x = base φ nw.head := by
      rw [← hnw]
      change base φ nw.head * ofCoprodI nw.toWord.prod = base φ nw.head
      rw [hempty, Word.prod_empty, map_one, mul_one]
    rw [hxb] at hx ⊢
    have hhead : nw.head = 1 := hbase (by simpa using hx)
    rw [hhead, map_one]

/-- Helper: build a `CoprodI.Word G` from a `List (Σ i, G i)` with no adjacent equal indices
and no identity letters. -/
def wordOfList (l : List (Σ i, G i)) (hne : l.IsChain (fun a b => a.1 ≠ b.1))
    (h1 : ∀ p ∈ l, p.2 ≠ 1) : Word G :=
  ⟨l, h1, hne⟩

/-- Helper: product of `ofCoprodI (wordOfList l ...).prod` is `(l.map (fun p => of p.1 p.2)).prod`. -/
lemma ofCoprodI_wordOfList_prod (l : List (Σ i, G i))
    (hne : l.IsChain (fun a b => a.1 ≠ b.1)) (h1 : ∀ p ∈ l, p.2 ≠ 1) :
    ofCoprodI (φ := φ) (wordOfList l hne h1).prod = (l.map (fun p => of p.1 p.2)).prod := by
  induction l with
  | nil => simp [wordOfList, Word.prod]
  | cons p tl ih =>
    have h1_tl : ∀ q ∈ tl, q.2 ≠ 1 := fun q hq => h1 q (List.mem_cons_of_mem _ hq)
    have hne_tl : tl.IsChain (fun a b => a.1 ≠ b.1) := by
      cases tl with
      | nil => simp
      | cons q rest => exact (List.isChain_cons_cons.mp hne).2
    have hprod_cons : (wordOfList (p :: tl) hne h1).prod =
        CoprodI.of p.2 * (wordOfList tl hne_tl h1_tl).prod := by
      simp [wordOfList, Word.prod]
    rw [hprod_cons, map_mul, ofCoprodI_of, ih hne_tl h1_tl, List.map_cons, List.prod_cons]

/-- Full intermediate-base uniqueness for two reduced lists of letters in `PushoutI φ`:
if `(l'.map of).prod * base h₀ = base hᵣ * (l.map of).prod`, then `l'.map Sigma.fst = l.map Sigma.fst`
and there exist intermediate `ρ` telescoping every step. -/
lemma list_rotations_between (hφ : ∀ i, Function.Injective (φ i))
    (l l' : List (Σ i, G i))
    (hne : l.IsChain (fun a b => a.1 ≠ b.1)) (hne' : l'.IsChain (fun a b => a.1 ≠ b.1))
    (hred : ∀ p ∈ l, p.2 ∉ (φ p.1).range) (hred' : ∀ p ∈ l', p.2 ∉ (φ p.1).range)
    (h₀ hᵣ : H)
    (heq : (l'.map (fun p => of (φ := φ) p.1 p.2)).prod * base φ h₀ =
      base φ hᵣ * (l.map (fun p => of (φ := φ) p.1 p.2)).prod) :
    l'.map Sigma.fst = l.map Sigma.fst ∧
    ∃ (ρ : List H) (hρ : ρ.length = l.length + 1),
      ρ.head? = some hᵣ ∧ ρ.getLast? = some h₀ ∧
      ∀ (k : ℕ) (hk : k < l.length) (hk' : k < l'.length)
        (_hidx : (l'[k]'hk').1 = (l[k]'hk).1),
        of (φ := φ) (l'[k]'hk').1 (l'[k]'hk').2 * base φ (ρ[k + 1]'(by omega)) =
          base φ (ρ[k]'(by omega)) * of (φ := φ) (l[k]'hk).1 (l[k]'hk).2 := by
  have h1 : ∀ p ∈ l, p.2 ≠ 1 := fun p hp h => hred p hp (h ▸ (φ p.1).range.one_mem)
  have h1' : ∀ p ∈ l', p.2 ≠ 1 := fun p hp h => hred' p hp (h ▸ (φ p.1).range.one_mem)
  have hmap : l'.map Sigma.fst = l.map Sigma.fst := by
    have hEqW : ofCoprodI (wordOfList l' hne' h1').prod * base φ h₀ =
        base φ hᵣ * ofCoprodI (wordOfList l hne h1).prod := by
      rw [ofCoprodI_wordOfList_prod, ofCoprodI_wordOfList_prod]
      exact heq
    exact map_fst_eq_of_reduced_eq hφ (w₁ := wordOfList l' hne' h1') (w₂ := wordOfList l hne h1)
      hred' hred h₀ hᵣ hEqW
  refine ⟨hmap, ?_⟩
  induction l generalizing l' hᵣ with
  | nil =>
    cases l' with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul, mul_one] at heq
      have hh : h₀ = hᵣ := base_injective hφ heq
      refine ⟨[hᵣ], rfl, rfl, by simp [hh], fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | cons _ _ => simp at hmap
  | cons p tl ih =>
    cases l' with
    | nil => simp at hmap
    | cons p' tl' =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨hp_idx, hmap_tl⟩
      rcases p with ⟨i, g⟩
      rcases p' with ⟨i', g'⟩
      dsimp only at hp_idx
      subst i'
      have hne_tl : tl.IsChain (fun a b => a.1 ≠ b.1) := by
        cases tl with | nil => simp | cons _ _ => exact (List.isChain_cons_cons.mp hne).2
      have hne_tl' : tl'.IsChain (fun a b => a.1 ≠ b.1) := by
        cases tl' with | nil => simp | cons _ _ => exact (List.isChain_cons_cons.mp hne').2
      have hred_tl : ∀ q ∈ tl, q.2 ∉ (φ q.1).range := fun q hq => hred q (List.mem_cons_of_mem _ hq)
      have hred_tl' : ∀ q ∈ tl', q.2 ∉ (φ q.1).range := fun q hq => hred' q (List.mem_cons_of_mem _ hq)
      have h1_tl : ∀ q ∈ tl, q.2 ≠ 1 := fun q hq => h1 q (List.mem_cons_of_mem _ hq)
      have h1_tl' : ∀ q ∈ tl', q.2 ≠ 1 := fun q hq => h1' q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.prod_cons] at heq
      let mid : G i := g⁻¹ * φ i hᵣ⁻¹ * g'
      have hmid_eq : of (φ := φ) i mid * (tl'.map (fun q => of q.1 q.2)).prod * base φ h₀ =
          (tl.map (fun q => of q.1 q.2)).prod := by
        have hstep : of (φ := φ) i mid = (of i g)⁻¹ * (base φ hᵣ)⁻¹ * of i g' := by
          simp only [mid, map_mul, map_inv, of_apply_eq_base]
        rw [hstep]
        calc (of i g)⁻¹ * (base φ hᵣ)⁻¹ * of i g' *
              (tl'.map (fun q => of q.1 q.2)).prod * base φ h₀
            = (of i g)⁻¹ * (base φ hᵣ)⁻¹ *
                (of i g' * (tl'.map (fun q => of q.1 q.2)).prod * base φ h₀) := by group
          _ = (of i g)⁻¹ * (base φ hᵣ)⁻¹ *
                (base φ hᵣ * (of i g * (tl.map (fun q => of q.1 q.2)).prod)) := by rw [heq]
          _ = (tl.map (fun q => of q.1 q.2)).prod := by group
      have hmid_mem : mid ∈ (φ i).range := by
        by_contra hmid_not
        have hne_mid : (⟨i, mid⟩ :: tl').IsChain (fun a b => a.1 ≠ b.1) := by
          cases tl' with
          | nil => simp
          | cons q rest =>
            rw [List.isChain_cons_cons]
            exact ⟨(List.isChain_cons_cons.mp hne').1, (List.isChain_cons_cons.mp hne').2⟩
        have h1_mid : ∀ q ∈ (⟨i, mid⟩ :: tl'), q.2 ≠ 1 := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · intro h0; dsimp only at h0; exact hmid_not (h0 ▸ (φ i).range.one_mem)
          · exact h1_tl' q hq'
        have hred_mid : Reduced φ (wordOfList (⟨i, mid⟩ :: tl') hne_mid h1_mid) := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hmid_not
          · exact hred_tl' q hq'
        have hEqW : ofCoprodI (wordOfList (⟨i, mid⟩ :: tl') hne_mid h1_mid).prod * base φ h₀ =
            base φ 1 * ofCoprodI (wordOfList tl hne_tl h1_tl).prod := by
          rw [ofCoprodI_wordOfList_prod, ofCoprodI_wordOfList_prod, map_one, one_mul,
            List.map_cons, List.prod_cons, mul_assoc]
          simpa [mul_assoc] using hmid_eq
        have hlen := congrArg List.length
          (map_fst_eq_of_reduced_eq hφ (w₁ := wordOfList (⟨i, mid⟩ :: tl') hne_mid h1_mid)
            (w₂ := wordOfList tl hne_tl h1_tl) hred_mid hred_tl h₀ 1 hEqW)
        have hlen_tl := congrArg List.length hmap_tl
        simp only [wordOfList, List.length_map, List.length_cons] at hlen hlen_tl
        omega
      rcases hmid_mem with ⟨hmid, hhmid⟩
      have hstep_g : of (φ := φ) i g' * base φ hmid⁻¹ = base φ hᵣ * of i g := by
        have h1' : g' = φ i hᵣ * g * φ i hmid := by
          have : φ i hmid = g⁻¹ * (φ i hᵣ)⁻¹ * g' := by simpa [mid, map_inv] using hhmid
          calc g' = φ i hᵣ * g * (g⁻¹ * (φ i hᵣ)⁻¹ * g') := by group
            _ = φ i hᵣ * g * φ i hmid := by rw [← this]
        rw [h1', map_mul, map_mul, of_apply_eq_base, of_apply_eq_base, map_inv]
        group
      have htl_eq : (tl'.map (fun q => of (φ := φ) q.1 q.2)).prod * base φ h₀ =
          base φ hmid⁻¹ * (tl.map (fun q => of (φ := φ) q.1 q.2)).prod := by
        have h1' : of (φ := φ) i mid = base φ hmid := by
          rw [← hhmid, of_apply_eq_base]
        rw [h1'] at hmid_eq
        calc (tl'.map (fun q => of q.1 q.2)).prod * base φ h₀
            = (base φ hmid)⁻¹ * (base φ hmid * (tl'.map (fun q => of q.1 q.2)).prod * base φ h₀) := by group
          _ = (base φ hmid)⁻¹ * (tl.map (fun q => of q.1 q.2)).prod := by rw [hmid_eq]
          _ = base φ hmid⁻¹ * (tl.map (fun q => of q.1 q.2)).prod := by rw [map_inv]
      obtain ⟨ρ_tl, hρ_len, hρ_head, hρ_last, hρ_step⟩ :=
        ih tl' hne_tl hne_tl' hred_tl hred_tl' hmid⁻¹ htl_eq h1_tl h1_tl' hmap_tl
      refine ⟨hᵣ :: ρ_tl, by simp [hρ_len], rfl, ?_, ?_⟩
      · have hne_ρ : ρ_tl ≠ [] := by intro h; simp [h] at hρ_len
        rw [List.getLast?_cons_of_ne_nil hne_ρ]
        exact hρ_last
      · intro k hk hk' hidx
        simp only [List.length_cons] at hk hk'
        cases k with
        | zero =>
          have hρ0 : (hᵣ :: ρ_tl)[0]'(by simp) = hᵣ := rfl
          have hρ1 : (hᵣ :: ρ_tl)[1]'(by simp; omega) = hmid⁻¹ := by
            cases ρ_tl with
            | nil => simp at hρ_len
            | cons r0 rs =>
              simp only [List.head?_cons, Option.some.injEq] at hρ_head
              simp [hρ_head]
          simpa [hρ0, hρ1] using hstep_g
        | succ k =>
          exact hρ_step k (by omega) (by omega) hidx

/-- Existence of a cyclically reduced conjugate for any nontrivial element of `ker ψ`
when every factor `of i` and `base` act faithfully through `ψ`. -/
theorem exists_cyclically_reduced_of_not_injective
    (hφ : ∀ i, Function.Injective (φ i))
    (ψ : PushoutI φ →* K)
    (hof : ∀ i, Function.Injective (ψ.comp (of (φ := φ) i)))
    (hbase : Function.Injective (ψ.comp (base φ)))
    (hnot : ¬ Function.Injective ψ) :
    ∃ (l : List (Σ i, G i)) (h : H),
      2 ≤ l.length ∧
      l.IsChain (fun a b => a.1 ≠ b.1) ∧
      (∀ p ∈ l, p.2 ∉ (φ p.1).range) ∧
      (∀ (hl : l ≠ []), (l.head hl).1 ≠ (l.getLast hl).1) ∧
      ψ (base φ h * (l.map (fun p => of (φ := φ) p.1 p.2)).prod) = 1 := by
  classical
  obtain ⟨d⟩ := transversal_nonempty φ hφ
  have hex : ∃ n : ℕ, ∃ x : PushoutI φ, x ≠ 1 ∧ ψ x = 1 ∧
      (NormalWord.equiv (d := d) x).toWord.toList.length = n := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [injective_iff_map_eq_one]
    intro x hx
    by_contra hx1
    exact hall _ x hx1 hx rfl
  let nMin := Nat.find hex
  obtain ⟨x, hx1, hψx, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ y : PushoutI φ, y ≠ 1 → ψ y = 1 →
      nMin ≤ (NormalWord.equiv (d := d) y).toWord.toList.length := fun y hy1 hψy =>
    Nat.find_min' hex ⟨y, hy1, hψy, rfl⟩
  let nw : NormalWord d := NormalWord.equiv x
  have hnw : nw.prod = x := NormalWord.equiv.left_inv x
  have hred : Reduced φ nw.toWord := normalWord_toWord_reduced d nw
  let l : List (Σ i, G i) := nw.toWord.toList
  have hl_len : l.length = nMin := hlen
  have hge2 : 2 ≤ l.length := by
    by_contra hlt
    match hl0 : l.length with
    | 0 =>
      have hempty : nw.toWord = Word.empty := by
        apply CoprodI.Word.ext
        exact List.eq_nil_of_length_eq_zero hl0
      have hxb : x = base φ nw.head := by
        rw [← hnw]
        change base φ nw.head * ofCoprodI nw.toWord.prod = base φ nw.head
        rw [hempty, Word.prod_empty, map_one, mul_one]
      rw [hxb] at hx1 hψx
      have hh1 : nw.head = 1 := hbase (by simpa using hψx)
      exact hx1 (by rw [hh1, map_one])
    | 1 =>
      rcases List.length_eq_one_iff.mp hl0 with ⟨⟨i, g⟩, hl_eq⟩
      have hprod : nw.toWord.prod = CoprodI.of g := by
        change (l.map (fun p => CoprodI.of p.2)).prod = CoprodI.of g
        rw [hl_eq]; simp
      have hxo : x = of (φ := φ) i (φ i nw.head * g) := by
        rw [← hnw]
        change base φ nw.head * ofCoprodI nw.toWord.prod = of i (φ i nw.head * g)
        rw [hprod, ofCoprodI_of, map_mul, of_apply_eq_base]
      rw [hxo] at hx1 hψx
      have hg1 : φ i nw.head * g = 1 := hof i (by simpa using hψx)
      exact hx1 (by rw [hg1, map_one])
    | n + 2 => omega
  -- Check head index ≠ last index by minimality of `nMin`!
  have hcyc : ∀ (hl : l ≠ []), (l.head hl).1 ≠ (l.getLast hl).1 := by
    intro hl hsame
    cases hl_cons : l with
    | nil => exact hl hl_cons
    | cons p0 rest =>
      have hrest_ne : rest ≠ [] := by
        intro hnil; rw [hl_cons, hnil] at hge2; simp at hge2
      let plast := rest.getLast hrest_ne
      let mid := rest.dropLast
      have hrest_eq : rest = mid ++ [plast] := (List.dropLast_append_getLast hrest_ne).symm
      have hl_split : l = p0 :: (mid ++ [plast]) := by rw [hl_cons, hrest_eq]
      have hhead_eq : l.head hl = p0 := by simp [hl_cons]
      have hlast_eq : l.getLast hl = plast := by
        simp [hl_cons, List.getLast_cons hrest_ne, plast]
      rw [hhead_eq, hlast_eq] at hsame
      rcases p0 with ⟨i, g0⟩
      rcases plast with ⟨i', gl⟩
      dsimp only at hsame
      subst hsame
      -- `x = base nw.head * of i g0 * midProd * of i gl`.
      -- Conjugate `x` by `of i gl`: `y := of i gl * x * (of i gl)⁻¹ = of i (gl * φ i nw.head * g0) * midProd`.
      let c : PushoutI φ := of i gl
      let y : PushoutI φ := c * x * c⁻¹
      have hy1 : y ≠ 1 := by
        intro h
        have hc1 : c * x * c⁻¹ = 1 := h
        have : x = 1 := by
          calc x = c⁻¹ * (c * x * c⁻¹) * c := by group
            _ = c⁻¹ * 1 * c := by rw [hc1]
            _ = 1 := by group
        exact hx1 this
      have hψy : ψ y = 1 := by
        simp only [y, map_mul, map_inv, hψx, mul_one, mul_inv_cancel]
      have hof_l : ofCoprodI (φ := φ) nw.toWord.prod =
          (l.map (fun p => of (φ := φ) p.1 p.2)).prod :=
        ofCoprodI_wordOfList_prod (φ := φ) l nw.toWord.chain_ne nw.toWord.ne_one
      have hy_eq : y = of (φ := φ) i (gl * φ i nw.head * g0) *
          (mid.map (fun p => of (φ := φ) p.1 p.2)).prod := by
        have hx_split : x = base φ nw.head * of i g0 * (mid.map (fun p => of p.1 p.2)).prod * c := by
          rw [← hnw, show nw.prod = base φ nw.head * ofCoprodI nw.toWord.prod from rfl,
            hof_l, hl_split]
          simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons,
            List.prod_append, List.prod_nil, mul_one, c]
          group
        rw [show y = c * x * c⁻¹ from rfl, hx_split]
        have hc_mul : c * (base φ nw.head * of i g0) = of i (gl * φ i nw.head * g0) := by
          simp only [c, map_mul, of_apply_eq_base, mul_assoc]
        calc c * (base φ nw.head * of i g0 * (mid.map (fun p => of p.1 p.2)).prod * c) * c⁻¹
            = (c * (base φ nw.head * of i g0)) * (mid.map (fun p => of p.1 p.2)).prod := by group
          _ = of i (gl * φ i nw.head * g0) * (mid.map (fun p => of p.1 p.2)).prod := by rw [hc_mul]
      have hmid_chain : mid.IsChain (fun a b => a.1 ≠ b.1) := by
        have hc1 := nw.toWord.chain_ne
        change l.IsChain (fun a b => a.1 ≠ b.1) at hc1
        rw [hl_split] at hc1
        have hc2 : (mid ++ [(⟨i, gl⟩ : Σ j, G j)]).IsChain (fun a b => a.1 ≠ b.1) := by
          cases hmid_eq : mid ++ [(⟨i, gl⟩ : Σ j, G j)] with
          | nil => simp
          | cons _ _ => rw [hmid_eq] at hc1; exact (List.isChain_cons_cons.mp hc1).2
        exact List.IsChain.left_of_append hc2
      have hmid_ne1 : ∀ p ∈ mid, p.2 ≠ 1 := fun p hp =>
        nw.toWord.ne_one p (by change p ∈ l; rw [hl_split]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hp))
      have hmid_red : Reduced φ (wordOfList mid hmid_chain hmid_ne1) := fun p hp =>
        hred p (by change p ∈ l; rw [hl_split]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hp))
      have hlen_lt : (NormalWord.equiv (d := d) y).toWord.toList.length < nMin := by
        by_cases hcomb : gl * φ i nw.head * g0 ∈ (φ i).range
        · rcases hcomb with ⟨h0, hh0⟩
          have hy_b : y = base φ h0 * ofCoprodI (wordOfList mid hmid_chain hmid_ne1).prod := by
            rw [hy_eq, ← hh0, of_apply_eq_base, ofCoprodI_wordOfList_prod]
          obtain ⟨ny, hny_p, hny_m⟩ := exists_normalWord_base_mul_reduced d h0 hmid_red
          have hny_eq : NormalWord.equiv (d := d) y = ny := NormalWord.prod_injective (by
            have hinv : (NormalWord.equiv (d := d) y).prod = y := NormalWord.equiv.left_inv y
            rw [hinv, hy_b, hny_p])
          rw [hny_eq]
          have hlen_ny := congrArg List.length hny_m
          simp only [wordOfList, List.length_map] at hlen_ny
          have hl_mid : l.length = mid.length + 2 := by rw [hl_split]; simp
          change ny.toWord.toList.length < nMin
          rw [← hl_len, hl_mid]
          omega
        · have hcomb_chain : (⟨i, gl * φ i nw.head * g0⟩ :: mid).IsChain (fun a b => a.1 ≠ b.1) := by
            cases hmc : mid with
            | nil => simp
            | cons q qs =>
              have hc1 := nw.toWord.chain_ne
              change l.IsChain (fun a b => a.1 ≠ b.1) at hc1
              rw [hl_split, hmc, List.cons_append] at hc1
              rw [List.isChain_cons_cons]
              exact ⟨(List.isChain_cons_cons.mp hc1).1, by rw [← hmc]; exact hmid_chain⟩
          have hcomb_ne1 : ∀ p ∈ (⟨i, gl * φ i nw.head * g0⟩ :: mid), p.2 ≠ 1 := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · intro h0; dsimp only at h0; exact hcomb (h0 ▸ (φ i).range.one_mem)
            · exact hmid_ne1 p hp'
          have hcomb_red : Reduced φ (wordOfList (⟨i, gl * φ i nw.head * g0⟩ :: mid) hcomb_chain hcomb_ne1) := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hcomb
            · exact hmid_red p hp'
          have hy_w : y = ofCoprodI (wordOfList (⟨i, gl * φ i nw.head * g0⟩ :: mid) hcomb_chain hcomb_ne1).prod := by
            rw [hy_eq, ofCoprodI_wordOfList_prod, List.map_cons, List.prod_cons]
          obtain ⟨ny, hny_p, hny_m⟩ := hcomb_red.exists_normalWord_prod_eq d
          have hny_eq : NormalWord.equiv (d := d) y = ny := NormalWord.prod_injective (by
            have hinv : (NormalWord.equiv (d := d) y).prod = y := NormalWord.equiv.left_inv y
            rw [hinv, hy_w, hny_p])
          rw [hny_eq]
          have hlen_ny := congrArg List.length hny_m
          simp only [wordOfList, List.length_map, List.length_cons] at hlen_ny
          have hl_mid : l.length = mid.length + 2 := by rw [hl_split]; simp
          change ny.toWord.toList.length < nMin
          rw [← hl_len, hl_mid]
          omega
      have hge := hmin y hy1 hψy
      omega
  have hof_l : ofCoprodI (φ := φ) nw.toWord.prod =
      (l.map (fun p => of (φ := φ) p.1 p.2)).prod :=
    ofCoprodI_wordOfList_prod l nw.toWord.chain_ne nw.toWord.ne_one
  refine ⟨l, nw.head, hge2, nw.toWord.chain_ne, hred, hcyc, ?_⟩
  rw [← hof_l]
  change ψ nw.prod = 1
  rw [hnw, hψx]

end Generic

/-! ### Specialization to `circleAmalgam` and `circleAmalgamSub` (`C03`, `C04a`, `C22`) -/

lemma rotationHom_injective : Function.Injective DiffOmegaPosCircle.rotationHom := by
  intro ρ₁ ρ₂ h
  have h1 := congrArg (fun g : DiffOmegaPosCircle => g 1) h
  simpa [DiffOmegaPosCircle.rotationHom] using h1

lemma rotationToLiftGroup_injective (m : ℕ+) : Function.Injective (rotationToLiftGroup m) := by
  intro ρ₁ ρ₂ h
  exact rotationHom_injective (congrArg Subtype.val h)

lemma mem_rotationToLiftGroup_range_iff (m : ℕ+) (g : liftGroup m) :
    g ∈ (rotationToLiftGroup m).range ↔ (g : DiffOmegaPosCircle) ∈ DiffOmegaPosCircle.rotationGroup := by
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ⟨ρ, rfl⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ, Subtype.ext hρ⟩

/-- C03 proved: `circleAmalgamHom` is injective iff no nonempty right-to-left reduced word
acts as a rotation. -/
theorem theorem_1_1_reduced_word_equiv_proved :
    Function.Injective circleAmalgamHom ↔
      ∀ (r : ℕ), 0 < r →
        ∀ (ms : Fin r → ℕ+) (fs : ∀ j : Fin r, liftGroup (ms j)),
          (∀ (j : Fin r) (hj : j.1 + 1 < r), ms j ≠ ms ⟨j.1 + 1, hj⟩) →
          (∀ j : Fin r, (fs j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup) →
          (List.ofFn (fun j : Fin r => (fs j : DiffOmegaPosCircle))).reverse.prod ∉
            DiffOmegaPosCircle.rotationGroup := by
  have hbase : Function.Injective (circleAmalgamHom.comp (base rotationToLiftGroup)) := by
    convert rotationHom_injective using 1
    ext ρ v; rfl
  rw [lift_injective_iff_no_reduced_base rotationToLiftGroup_injective circleAmalgamHom hbase]
  have hrange : (circleAmalgamHom.comp (base rotationToLiftGroup)).range =
      DiffOmegaPosCircle.rotationGroup := by
    ext g
    simp [circleAmalgamHom, DiffOmegaPosCircle.rotationGroup]
  rw [hrange]
  constructor
  · intro hno r hr ms fs hne hnotrot
    let l : List (Σ m : ℕ+, liftGroup m) :=
      (List.ofFn (fun j : Fin r => (⟨ms j, fs j⟩ : Σ m : ℕ+, liftGroup m))).reverse
    have hl_len : l.length = r := by simp [l]
    have hl_chain : l.IsChain (fun a b => a.1 ≠ b.1) := by
      rw [List.isChain_iff_getElem]
      intro k hk
      have hk1 : k + 1 < r := by simpa [hl_len] using hk
      have hrev1 : (l[k]'(by omega)).1 = ms ⟨r - 1 - k, by omega⟩ := by simp [l]
      have hrev2 : (l[k + 1]'(by omega)).1 = ms ⟨r - 1 - (k + 1), by omega⟩ := by simp [l]
      rw [hrev1, hrev2]
      have hneq := hne ⟨r - 1 - (k + 1), by omega⟩ (by dsimp; omega)
      have hidx : (⟨r - 1 - (k + 1) + 1, by omega⟩ : Fin r) = ⟨r - 1 - k, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx] at hneq
      exact hneq.symm
    have hl_red : ∀ p ∈ l, p.2 ∉ (rotationToLiftGroup p.1).range := by
      intro p hp
      simp only [l, List.mem_reverse, List.mem_ofFn] at hp
      rcases hp with ⟨j, rfl⟩
      rw [mem_rotationToLiftGroup_range_iff]
      exact hnotrot j
    have hl_ne1 : ∀ p ∈ l, p.2 ≠ 1 := fun p hp h0 =>
      hl_red p hp (h0 ▸ (rotationToLiftGroup p.1).range.one_mem)
    have hw_ne : wordOfList l hl_chain hl_ne1 ≠ Word.empty := by
      intro heq
      have := congrArg (fun w : Word (fun m => liftGroup m) => w.toList.length) heq
      simp only [wordOfList, Word.empty, hl_len, List.length_nil] at this
      omega
    have hprod : circleAmalgamHom (ofCoprodI (wordOfList l hl_chain hl_ne1).prod) =
        (List.ofFn (fun j : Fin r => (fs j : DiffOmegaPosCircle))).reverse.prod := by
      rw [ofCoprodI_wordOfList_prod, map_list_prod]
      congr 1
      simp only [l, List.map_reverse, List.map_ofFn, Function.comp_def, circleAmalgamHom,
        Monoid.PushoutI.lift_of, Subgroup.coe_subtype]
    rw [← hprod]
    exact hno (wordOfList l hl_chain hl_ne1) hl_red hw_ne
  · intro hno w hred hne
    let l := w.toList
    have hl_pos : 0 < l.length := by
      by_contra h0
      have hl0 : l.length = 0 := by omega
      apply hne
      apply CoprodI.Word.ext
      exact List.eq_nil_of_length_eq_zero hl0
    let r := l.length
    let ms : Fin r → ℕ+ := fun j => (l[r - 1 - j.1]'(by omega)).1
    let fs : ∀ j : Fin r, liftGroup (ms j) := fun j => (l[r - 1 - j.1]'(by omega)).2
    have hms_ne : ∀ (j : Fin r) (hj : j.1 + 1 < r), ms j ≠ ms ⟨j.1 + 1, hj⟩ := by
      intro j hj
      have hlt : r - 1 - (j.1 + 1) + 1 < w.toList.length := by change r - 1 - (j.1 + 1) + 1 < r; omega
      have hc := List.isChain_iff_getElem.mp w.chain_ne (r - 1 - (j.1 + 1)) hlt
      have hidx : r - 1 - (j.1 + 1) + 1 = r - 1 - j.1 := by omega
      simp only [ms, l]
      have hget : (w.toList[r - 1 - (j.1 + 1) + 1]'hlt).1 = (w.toList[r - 1 - j.1]'(by omega)).1 := by
        have h' : w.toList[r - 1 - (j.1 + 1) + 1]'hlt = w.toList[r - 1 - j.1]'(by omega) := by
          congr 1
        rw [h']
      rw [hget] at hc
      exact hc.symm
    have hfs_not : ∀ j : Fin r, (fs j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup := by
      intro j
      rw [← mem_rotationToLiftGroup_range_iff]
      exact hred _ (List.getElem_mem _)
    have hprod : circleAmalgamHom (ofCoprodI w.prod) =
        (List.ofFn (fun j : Fin r => (fs j : DiffOmegaPosCircle))).reverse.prod := by
      have h1 := ofCoprodI_wordOfList_prod (φ := rotationToLiftGroup) l w.chain_ne w.ne_one
      have hw_eq : w = wordOfList l w.chain_ne w.ne_one := rfl
      rw [hw_eq, h1, map_list_prod]
      congr 1
      apply List.ext_getElem
      · simp [r]
      · intro k hk1 hk2
        have hk_lt : k < r := by simpa [r] using hk1
        simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn,
          List.length_ofFn, circleAmalgamHom, Monoid.PushoutI.lift_of, Subgroup.coe_subtype, fs]
        have hidx : r - 1 - (r - 1 - k) = k := by omega
        have hget : l[k]'(by omega) = l[r - 1 - (r - 1 - k)]'(by omega) := by congr 1; omega
        exact congrArg (fun p : (Σ m : ℕ+, liftGroup m) => (p.2 : DiffOmegaPosCircle)) hget
    rw [hprod]
    exact hno r hl_pos ms fs hms_ne hfs_not

/-- Restriction of circle amalgam injectivity to any subset `S ⊆ ℕ+` of levels. -/
theorem circleAmalgamSubHom_injective_of_subset {S T : Set ℕ+} (hST : S ⊆ T)
    (hT : Function.Injective (circleAmalgamSubHom T)) :
    Function.Injective (circleAmalgamSubHom S) := by
  let incl : circleAmalgamSub S →* circleAmalgamSub T :=
    Monoid.PushoutI.lift
      (fun m : S => Monoid.PushoutI.of (φ := fun n : T => rotationToLiftGroup n.1) ⟨m.1, hST m.2⟩)
      (Monoid.PushoutI.base (fun n : T => rotationToLiftGroup n.1))
      (fun m => by
        ext ρ
        exact Monoid.PushoutI.of_apply_eq_base (fun n : T => rotationToLiftGroup n.1) ⟨m.1, hST m.2⟩ ρ)
  have hcomp : (circleAmalgamSubHom T).comp incl = circleAmalgamSubHom S := by
    apply Monoid.PushoutI.hom_ext
    · intro m
      ext g v
      simp [incl, circleAmalgamSubHom]
    · ext ρ v
      simp [incl, circleAmalgamSubHom]
  have hincl : Function.Injective incl := by
    have hbase : Function.Injective (incl.comp (base (fun m : S => rotationToLiftGroup m.1))) := by
      have heq : incl.comp (base (fun m : S => rotationToLiftGroup m.1)) =
          base (fun n : T => rotationToLiftGroup n.1) := by
        ext ρ; simp [incl]
      rw [heq]
      exact base_injective (fun n : T => rotationToLiftGroup_injective n.1)
    rw [lift_injective_iff_no_reduced_base (fun m : S => rotationToLiftGroup_injective m.1) incl hbase]
    intro w hred hne hmem
    let lT : List (Σ n : T, liftGroup n.1) :=
      w.toList.map (fun p => ⟨⟨p.1.1, hST p.1.2⟩, p.2⟩)
    have hlT_chain : lT.IsChain (fun a b => a.1 ≠ b.1) := by
      rw [List.isChain_iff_getElem]
      intro k hk
      have hc := List.isChain_iff_getElem.mp w.chain_ne k (by simpa [lT] using hk)
      intro heq
      apply hc
      apply Subtype.ext
      have hkw : k + 1 < w.toList.length := by simpa [lT] using hk
      have h1 : (lT[k]'(by omega)).1.1 = (w.toList[k]'(by omega)).1.1 := by simp [lT]
      have h2 : (lT[k + 1]'hk).1.1 = (w.toList[k + 1]'hkw).1.1 := by simp [lT]
      rw [← h1, ← h2]
      exact congrArg Subtype.val heq
    have hlT_ne1 : ∀ p ∈ lT, p.2 ≠ 1 := by
      intro p hp
      simp only [lT, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact w.ne_one q hq
    have hlT_red : Reduced (fun n : T => rotationToLiftGroup n.1) (wordOfList lT hlT_chain hlT_ne1) := by
      intro p hp
      simp only [wordOfList, lT, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact hred q hq
    have hincl_w : incl (ofCoprodI w.prod) = ofCoprodI (wordOfList lT hlT_chain hlT_ne1).prod := by
      have h1 := ofCoprodI_wordOfList_prod (φ := fun m : S => rotationToLiftGroup m.1)
        w.toList w.chain_ne w.ne_one
      have h2 := ofCoprodI_wordOfList_prod (φ := fun n : T => rotationToLiftGroup n.1)
        lT hlT_chain hlT_ne1
      rw [show w = wordOfList w.toList w.chain_ne w.ne_one from rfl, h1, h2, map_list_prod]
      congr 1
      simp [lT, incl]
    rcases hmem with ⟨ρ, hρ⟩
    have hρ' : ofCoprodI (wordOfList lT hlT_chain hlT_ne1).prod ∈
        (base (fun n : T => rotationToLiftGroup n.1)).range := by
      refine ⟨ρ, ?_⟩
      rw [← hincl_w, ← hρ]
      simp [incl]
    have hempty := hlT_red.eq_empty_of_mem_range (fun n : T => rotationToLiftGroup_injective n.1) hρ'
    have hlen0 : lT.length = 0 := by
      have := congrArg (fun ww : Word (fun n : T => liftGroup n.1) => ww.toList.length) hempty
      simpa [wordOfList, Word.empty] using this
    apply hne
    apply CoprodI.Word.ext
    exact List.eq_nil_of_length_eq_zero (by simpa [lT] using hlen0)
  rw [← hcomp]
  exact hT.comp hincl

/-- Restriction from the full circle amalgam to any subset `S ⊆ ℕ+`. -/
theorem circleAmalgamSubHom_injective_of_full (hCircle : Function.Injective circleAmalgamHom)
    (S : Set ℕ+) :
    Function.Injective (circleAmalgamSubHom S) := by
  let toUniv : circleAmalgam →* circleAmalgamSub Set.univ :=
    Monoid.PushoutI.lift
      (fun m => Monoid.PushoutI.of (φ := fun n : (Set.univ : Set ℕ+) => rotationToLiftGroup n.1) ⟨m, trivial⟩)
      (Monoid.PushoutI.base (fun n : (Set.univ : Set ℕ+) => rotationToLiftGroup n.1))
      (fun m => by
        ext ρ
        exact Monoid.PushoutI.of_apply_eq_base
          (fun n : (Set.univ : Set ℕ+) => rotationToLiftGroup n.1) ⟨m, trivial⟩ ρ)
  let fromUniv : circleAmalgamSub Set.univ →* circleAmalgam :=
    Monoid.PushoutI.lift
      (fun m => Monoid.PushoutI.of (φ := rotationToLiftGroup) m.1)
      (Monoid.PushoutI.base rotationToLiftGroup)
      (fun m => by
        ext ρ
        exact Monoid.PushoutI.of_apply_eq_base rotationToLiftGroup m.1 ρ)
  have hleft : fromUniv.comp toUniv = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext
    · intro m; ext g; simp [toUniv, fromUniv]
    · ext ρ; simp [toUniv, fromUniv]
  have hright : toUniv.comp fromUniv = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext
    · intro m; ext g; simp [toUniv, fromUniv]
    · ext ρ; simp [toUniv, fromUniv]
  have hcomp : (circleAmalgamSubHom Set.univ).comp toUniv = circleAmalgamHom := by
    apply Monoid.PushoutI.hom_ext
    · intro m; ext g v; simp [toUniv, circleAmalgamSubHom, circleAmalgamHom]
    · ext ρ v; simp [toUniv, circleAmalgamSubHom, circleAmalgamHom]
  have hUniv : Function.Injective (circleAmalgamSubHom Set.univ) := by
    intro a b hab
    have h1 : fromUniv a = fromUniv b := by
      apply hCircle
      rw [← hcomp]
      change circleAmalgamSubHom Set.univ (toUniv (fromUniv a)) =
        circleAmalgamSubHom Set.univ (toUniv (fromUniv b))
      have ha : toUniv (fromUniv a) = a := DFunLike.congr_fun hright a
      have hb : toUniv (fromUniv b) = b := DFunLike.congr_fun hright b
      rw [ha, hb]
      exact hab
    have ha : toUniv (fromUniv a) = a := DFunLike.congr_fun hright a
    have hb : toUniv (fromUniv b) = b := DFunLike.congr_fun hright b
    rw [← ha, ← hb, h1]
  exact circleAmalgamSubHom_injective_of_subset (Set.subset_univ S) hUniv

/-- Finite support reduction: if `circleAmalgamSubHom (S : Set ℕ+)` is injective for every
finite `S : Finset ℕ+`, then the full `circleAmalgamHom` is injective. -/
theorem circleAmalgamHom_injective_of_finset
    (hfin : ∀ S : Finset ℕ+, Function.Injective (circleAmalgamSubHom (S : Set ℕ+))) :
    Function.Injective circleAmalgamHom := by
  rw [theorem_1_1_reduced_word_equiv_proved]
  intro r hr ms fs hne hnotrot hmem
  let S : Finset ℕ+ := Finset.univ.image ms
  have hS := hfin S
  let l : List (Σ m : (S : Set ℕ+), liftGroup m.1) :=
    (List.ofFn (fun j : Fin r =>
      (⟨⟨ms j, Finset.mem_image_of_mem ms (Finset.mem_univ j)⟩, fs j⟩ :
        Σ m : (S : Set ℕ+), liftGroup m.1))).reverse
  have hl_len : l.length = r := by simp [l]
  have hl_chain : l.IsChain (fun a b => a.1 ≠ b.1) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk1 : k + 1 < r := by simpa [hl_len] using hk
    have hneq := hne ⟨r - 1 - (k + 1), by omega⟩ (by dsimp; omega)
    have hidx : (⟨r - 1 - (k + 1) + 1, by omega⟩ : Fin r) = ⟨r - 1 - k, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx] at hneq
    intro heq
    apply hneq.symm
    have h1 : (l[k]'(by omega)).1.1 = ms ⟨r - 1 - k, by omega⟩ := by simp [l]
    have h2 : (l[k + 1]'hk).1.1 = ms ⟨r - 1 - (k + 1), by omega⟩ := by simp [l]
    rw [← h1, ← h2]
    exact congrArg Subtype.val heq
  have hl_red : ∀ p ∈ l, p.2 ∉ (rotationToLiftGroup p.1.1).range := by
    intro p hp
    simp only [l, List.mem_reverse, List.mem_ofFn] at hp
    rcases hp with ⟨j, rfl⟩
    rw [mem_rotationToLiftGroup_range_iff]
    exact hnotrot j
  have hl_ne1 : ∀ p ∈ l, p.2 ≠ 1 := fun p hp h0 =>
    hl_red p hp (h0 ▸ (rotationToLiftGroup p.1.1).range.one_mem)
  have hbase : Function.Injective ((circleAmalgamSubHom (S : Set ℕ+)).comp
      (base (fun m : (S : Set ℕ+) => rotationToLiftGroup m.1))) := by
    convert rotationHom_injective using 1
    ext ρ v; rfl
  have hno := (lift_injective_iff_no_reduced_base
    (fun m : (S : Set ℕ+) => rotationToLiftGroup_injective m.1)
    (circleAmalgamSubHom (S : Set ℕ+)) hbase).mp hS
  have hw_ne : wordOfList l hl_chain hl_ne1 ≠ Word.empty := by
    intro heq
    have := congrArg (fun w : Word (fun m : (S : Set ℕ+) => liftGroup m.1) => w.toList.length) heq
    simp only [wordOfList, Word.empty, hl_len, List.length_nil] at this
    omega
  have hprod : circleAmalgamSubHom (S : Set ℕ+) (ofCoprodI (wordOfList l hl_chain hl_ne1).prod) =
      (List.ofFn (fun j : Fin r => (fs j : DiffOmegaPosCircle))).reverse.prod := by
    rw [ofCoprodI_wordOfList_prod, map_list_prod]
    congr 1
    simp only [l, List.map_reverse, List.map_ofFn, Function.comp_def, circleAmalgamSubHom,
      Monoid.PushoutI.lift_of, Subgroup.coe_subtype]
  apply hno (wordOfList l hl_chain hl_ne1) hl_red hw_ne
  rcases hmem with ⟨ρ, hρ⟩
  refine ⟨ρ, ?_⟩
  rw [hprod]
  exact hρ

/-- C04a proved (Tsuboi Q8.6 conditional on circle injectivity). -/
theorem corollary_tsuboi_q86_of_circle_proved (hCircle : Function.Injective circleAmalgamHom)
    (m₁ m₂ : ℕ+) (_hne : m₁ ≠ m₂) :
    Function.Injective (circleAmalgamSubHom ({m₁, m₂} : Set ℕ+)) :=
  circleAmalgamSubHom_injective_of_full hCircle {m₁, m₂}

/-- C22 proved: full uniqueness of right-to-left reduced expressions in `⟨G_m⟩`
(equal lengths, equal level sequences, and intermediate rotations) on any subset `S ⊆ ℕ+`
where `circleAmalgamSubHom S` is injective. -/
theorem unique_reduced_word_of_sub_injective {S : Set ℕ+}
    (hS : Function.Injective (circleAmalgamSubHom S))
    (r r' : ℕ) (ms : Fin r → ℕ+) (ms' : Fin r' → ℕ+)
    (hmsS : ∀ j : Fin r, ms j ∈ S) (hms'S : ∀ j : Fin r', ms' j ∈ S)
    (hne : ∀ (j : Fin r) (hj : j.1 + 1 < r), ms j ≠ ms ⟨j.1 + 1, hj⟩)
    (hne' : ∀ (j : Fin r') (hj : j.1 + 1 < r'), ms' j ≠ ms' ⟨j.1 + 1, hj⟩)
    (f : ∀ j : Fin r, liftGroup (ms j))
    (f' : ∀ j : Fin r', liftGroup (ms' j))
    (hf : ∀ j : Fin r, (f j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup)
    (hf' : ∀ j : Fin r', (f' j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup)
    (ρ₀ ρr : Circle)
    (heq : (List.ofFn (fun j : Fin r' => (f' j : DiffOmegaPosCircle))).reverse.prod *
        DiffOmegaPosCircle.rotation ρ₀ =
      DiffOmegaPosCircle.rotation ρr *
        (List.ofFn (fun j : Fin r => (f j : DiffOmegaPosCircle))).reverse.prod) :
    ∃ (hr : r' = r),
      (∀ j : Fin r, ms' (j.cast hr.symm) = ms j) ∧
      ∃ ρ : Fin (r + 1) → Circle,
        ρ 0 = ρ₀ ∧ ρ (Fin.last r) = ρr ∧
        ∀ j : Fin r,
          (f' (j.cast hr.symm) : DiffOmegaPosCircle) * DiffOmegaPosCircle.rotation (ρ j.castSucc) =
            DiffOmegaPosCircle.rotation (ρ j.succ) * (f j : DiffOmegaPosCircle) := by
  let l : List (Σ m : S, liftGroup m.1) :=
    (List.ofFn (fun j : Fin r => (⟨⟨ms j, hmsS j⟩, f j⟩ : Σ m : S, liftGroup m.1))).reverse
  let l' : List (Σ m : S, liftGroup m.1) :=
    (List.ofFn (fun j : Fin r' => (⟨⟨ms' j, hms'S j⟩, f' j⟩ : Σ m : S, liftGroup m.1))).reverse
  have hl_len : l.length = r := by simp [l]
  have hl'_len : l'.length = r' := by simp [l']
  have hl_chain : l.IsChain (fun a b => a.1 ≠ b.1) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk1 : k + 1 < r := by simpa [hl_len] using hk
    have hneq := hne ⟨r - 1 - (k + 1), by omega⟩ (by dsimp; omega)
    have hidx : (⟨r - 1 - (k + 1) + 1, by omega⟩ : Fin r) = ⟨r - 1 - k, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx] at hneq
    intro hEq
    apply hneq.symm
    have h1 : (l[k]'(by omega)).1.1 = ms ⟨r - 1 - k, by omega⟩ := by simp [l]
    have h2 : (l[k + 1]'hk).1.1 = ms ⟨r - 1 - (k + 1), by omega⟩ := by simp [l]
    rw [← h1, ← h2]
    exact congrArg Subtype.val hEq
  have hl'_chain : l'.IsChain (fun a b => a.1 ≠ b.1) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk1 : k + 1 < r' := by simpa [hl'_len] using hk
    have hneq := hne' ⟨r' - 1 - (k + 1), by omega⟩ (by dsimp; omega)
    have hidx : (⟨r' - 1 - (k + 1) + 1, by omega⟩ : Fin r') = ⟨r' - 1 - k, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx] at hneq
    intro hEq
    apply hneq.symm
    have h1 : (l'[k]'(by omega)).1.1 = ms' ⟨r' - 1 - k, by omega⟩ := by simp [l']
    have h2 : (l'[k + 1]'hk).1.1 = ms' ⟨r' - 1 - (k + 1), by omega⟩ := by simp [l']
    rw [← h1, ← h2]
    exact congrArg Subtype.val hEq
  have hl_red : ∀ p ∈ l, p.2 ∉ (rotationToLiftGroup p.1.1).range := by
    intro p hp
    simp only [l, List.mem_reverse, List.mem_ofFn] at hp
    rcases hp with ⟨j, rfl⟩
    rw [mem_rotationToLiftGroup_range_iff]
    exact hf j
  have hl'_red : ∀ p ∈ l', p.2 ∉ (rotationToLiftGroup p.1.1).range := by
    intro p hp
    simp only [l', List.mem_reverse, List.mem_ofFn] at hp
    rcases hp with ⟨j, rfl⟩
    rw [mem_rotationToLiftGroup_range_iff]
    exact hf' j
  have heq_amalg :
      (l'.map (fun p => of (φ := fun m : S => rotationToLiftGroup m.1) p.1 p.2)).prod *
        base (fun m : S => rotationToLiftGroup m.1) ρ₀ =
      base (fun m : S => rotationToLiftGroup m.1) ρr *
        (l.map (fun p => of (φ := fun m : S => rotationToLiftGroup m.1) p.1 p.2)).prod := by
    apply hS
    simp only [map_mul, map_list_prod, List.map_map, Function.comp_def, circleAmalgamSubHom,
      Monoid.PushoutI.lift_of, Monoid.PushoutI.lift_base]
    have hl_map : (l.map (fun x => (x.2 : DiffOmegaPosCircle))) =
        (List.ofFn (fun j : Fin r => (f j : DiffOmegaPosCircle))).reverse := by
      simp [l, List.map_reverse, List.map_ofFn, Function.comp_def]
    have hl'_map : (l'.map (fun x => (x.2 : DiffOmegaPosCircle))) =
        (List.ofFn (fun j : Fin r' => (f' j : DiffOmegaPosCircle))).reverse := by
      simp [l', List.map_reverse, List.map_ofFn, Function.comp_def]
    change (l'.map (fun x => (x.2 : DiffOmegaPosCircle))).prod * DiffOmegaPosCircle.rotation ρ₀ =
      DiffOmegaPosCircle.rotation ρr * (l.map (fun x => (x.2 : DiffOmegaPosCircle))).prod
    rw [hl_map, hl'_map]
    exact heq
  obtain ⟨hmap, ρL, hρL_len, hρL_head, hρL_last, hρL_step⟩ :=
    list_rotations_between (fun m : S => rotationToLiftGroup_injective m.1)
      l l' hl_chain hl'_chain hl_red hl'_red ρ₀ ρr heq_amalg
  have hr : r' = r := by
    have := congrArg List.length hmap
    simp only [List.length_map, hl_len, hl'_len] at this
    exact this
  refine ⟨hr, ?_, ?_⟩
  · intro j
    have hEq := congrArg (fun xs : List S => xs[r - 1 - j.1]?) hmap.symm
    have h1 : (l.map Sigma.fst)[r - 1 - j.1]? = some ⟨ms j, hmsS j⟩ := by
      rw [List.getElem?_eq_getElem (by simp [hl_len]; omega), List.getElem_map]
      dsimp only [l]
      rw [List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn, show r - 1 - (r - 1 - j.1) = j.1 by omega]
    have h2 : (l'.map Sigma.fst)[r - 1 - j.1]? = some ⟨ms' (j.cast hr.symm), hms'S _⟩ := by
      rw [List.getElem?_eq_getElem (by simp [hl'_len, hr]; omega), List.getElem_map]
      dsimp only [l']
      rw [List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1
      apply Subtype.ext
      exact congrArg ms' (Fin.ext (by dsimp; omega))
    rw [h1, h2] at hEq
    exact (congrArg Subtype.val (Option.some.inj hEq)).symm
  · have hρL_len_r : ρL.length = r + 1 := by omega
    let ρ : Fin (r + 1) → Circle := fun j => ρL[r - j.1]'(by omega)
    refine ⟨ρ, ?_, ?_, ?_⟩
    · simp only [ρ, Fin.val_zero, Nat.sub_zero]
      have hlast : ρL.getLast (by intro h; simp [h] at hρL_len_r) = ρL[r]'(by omega) := by
        rw [List.getLast_eq_getElem]
        congr 1; omega
      rw [← hlast]
      have hopt : some (ρL.getLast (by intro h; simp [h] at hρL_len_r)) = some ρ₀ := by
        rw [← List.getLast?_eq_some_getLast, hρL_last]
      exact Option.some.inj hopt
    · simp only [ρ, Fin.val_last, Nat.sub_self]
      cases ρL with
      | nil => simp at hρL_len_r
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hρL_head
        simpa using hρL_head
    · intro j
      subst hr
      have hk : r' - 1 - j.1 < l.length := by omega
      have hk' : r' - 1 - j.1 < l'.length := by omega
      have hidx : (l'[r' - 1 - j.1]'hk').1 = (l[r' - 1 - j.1]'hk).1 := by
        have hEq := congrArg (fun xs : List S => xs[r' - 1 - j.1]?) hmap
        rw [List.getElem?_eq_getElem (by simp [hl'_len]; omega),
          List.getElem?_eq_getElem (by simp [hl_len]; omega)] at hEq
        simpa using Option.some.inj hEq
      have hst := congrArg (circleAmalgamSubHom S) (hρL_step (r' - 1 - j.1) hk hk' hidx)
      simp only [map_mul, circleAmalgamSubHom, Monoid.PushoutI.lift_of,
        Monoid.PushoutI.lift_base, Subgroup.coe_subtype] at hst
      have hfl : ((l[r' - 1 - j.1]'hk).2 : DiffOmegaPosCircle) = (f j : DiffOmegaPosCircle) := by
        dsimp only [l]
        rw [List.getElem_reverse, List.getElem_ofFn]
        have hfe : (⟨(List.ofFn fun j : Fin r' => (⟨⟨ms j, hmsS j⟩, f j⟩ : Σ m : S, liftGroup m.1)).length - 1 - (r' - 1 - j.1),
            by simp; omega⟩ : Fin r') = j := Fin.ext (by simp; omega)
        exact congrArg (fun k : Fin r' => (f k : DiffOmegaPosCircle)) hfe
      have hfl' : ((l'[r' - 1 - j.1]'hk').2 : DiffOmegaPosCircle) = (f' j : DiffOmegaPosCircle) := by
        dsimp only [l']
        rw [List.getElem_reverse, List.getElem_ofFn]
        have hfe : (⟨(List.ofFn fun j : Fin r' => (⟨⟨ms' j, hms'S j⟩, f' j⟩ : Σ m : S, liftGroup m.1)).length - 1 - (r' - 1 - j.1),
            by simp; omega⟩ : Fin r') = j := Fin.ext (by simp; omega)
        exact congrArg (fun k : Fin r' => (f' k : DiffOmegaPosCircle)) hfe
      have hρ_a : ρL[r' - 1 - j.1 + 1]'(by omega) = ρ j.castSucc := by
        simp only [ρ, Fin.val_castSucc]
        congr 1; omega
      have hρ_b : ρL[r' - 1 - j.1]'(by omega) = ρ j.succ := by
        simp only [ρ, Fin.val_succ]
        congr 1; omega
      change ((l'[r' - 1 - j.1]'hk').2 : DiffOmegaPosCircle) *
          DiffOmegaPosCircle.rotation (ρL[r' - 1 - j.1 + 1]'(by omega)) =
        DiffOmegaPosCircle.rotation (ρL[r' - 1 - j.1]'(by omega)) *
          ((l[r' - 1 - j.1]'hk).2 : DiffOmegaPosCircle) at hst
      rw [hfl, hfl', hρ_a, hρ_b] at hst
      exact hst

/-- C22 proved: full uniqueness of reduced expressions from `Function.Injective circleAmalgamHom`. -/
theorem corollary_8_unique_reduced_word_of_circle_proved
    (hCircle : Function.Injective circleAmalgamHom)
    (r r' : ℕ) (ms : Fin r → ℕ+) (ms' : Fin r' → ℕ+)
    (hne : ∀ (j : Fin r) (hj : j.1 + 1 < r), ms j ≠ ms ⟨j.1 + 1, hj⟩)
    (hne' : ∀ (j : Fin r') (hj : j.1 + 1 < r'), ms' j ≠ ms' ⟨j.1 + 1, hj⟩)
    (f : ∀ j : Fin r, liftGroup (ms j))
    (f' : ∀ j : Fin r', liftGroup (ms' j))
    (hf : ∀ j : Fin r, (f j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup)
    (hf' : ∀ j : Fin r', (f' j : DiffOmegaPosCircle) ∉ DiffOmegaPosCircle.rotationGroup)
    (ρ₀ ρr : Circle)
    (heq : (List.ofFn (fun j : Fin r' => (f' j : DiffOmegaPosCircle))).reverse.prod *
        DiffOmegaPosCircle.rotation ρ₀ =
      DiffOmegaPosCircle.rotation ρr *
        (List.ofFn (fun j : Fin r => (f j : DiffOmegaPosCircle))).reverse.prod) :
    ∃ (hr : r' = r),
      (∀ j : Fin r, ms' (j.cast hr.symm) = ms j) ∧
      ∃ ρ : Fin (r + 1) → Circle,
        ρ 0 = ρ₀ ∧ ρ (Fin.last r) = ρr ∧
        ∀ j : Fin r,
          (f' (j.cast hr.symm) : DiffOmegaPosCircle) * DiffOmegaPosCircle.rotation (ρ j.castSucc) =
            DiffOmegaPosCircle.rotation (ρ j.succ) * (f j : DiffOmegaPosCircle) :=
  unique_reduced_word_of_sub_injective
    (circleAmalgamSubHom_injective_of_full hCircle Set.univ)
    r r' ms ms' (fun _ => trivial) (fun _ => trivial) hne hne' f f' hf hf' ρ₀ ρr heq

end AmalgamCore

end MobiusLifts
