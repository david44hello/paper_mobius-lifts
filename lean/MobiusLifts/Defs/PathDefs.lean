/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MobiusLifts.Defs.DiskAut
public import MobiusLifts.Defs.CurveInterface

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace MobiusLifts

/-- Fractional linear action of `M ∈ Aut(𝔻)` on an ambient `ℂ`-field `Ω`:
`M(z) = rot * (z + shift) / (1 + conj shift * z)`. -/
noncomputable def DiskAut.evalField {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (M : DiskAut) (z : Ω) : Ω :=
  (algebraMap ℂ Ω (M.rot : ℂ) * (z + algebraMap ℂ Ω (M.shift : ℂ))) /
    (1 + algebraMap ℂ Ω (conj (M.shift : ℂ)) * z)

/-- A reduced nonempty word of levels and connectors `M_1, ..., M_r` (`r ≥ 1`, consecutive
levels distinct, each `M_j(0) ≠ 0`). -/
structure ChainWord where
  len : ℕ
  len_pos : 0 < len
  levels : Fin len → ℕ+
  maps : Fin len → DiskAut
  distinct_adj : ∀ (j : Fin len) (hj : j.1 + 1 < len),
    levels j ≠ levels ⟨j.1 + 1, hj⟩
  all_connectors : ∀ j : Fin len, (maps j).IsConnector

namespace ChainWord

/-- All levels of the word strictly exceed the minimum level `a`. -/
def Above (w : ChainWord) (a : ℕ+) : Prop :=
  ∀ j : Fin w.len, a < w.levels j

/-- All levels of the word belong to a set `S ⊆ ℕ+`. -/
def InLevels (w : ChainWord) (S : Set ℕ+) : Prop :=
  ∀ j : Fin w.len, w.levels j ∈ S

/-- Extended level sequence `m_0 = a, m_1, ..., m_r, m_{r+1} = a` (Lemma 3.2). -/
def extLevel (w : ChainWord) (a : ℕ+) (k : Fin (w.len + 2)) : ℕ+ :=
  if h0 : k.1 = 0 then a
  else if h1 : k.1 ≤ w.len then w.levels ⟨k.1 - 1, by omega⟩
  else a

/-- Junction gcd `g_j = gcd(m_j, m_{j+1})` for `0 ≤ j ≤ r` (Lemma 3.2). -/
def junctionGcd (w : ChainWord) (a : ℕ+) (j : Fin (w.len + 1)) : ℕ :=
  Nat.gcd (w.extLevel a j.castSucc : ℕ) (w.extLevel a j.succ : ℕ)

/-- A chain tuple `(v_0, ..., v_r)` in an ambient `ℂ`-field `Ω` satisfying equation (3.1):
`v_j^{m_j} = M_j(v_{j-1}^{m_j})` with nonconstant `v_0`. -/
def IsChainTuple {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (w : ChainWord) (v : Fin (w.len + 1) → Ω) : Prop :=
  Transcendental ℂ (v 0) ∧
    ∀ j : Fin w.len,
      1 + algebraMap ℂ Ω (conj ((w.maps j).shift : ℂ)) * (v j.castSucc) ^ (w.levels j : ℕ) ≠ 0 ∧
      (v j.succ) ^ (w.levels j : ℕ) = (w.maps j).evalField ((v j.castSucc) ^ (w.levels j : ℕ))

/-- A `ChainWord` is a fold (Section 4) if it has odd length `2t + 1` and palindromic
inverse form `N_t⁻¹, ..., N_1⁻¹, D, N_1, ..., N_t` with matching levels. -/
def IsFold (w : ChainWord) : Prop :=
  ∃ t : ℕ, ∃ hlen : w.len = 2 * t + 1,
    ∀ k : Fin t,
      w.levels ⟨t - 1 - k.1, by omega⟩ = w.levels ⟨t + 1 + k.1, by omega⟩ ∧
      w.maps ⟨t - 1 - k.1, by omega⟩ = (w.maps ⟨t + 1 + k.1, by omega⟩)⁻¹

/-- Index into `w` corresponding to position `k` in `foldFromGap w i D`. -/
def foldIdx (w : ChainWord) (i : Fin w.len) (k : ℕ) (hk : k < 2 * (w.len - 1 - i.1) + 1) :
    Fin w.len :=
  if h1 : k < w.len - 1 - i.1 then
    ⟨w.len - 1 - k, by omega⟩
  else if h2 : k = w.len - 1 - i.1 then
    i
  else
    ⟨i.1 + (k - (w.len - 1 - i.1)), by omega⟩

/-- The fold word (4.1) `M_r⁻¹, ..., M_{i+2}⁻¹, D, M_{i+2}, ..., M_r` obtained from a gap `w`
at junction `i : Fin w.len` with central connector `D` at level `m_{i+1}`. -/
noncomputable def foldFromGap (w : ChainWord) (i : Fin w.len) (D : DiskAut) (hD : D.IsConnector) :
    ChainWord where
  len := 2 * (w.len - 1 - i.1) + 1
  len_pos := by omega
  levels := fun k => w.levels (foldIdx w i k.1 k.2)
  maps := fun k =>
    if k.1 < w.len - 1 - i.1 then
      (w.maps (foldIdx w i k.1 k.2))⁻¹
    else if k.1 = w.len - 1 - i.1 then
      D
    else
      w.maps (foldIdx w i k.1 k.2)
  distinct_adj := by
    intro j hj
    have hadj : (foldIdx w i (j.1 + 1) hj).1 + 1 = (foldIdx w i j.1 j.2).1 ∨
        (foldIdx w i j.1 j.2).1 + 1 = (foldIdx w i (j.1 + 1) hj).1 := by
      unfold foldIdx
      split_ifs <;> (try simp only) <;> omega
    rcases hadj with hdec | hinc
    · have hlt : (foldIdx w i (j.1 + 1) hj).1 + 1 < w.len := by omega
      have hne := w.distinct_adj (foldIdx w i (j.1 + 1) hj) hlt
      have heq : (⟨(foldIdx w i (j.1 + 1) hj).1 + 1, hlt⟩ : Fin w.len) = foldIdx w i j.1 j.2 :=
        Fin.ext hdec
      rw [heq] at hne
      exact hne.symm
    · have hlt : (foldIdx w i j.1 j.2).1 + 1 < w.len := by omega
      have hne := w.distinct_adj (foldIdx w i j.1 j.2) hlt
      have heq : (⟨(foldIdx w i j.1 j.2).1 + 1, hlt⟩ : Fin w.len) = foldIdx w i (j.1 + 1) hj :=
        Fin.ext hinc
      rw [heq] at hne
      exact hne
  all_connectors := by
    intro j
    split_ifs with h1 h2
    · rw [DiskAut.isConnector_iff_shift_ne_zero]
      have hc := (DiskAut.isConnector_iff_shift_ne_zero _).mp (w.all_connectors (foldIdx w i j.1 j.2))
      change -((w.maps (foldIdx w i j.1 j.2)).rot • (w.maps (foldIdx w i j.1 j.2)).shift) ≠ 0
      intro heq
      apply hc
      apply Complex.UnitDisc.coe_injective
      have hval := congrArg (fun z : Complex.UnitDisc => (z : ℂ)) heq
      simp only [Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_circle_smul,
        Complex.UnitDisc.coe_zero, neg_eq_zero, mul_eq_zero, Circle.coe_ne_zero, false_or] at hval
      exact hval
    · exact hD
    · exact w.all_connectors (foldIdx w i j.1 j.2)

/-- Ordered list of hyperbolic displacements `[δ(M_1), ..., δ(M_r)]` (§5.5). -/
noncomputable def dispList (w : ChainWord) : List ℝ :=
  List.ofFn fun j : Fin w.len => (w.maps j).displacement

end ChainWord

/-- A realized gap inside an ambient `ℂ`-field `Ω` whose powered endpoints `ℓ, r` lie in `F`. -/
structure GapInField {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (F : IntermediateField ℂ Ω) (a : ℕ+) where
  word : ChainWord
  above : word.Above a
  tuple : Fin (word.len + 1) → Ω
  isTuple : word.IsChainTuple tuple
  leftEnd : F
  rightEnd : F
  left_eq : (leftEnd : Ω) = (tuple 0) ^ (a : ℕ)
  right_eq : (rightEnd : Ω) = (tuple (Fin.last word.len)) ^ (a : ℕ)

/-- An end action at coordinate `z ∈ F` (Section 5): either a nonidentity
rotation or a fold word realized over `(z, s(z))`. -/
inductive EndAction {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (F : IntermediateField ℂ Ω) (a : ℕ+) (z : F) (s : F ≃ₐ[ℂ] F) : Type _
  | rotation (ρ : Circle) (hρ : ρ ≠ 1)
      (hact : (s z : Ω) = algebraMap ℂ Ω (ρ : ℂ) * (z : Ω))
  | fold (g : GapInField F a) (hfold : g.word.IsFold)
      (hL : g.leftEnd = z) (hR : g.rightEnd = s z)

/-- All levels appearing in a fold end action lie in `S` (vacuously true for a rotation). -/
def EndAction.InLevels {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {F : IntermediateField ℂ Ω} {a : ℕ+} {z : F} {s : F ≃ₐ[ℂ] F}
    (ea : EndAction F a z s) (S : Set ℕ+) : Prop :=
  match ea with
  | .rotation _ _ _ => True
  | .fold g _ _ _ => g.word.InLevels S

/-- A path of length `k ≥ 0` in a function field `F` over `ℂ` (Section 5, equation (5.1)),
including the `k = 0` rational single-chart case `z_R = J(z_L)`. -/
structure PathData {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (F : IntermediateField ℂ Ω) (a : ℕ+) where
  len : ℕ
  zL : F
  zR : F
  zL_trans : Transcendental ℂ (zL : Ω)
  zR_trans : Transcendental ℂ (zR : Ω)
  /-- Length-0 case: `z_R = J_0(z_L)` for a connector `J_0`. -/
  zeroConnector : len = 0 →
    Σ' (J0 : DiskAut), J0.IsConnector ∧ (zR : Ω) = J0.evalField (zL : Ω)
  /-- Length `k ≥ 1` case: ordered gaps `K_1, ..., K_k` joined by connectors. -/
  gaps : Fin len → GapInField F a
  jLeft : 0 < len → DiskAut
  jLeft_conn : ∀ h : 0 < len, (jLeft h).IsConnector
  jLeft_eq : ∀ h : 0 < len, ((gaps ⟨0, h⟩).leftEnd : Ω) = (jLeft h).evalField (zL : Ω)
  jRight : 0 < len → DiskAut
  jRight_conn : ∀ h : 0 < len, (jRight h).IsConnector
  jRight_eq : ∀ h : 0 < len,
    ((gaps ⟨len - 1, by omega⟩).rightEnd : Ω) = (jRight h).evalField (zR : Ω)
  jMid : ∀ (j : Fin len), j.1 + 1 < len → DiskAut
  jMid_conn : ∀ (j : Fin len) (hj : j.1 + 1 < len), (jMid j hj).IsConnector
  jMid_eq : ∀ (j : Fin len) (hj : j.1 + 1 < len),
    ((gaps ⟨j.1 + 1, hj⟩).leftEnd : Ω) = (jMid j hj).evalField ((gaps j).rightEnd : Ω)

end MobiusLifts
