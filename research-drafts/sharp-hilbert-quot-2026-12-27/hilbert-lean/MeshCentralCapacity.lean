import MeshCentral

/-! # Actual bad and flat label capacities in the selected central mesh -/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped BigOperators
open Box Sample Branch Staircase

variable {U J : Type} [Fintype U] [DecidableEq U] {m e n : ℕ}
  {s : Finset (Idx U e n)} {u : U ≃ Fin (m + 1)} {k j w : ℕ}

def centralFactor (m : ℕ) : ℝ := rectangleFactor (m + 1) * Real.sqrt 2

def chartVector (u : U ≃ Fin (m + 1)) (a : Point (Fin m)) (z : ℕ) : U → ℕ :=
  fun l => Fin.snoc (α := fun _ => ℕ) a z (u l)

omit [Fintype U] [DecidableEq U] in
@[simp] theorem chartVector_last (u : U ≃ Fin (m + 1)) (a : Point (Fin m)) (z : ℕ) :
    chartVector u a z (u.symm (Fin.last m)) = z := by simp [chartVector]

omit [Fintype U] [DecidableEq U] in
@[simp] theorem chartVector_base (u : U ≃ Fin (m + 1)) (a : Point (Fin m)) (z : ℕ) (i : Fin m) :
    chartVector u a z (u.symm i.castSucc) = a i := by simp [chartVector]

theorem chart_cylinder (P : Cells J s) (l : J) (hm : 2 ≤ m)
    (a : Point (Fin m)) (L z V : ℕ) (hL : 0 < L) (hV : 0 < V)
    (hbox : ∀ x : s, P.owner x = l →
      (∀ i, a i ≤ base u x.val i ∧ base u x.val i < a i + L) ∧
      z ≤ last u x.val ∧ last u x.val < z + V) :
    ∃ D : P.LabelData l,
      D.cost ≤ centralFactor m * (L : ℝ) ^ m * Real.sqrt (1 + (V : ℝ) / L) ∧
      (V ≤ L → D.cost ≤ centralFactor m * (L : ℝ) ^ m * ((V : ℝ) / L)) := by
  let v := u.symm (Fin.last m)
  let a₁ : Fin m := ⟨0, by omega⟩
  let a₂ : Fin m := ⟨1, by omega⟩
  let i₁ := u.symm a₁.castSucc
  let i₂ := u.symm a₂.castSucc
  let width := chartVector u (fun _ => L) V
  have h₁ : i₁ ≠ v := u.symm.injective.ne (Fin.castSucc_ne_last a₁)
  have h₂ : i₂ ≠ v := u.symm.injective.ne (Fin.castSucc_ne_last a₂)
  have hd : i₁ ≠ i₂ := u.symm.injective.ne (by
    intro he
    have h := congrArg Fin.val he
    change (0 : ℕ) = 1 at h
    omega)
  have hv : width v = V := chartVector_last _ _ _
  have hh (i : U) (hi : i ≠ v) : width i = L := by
    have h : u i ≠ Fin.last m := fun h => hi (by simpa [v] using congrArg u.symm h)
    obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr h
    rw [← u.symm_apply_apply i, ← hr]
    exact chartVector_base _ _ _ _
  have hbox' (x : s) (hx : P.owner x = l) (i : U) :
      chartVector u a z i ≤ exponents x.val i ∧
        exponents x.val i < chartVector u a z i + width i := by
    obtain ⟨h₃, h₄⟩ := hbox x hx
    rw [← u.symm_apply_apply i]
    refine Fin.lastCases ?_ (fun r => ?_) (u i)
    · simpa only [width, chartVector_last, exponents, last] using h₄
    · simpa only [width, chartVector_base, exponents, base] using h₃ r
  have hcard : Fintype.card U = m + 1 := (Fintype.card_congr u).trans (Fintype.card_fin _)
  simpa only [hcard, Nat.add_sub_cancel, centralFactor] using
    Cells.LabelData.exists_cylinder (chartVector u a z) width h₁ h₂ hd hL hV hv hh hbox'

namespace CentralReady
variable {g : Point (Fin m) → ℕ} (T : CentralReady u s g k j w)

def badBase : Point (Fin m) := fun i => T.layout.root i - T.radius
def badIndex (_T : CentralReady u s g k j w) (p : Parent m k j) (d : DigitCell m k) :
    Digit (Fin m) (k ^ (j + 1)) := pathEquiv k (j + 1) (Fin.snoc p d)

omit [Fintype U] [DecidableEq U] in
theorem badIndex_mem (p : Parent m k j) (d : DigitCell m k)
    (h : ¬ T.good p ∨ expandedBoundary d) :
    T.badIndex p d ∈ T.badGrid := by
  simpa [badGrid, discardedGrid, badIndex] using h

omit [Fintype U] [DecidableEq U] in
theorem badIndex_origin (p : Parent m k j) (d : DigitCell m k) (i : Fin m) :
    gridPoint T.badBase w 0 (T.badIndex p d) i + T.radius =
      child w (T.layout.parentOrigin p) d i := by
  simp only [gridPoint, badIndex, pathEquiv_snoc, Pi.zero_apply, add_zero, CentralLayout.parentOrigin,
    child, badBase]
  have h := Nat.sub_add_cancel (T.radius_root i)
  rw [show (T.layout.root i - T.radius) + ((d i : ℕ) + k * (pathEquiv k j p i : ℕ)) * w + T.radius =
    ((T.layout.root i - T.radius) + T.radius) +
      ((d i : ℕ) + k * (pathEquiv k j p i : ℕ)) * w by ring, h]
  ring

theorem bad_data (hm : 2 ≤ m) (p : Parent m k j) (d : DigitCell m k) :
    ∃ D : T.cells.LabelData (p, some d),
      D.cost ≤ centralFactor m * (w : ℝ) ^ m *
        Real.sqrt (1 + (badWidth g T.badBase w T.radius (T.badIndex p d) : ℝ) / w) := by
  let q := T.badIndex p d
  let a := child w (T.layout.parentOrigin p) d
  have hbox (x : s) (hx : T.cells.owner x = (p, some d)) :
      (∀ i, a i ≤ base u x.val i ∧ base u x.val i < a i + w) ∧
        badBottom g T.badBase w T.radius q ≤ last u x.val ∧
        last u x.val < badBottom g T.badBase w T.radius q + badWidth g T.badBase w T.radius q := by
    obtain ⟨hp, hd, _⟩ := T.owner_child hx
    have hb (i : Fin m) : a i ≤ base u x.val i ∧ base u x.val i < a i + w := by
      simpa only [hp, hd] using T.layout.local_box x i
    exact ⟨hb, bad_box g T.hg T.badBase (base u x.val) (last u x.val) w T.radius q
      T.radius_width (fun i => by simpa only [q, badIndex_origin] using hb i) (T.bracket x)⟩
  obtain ⟨D, hD, _⟩ := chart_cylinder T.cells (p, some d) hm a w
    (badBottom g T.badBase w T.radius q) (badWidth g T.badBase w T.radius q) T.layout.posWidth
    (badWidth_le g T.hg T.badBase w T.radius q).1 hbox
  exact ⟨D, hD⟩

theorem flat_data (hm : 2 ≤ m) (p : Parent m k j) (hp : T.good p)
    {μ : ℝ} (hsmall : T.small μ p) (R : ℕ)
    (hR : T.stripRadius μ + T.err + (m : ℝ) * (((k * w : ℕ) : ℝ) * μ) ≤ R)
    (hthin : 2 * R + 1 ≤ k * w) :
    ∃ D : T.cells.LabelData (p, none),
      D.cost ≤ centralFactor m * ((k * w : ℕ) : ℝ) ^ m * (((2 * R + 1 : ℕ) : ℝ) / (k * w : ℕ)) := by
  let a := T.layout.coreOrigin p
  let V := 2 * R + 1
  let h := g a
  let L := k * w
  have hL : 0 < L := Nat.mul_pos T.layout.posChildren T.layout.posWidth
  have hfit i : 0 ≤ T.fit p i ∧ T.fit p i ≤ μ := ⟨(T.fit_bounds p i).1, (hsmall i).le⟩
  have hbox (x : s) (hx : T.cells.owner x = (p, none)) :
      (∀ i, a i ≤ base u x.val i ∧ base u x.val i < a i + L) ∧
        h - R ≤ last u x.val ∧ last u x.val < (h - R) + V := by
    have hwidth : CentralLayout.coreWidth k w ≤ L :=
      Nat.mul_le_mul_right w (Nat.sub_le _ _)
    have hb (i : Fin m) : a i ≤ base u x.val i ∧ base u x.val i < a i + L :=
      ⟨(T.core_bounds hx i).1, (T.core_bounds hx i).2.trans_le (Nat.add_le_add_left hwidth _)⟩
    have hz := T.core_strip hx (fun i => (hfit i).2)
    rw [level, chart_residual] at hz
    refine ⟨hb, flat_box (fun y => (g y : ℝ)) w (T.layout.parentOrigin p) a (base u x.val)
      (T.fit p) hfit (fun i => ⟨(hb i).2.le, (hb i).1.trans (Nat.le_add_right _ _)⟩)
      hz (T.reference_fit p hp) ?_⟩
    simpa only [Fintype.card_fin] using hR
  obtain ⟨D, _, hD⟩ := chart_cylinder T.cells (p, none) hm a L (h - R) V hL (by dsimp [V]; omega) hbox
  exact ⟨D, hD hthin⟩

/-- The nonflat cores can be priced simultaneously by the caller. Their
branch assignments are preserved exactly. -/
theorem complete_labels (hm : 2 ≤ m) (μ : ℝ) (R : ℕ)
    (hR : T.stripRadius μ + T.err + (m : ℝ) * (((k * w : ℕ) : ℝ) * μ) ≤ R)
    (hthin : 2 * R + 1 ≤ k * w)
    (positiveData : ∀ p, T.good p → ¬ T.small μ p → T.cells.LabelData (p, none)) :
    ∃ D : ∀ l, T.cells.LabelData l,
      (∀ p d, (D (p, some d)).cost ≤ centralFactor m * (w : ℝ) ^ m *
        Real.sqrt (1 + (badWidth g T.badBase w T.radius (T.badIndex p d) : ℝ) / w)) ∧
      (∀ p, T.good p → T.small μ p →
        (D (p, none)).cost ≤ centralFactor m * ((k * w : ℕ) : ℝ) ^ m * (((2 * R + 1 : ℕ) : ℝ) / (k * w : ℕ))) ∧
      (∀ p d, ¬ (¬ T.good p ∨ expandedBoundary d) → (D (p, some d)).cost = 0) ∧
      (∀ p, ¬ T.good p → (D (p, none)).cost = 0) ∧
      ∀ p (hp : T.good p) (hs : ¬ T.small μ p), D (p, none) = positiveData p hp hs := by
  classical
  let D : ∀ l, T.cells.LabelData l
    | (p, some d) => if h : ¬ T.good p ∨ expandedBoundary d then Classical.choose (T.bad_data hm p d)
      else Cells.LabelData.empty (fun _ hx => h (T.owner_child hx).2.2)
    | (p, none) => if hp : T.good p then
        if hs : T.small μ p then Classical.choose (T.flat_data hm p hp hs R hR hthin)
        else positiveData p hp hs
      else Cells.LabelData.empty (fun _ hx => hp (T.owner_core hx).2.1)
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro p d
    by_cases h : ¬ T.good p ∨ expandedBoundary d
    · simpa [D, h] using Classical.choose_spec (T.bad_data hm p d)
    · simp [D, h, centralFactor, rectangleFactor]
      positivity
  · intro p hp hs
    simpa [D, hp, hs] using Classical.choose_spec (T.flat_data hm p hp hs R hR hthin)
  · intro p d h
    simp [D, h]
  · intro p h
    simp [D, h]
  · intro p hp hs
    simp [D, hp, hs]

end CentralReady
end HilbertQuarter.Mesh
