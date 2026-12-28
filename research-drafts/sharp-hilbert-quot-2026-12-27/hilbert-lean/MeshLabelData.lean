import MeshPositions
import MeshRectanglePrice

/-!
# Assembling capacity data label by label

The positive labels can be assigned jointly before adjoining the
rectangular labels. Each capacity test still counts all successors.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators
open Box Sample Branch

variable {U J : Type} [Fintype U] [DecidableEq U] {e n : ℕ} {s : Finset (Idx U e n)}
namespace Cells

variable (P : Cells J s)

structure LabelData (l : J) where
  weights : U → ℕ
  height : ℕ
  copies : ℕ
  slopes : Fin copies → Slope
  side : Fin copies → Bool
  positive : ∀ i, 0 < weights i
  fits : ∀ x : s, P.owner x = l → dot weights (exponents x.val) < height
  enough : ∀ h < height, ∀ E : Finset (U → ℕ),
    (∀ β ∈ E, Hits P.terms l β ∧ dot weights β = h) → E.card ≤ copies
  allowed : ∀ i, Allowed weights (slopes i) (side i)

namespace LabelData

variable {P} {l : J}

def cost (D : P.LabelData l) : ℝ := mass D.slopes D.side Finset.univ

def empty (h : ∀ x : s, P.owner x ≠ l) : P.LabelData l where
  weights := fun _ => 1
  height := 0
  copies := 0
  slopes := Fin.elim0
  side := Fin.elim0
  positive := fun _ => Nat.one_pos
  fits x hx := (h x hx).elim
  enough _ hh := (Nat.not_lt_zero _ hh).elim
  allowed i := i.elim0

omit [DecidableEq U] in
@[simp] theorem empty_cost (h : ∀ x : s, P.owner x ≠ l) : (empty h).cost = 0 := by
  change mass (I := Fin 0) Fin.elim0 Fin.elim0 Finset.univ = 0
  rw [show (Finset.univ : Finset (Fin 0)) = ∅ by simp]
  simp [mass, sqMass]

def rectangle (origin width : U → ℕ) (j k : U) (hne : j ≠ k)
    (hw : ∀ i, 0 < width i) (hmax : ∀ i, width i ≤ width j)
    (hbox : ∀ x : s, P.owner x = l → ∀ i, origin i ≤ exponents x.val i ∧
      exponents x.val i < origin i + width i) : P.LabelData l where
  weights := boxWeight width j
  height := boxHeight origin width j
  copies := boxCopies width j
  slopes := fun _ => boxSlope width j k
  side := fun _ => false
  positive := weight_pos width j
  fits := (box_estimates P.terms l origin width j hw hmax hbox).1
  enough := (box_estimates P.terms l origin width j hw hmax hbox).2
  allowed := fun _ => box_allowed width hne

@[simp] theorem rectangle_cost (origin width : U → ℕ) (j k : U) (hne : j ≠ k)
    (hw : ∀ i, 0 < width i) (hmax : ∀ i, width i ≤ width j)
    (hbox : ∀ x : s, P.owner x = l → ∀ i, origin i ≤ exponents x.val i ∧
      exponents x.val i < origin i + width i) :
    (rectangle origin width j k hne hw hmax hbox).cost = rectanglePrice width j k :=
  (rectanglePrice_eq_mass width j k).symm

theorem exists_cylinder (origin width : U → ℕ) {v i₁ i₂ : U}
    (h₁ : i₁ ≠ v) (h₂ : i₂ ≠ v) (hd : i₁ ≠ i₂) {L V : ℕ}
    (hL : 0 < L) (hV : 0 < V) (hv : width v = V) (hh : ∀ i, i ≠ v → width i = L)
    (hbox : ∀ x : s, P.owner x = l → ∀ i, origin i ≤ exponents x.val i ∧
      exponents x.val i < origin i + width i) :
    let C := rectangleFactor (Fintype.card U) * Real.sqrt 2
    let base := (L : ℝ) ^ (Fintype.card U - 1)
    ∃ D : P.LabelData l,
      D.cost ≤ C * base * Real.sqrt (1 + (V : ℝ) / L) ∧
      (V ≤ L → D.cost ≤ C * base * ((V : ℝ) / L)) := by
  dsimp only
  obtain ⟨j,k,hne,hmax,hcost,hthin⟩ := cylinderPrice width h₁ h₂ hd hL hV hv hh
  have hw (i : U) : 0 < width i := by
    by_cases h : i = v
    · subst i; rwa [hv]
    · rwa [hh i h]
  exact ⟨rectangle origin width j k hne hw hmax hbox, by simpa using hcost,
    fun h => by simpa using hthin h⟩

end LabelData

variable [Fintype J] [DecidableEq J]

def assemble (D : ∀ l, P.LabelData l) : P.Data where
  weights l := (D l).weights
  height l := (D l).height
  copies l := (D l).copies
  slopes i := (D i.1).slopes i.2
  side i := (D i.1).side i.2
  positive l := (D l).positive
  fits x := (D (P.owner x)).fits x rfl
  enough l := (D l).enough
  allowed i := (D i.1).allowed i.2

def labelKeys (D : ∀ l, P.LabelData l) (l : J) :
    Fin (D l).copies ≃
      (Finset.univ.filter (fun i : Keys (P.assemble D).copies => i.1 = l) : Finset _) where
  toFun i := ⟨⟨l, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  invFun i := by
    obtain ⟨⟨j, k⟩, hj⟩ := i
    have h := (Finset.mem_filter.mp hj).2
    change j = l at h
    subst j
    exact k
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j, k⟩, hj⟩
    have h := (Finset.mem_filter.mp hj).2
    change j = l at h
    subst j
    rfl

omit [DecidableEq U] in
theorem assemble_mass (D : ∀ l, P.LabelData l) :
    mass (P.assemble D).slopes (P.assemble D).side Finset.univ ≤ ∑ l, (D l).cost := by
  refine (triangle _ _ Finset.univ fun i => i.1).trans_eq (Finset.sum_congr rfl fun l _ => ?_)
  exact mass_reindex _ _ _ (P.labelKeys D l) _ _ (fun _ => rfl) (fun _ => rfl)

end Cells
end HilbertQuarter.Mesh
