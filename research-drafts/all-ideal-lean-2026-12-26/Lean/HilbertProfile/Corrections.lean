import HilbertProfile.Encoding

/-!
# Two colon corrections

The first correction comes from the cokernel calculation. The second
uses a monomial in the predecessor ideal and a surjective restriction
map onto a triangle of its translates.
-/

noncomputable section

namespace HilbertMax

open Module Finset
open scoped Classical

variable {K : Type*} [Field K] {U V : Plane}

private theorem outside_exists (U : Plane) : ∃ t, ∃ a ∉ U, deg a = t := by
  let a : Exp 2 := Pi.single 0 (U.sup deg + 1)
  refine ⟨deg a,a,fun ha => ?_,rfl⟩
  have h := le_sup (f := deg) ha
  simp only [a, deg_single] at h
  omega

def planeOrder (U : Plane) := Nat.find (outside_exists U)

theorem planeOrder_witness (U : Plane) : ∃ a ∉ U, deg a = planeOrder U :=
  Nat.find_spec (outside_exists U)

theorem planeOrder_le {a : Exp 2} (ha : a ∉ U) : planeOrder U ≤ deg a :=
  Nat.find_min' (outside_exists U) ⟨a,ha,rfl⟩

theorem planeOrder_mem {a : Exp 2} (ha : deg a < planeOrder U) : a ∈ U :=
  by_contra fun h => ha.not_ge (planeOrder_le h)

theorem triangle_subset (U : Plane) : simplex 2 (planeOrder U) ⊆ U :=
  fun _ ha => planeOrder_mem (mem_simplex.mp ha)

theorem shifted_triangle {a d : Exp 2} (ha : a ∈ simplex 2 (planeOrder U - deg d)) :
    a+d ∈ U := by
  apply planeOrder_mem
  rw [deg_add]
  have := mem_simplex.mp ha
  omega

def cutMaps (K : Type*) [Field K] (U : Plane) (hV : IsLowerSet (↑V : Set (Exp 2)))
    (P : Set (Exp 2)) : Submodule K (planeMaps K U hV) where
  carrier := {f | ∀ a ∈ P, f.val a = 0}
  zero_mem' := by simp
  add_mem' := fun {f g} hf hg a ha => by
    change f.val a + g.val a = 0
    rw [hf a ha, hg a ha, add_zero]
  smul_mem' := fun c f hf a ha => by
    change c • f.val a = 0
    rw [hf a ha, smul_zero]

variable (hU : IsLowerSet (↑U : Set (Exp 2))) (hV : IsLowerSet (↑V : Set (Exp 2)))

def multiplyPlane (hU : IsLowerSet (↑U : Set (Exp 2))) (hV : IsLowerSet (↑V : Set (Exp 2)))
    (v : Rows K V) : planeMaps K U hV :=
  ⟨fun a => if a ∈ U then 0 else planeTranslate hV a v, by
    refine ⟨fun a ha => by simp [ha],fun a ha d => ?_⟩
    have h : a+d ∉ U := fun hx => ha (hU le_self_add hx)
    rw [rowDiff_apply,ite_eq_right h,ite_eq_right ha,add_comm a d,translate_add,sub_self]⟩

include hU in
theorem restriction_bound (K : Type*) [Field K] {P : Set (Exp 2)} {g : Exp 2}
    (hg : g ∈ P) (hu : g ∉ U) :
    finrank K (cutMaps K U hV P) + (simplex 2 (planeOrder V - deg g)).card ≤
      finrank K (planeMaps K U hV) := by
  have := planeMaps_finite K hU hV
  let C := simplex 2 (planeOrder V - deg g)
  let L : planeMaps K U hV →ₗ[K] (C → K) := {
    toFun f a := f.val g ⟨a.val+g, shifted_triangle a.property⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hl : cutMaps K U hV P ≤ L.ker := by
    intro f hf
    apply LinearMap.mem_ker.mpr
    funext a
    exact congrFun (hf g hg) _
  have hs : Function.Surjective L := by
    intro z
    let v : Rows K V := fun b => if h : b.val ∈ C then z ⟨b.val,h⟩ else 0
    refine ⟨multiplyPlane hU hV v, ?_⟩
    funext a
    change (if g ∈ U then (0 : Rows K V) else planeTranslate hV g v)
      ⟨a.val+g, shifted_triangle a.property⟩ = z a
    rw [ite_eq_right hu,translate_apply _ _ _ _ le_add_self]
    simp [v]
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_coe, add_comm] at h
  exact (Nat.add_le_add_right (Submodule.finrank_mono hl) _).trans_eq h

include hU in
theorem two_corrections (K : Type*) [Field K] (P : Set (Exp 2)) (b : ℕ)
    (hp : b < planeOrder V → ∃ g ∈ P, g ∉ U ∧ deg g = b) :
    finrank K (cutMaps K U hV P) +
      (simplex 2 (planeOrder U - planeOrder V)).card +
      (simplex 2 (planeOrder V - b)).card ≤ U.card + V.card := by
  have := planeMaps_finite K hU hV
  obtain ⟨d,hd,he⟩ := planeOrder_witness V
  have hc : simplex 2 (planeOrder U - planeOrder V) ⊆ U := by
    intro a ha
    apply planeOrder_mem
    have := mem_simplex.mp ha
    omega
  have h₁ := planeMaps_bound hU hV K _ hc hd
    (fun a ha => shifted_triangle (by rw [he]; exact ha))
  have h₂ : finrank K (cutMaps K U hV P) + (simplex 2 (planeOrder V - b)).card ≤
      finrank K (planeMaps K U hV) := by
    rcases le_or_gt (planeOrder V) b with hb|hb
    · rw [Nat.sub_eq_zero_of_le hb,simplex_zero,card_empty,add_zero]
      exact (cutMaps K U hV P).finrank_le
    obtain ⟨g,hg,hu,rfl⟩ := hp hb
    exact restriction_bound hU hV K hg hu
  omega

end HilbertMax
