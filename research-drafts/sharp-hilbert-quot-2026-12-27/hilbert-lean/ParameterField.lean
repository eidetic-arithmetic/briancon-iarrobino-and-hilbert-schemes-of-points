import Parameters
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Rational changes of coordinates and the tower formula for parameters
-/
noncomputable section
namespace HilbertQuarter.Parameters
open Set IntermediateField
open scoped Cardinal IntermediateField.algebraAdjoinAdjoin
variable (K : Type) [Field K] {L I J : Type} [Field L] [Algebra K L]

abbrev generated (x : I → L) := adjoin K (range x)

theorem mem (x : I → L) (i : I) : x i ∈ generated K x :=
  subset_adjoin K _ (mem_range_self _)

theorem field_count (x : I → L) : count K x = Algebra.trdeg K (generated K x) := by
  rw [← trdeg_add_eq K (Algebra.adjoin K (range x)) (A := generated K x),
    trdeg_eq_zero (R := Algebra.adjoin K (range x)),add_zero]
  rfl

theorem merge (x : I → L) (y : J → L) :
    count K (Sum.elim x y) = count K x + count (generated K x) y := by
  rw [field_count,field_count,field_count,generated,Set.Sum.elim_range,← adjoin_adjoin_left]
  exact (trdeg_add_eq K (generated K x) (A := generated (generated K x) y)).symm

theorem merge_le (x : I → L) (y : J → L) :
    count K (Sum.elim x y) ≤ count K x + count K y := by
  rw [merge]
  exact add_le_add le_rfl (restrict (generated K x) y)

theorem merge_right (x : I → L) (y : J → L) (j : J) :
    y j ∈ generated K (Sum.elim x y) := mem K (Sum.elim x y) (.inr j)

theorem merge_left (x : I → L) (y : J → L) (i : I) :
    x i ∈ generated K (Sum.elim x y) := mem K (Sum.elim x y) (.inl i)

theorem finite [Finite I] (x : I → L) : count K x < Cardinal.aleph0 :=
  (bound K x).trans_lt (Cardinal.lt_aleph0_of_finite _)

theorem map {F : Type} [Field F] [Algebra K F] (f : L →ₐ[K] F) (x : I → L) :
    count K (f ∘ x) = count K x := by
  apply le_antisymm
  · obtain ⟨J,u,_,h,e⟩ := basis K (f ∘ x)
    rw [← e]
    exact independent u (AlgebraicIndependent.of_comp f h)
  · obtain ⟨J,u,_,h,e⟩ := basis K x
    rw [← e]
    exact independent u (h.map' f.injective)

variable {K}

theorem rational {x : I → L} {y : J → L} (h : ∀ i, x i ∈ generated K y) :
    count K x ≤ count K y := by
  have le : generated K x ≤ generated K y :=
    adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  rw [field_count,field_count]
  exact trdeg_le_of_injective (IntermediateField.inclusion le) (IntermediateField.inclusion le).injective

theorem recover {x : I → L} {y : J → L} (h : ∀ i, x i ∈ generated K y)
    (g : ∀ j, y j ∈ generated K x) : count K x = count K y :=
  (rational h).antisymm (rational g)

theorem count_independent {x : I → L} (h : AlgebraicIndependent K x) :
    count K x = #I := le_antisymm (bound K x) (independent id h)

theorem one {a : L} (h : Transcendental K a) : count K (fun _ : Unit => a) = 1 := by
  rw [count_independent (algebraicIndependent_unique_type_iff.mpr h)]
  simp

theorem algebraic_base (E : IntermediateField K L) (x : I → L)
    [Algebra.IsAlgebraic K E] : count E x = count K x := by
  apply le_antisymm (restrict E x)
  rw [field_count,field_count]
  let S := (generated E x).restrictScalars K
  have le : generated K x ≤ S := adjoin_le_iff.mpr (by
    rintro _ ⟨i,rfl⟩
    exact mem E x i)
  have h := trdeg_le_of_injective (IntermediateField.inclusion le) (IntermediateField.inclusion le).injective
  change Algebra.trdeg K (generated K x) ≤ Algebra.trdeg K (generated E x) at h
  rwa [← trdeg_add_eq K E (A := generated E x),trdeg_eq_zero (R := K) (A := E),zero_add] at h

end HilbertQuarter.Parameters
