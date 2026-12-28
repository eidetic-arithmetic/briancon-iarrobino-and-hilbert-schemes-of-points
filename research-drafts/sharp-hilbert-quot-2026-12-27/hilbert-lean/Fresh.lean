import ParameterField

/-!
# Adjoining an independent parameter

We will use an extra indeterminate for the affine cone over the minors.
-/
noncomputable section
namespace HilbertQuarter.Parameters
open Set Algebra
open scoped Polynomial
variable (K : Type) [Field K] {L F I : Type} [Field L] [Field F]
  [Algebra K L] [Algebra K F]

theorem restrict_trans (f : L →ₐ[K] F) {S : IntermediateField K F}
    (h : S ≤ f.fieldRange) {z : F} (hz : Transcendental f.fieldRange z) :
    Transcendental S z := by
  let i := IntermediateField.inclusion h
  exact Transcendental.of_ringHom_of_comp_eq i (RingHom.id F)
    (a := z) hz i.injective rfl

theorem map_trans [Algebra L F] [IsScalarTower K L F] (x : I → L)
    {z : F} (hz : Transcendental L z) :
    Transcendental (generated K (algebraMap L F ∘ x)) z := by
  let f := IsScalarTower.toAlgHom K L F
  have h : generated K (algebraMap L F ∘ x) ≤ f.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨x i,rfl⟩
  apply restrict_trans K f h
  refine Transcendental.of_ringHom_of_comp_eq f.equivFieldRange.symm (RingHom.id F)
    (a := z) hz f.equivFieldRange.symm.injective ?_
  ext x
  exact congrArg Subtype.val (f.equivFieldRange.apply_symm_apply x)

theorem add_fresh [Algebra L F] [IsScalarTower K L F] (x : I → L)
    {z : F} (hz : Transcendental L z) :
    count K (Sum.elim (algebraMap L F ∘ x) (fun _ : Unit => z)) = count K x + 1 := by
  rw [merge,one (map_trans K x hz)]
  exact congrArg (· + 1) (map K (IsScalarTower.toAlgHom K L F) x)

abbrev Extension (L : Type) [Field L] := FractionRing (Polynomial L)

def fresh (L : Type) [Field L] : Extension L := algebraMap L[X] (Extension L) Polynomial.X

theorem trans (L : Type) [Field L] : Transcendental L (fresh L) :=
  (transcendental_algebraMap_iff (IsFractionRing.injective L[X] (Extension L))).mpr
    (Polynomial.transcendental_X L)

theorem count_image {A : Type} [CommRing A] [Algebra K A]
    (f : A →ₐ[K] F) (hf : Function.Injective f) (x : I → A) :
    count K (f ∘ x) = trdeg K (adjoin K (range x)) := by
  rw [count,Set.range_comp,Algebra.adjoin_image]
  exact ((adjoin K (range x)).equivMapOfInjective f hf).trdeg_eq.symm

end HilbertQuarter.Parameters
