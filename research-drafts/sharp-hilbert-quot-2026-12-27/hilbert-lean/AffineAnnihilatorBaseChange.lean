import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # The canonical annihilator support after scalar extension -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HilbertQuarter.RelativeQuotRestriction

variable {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]

/-- Relations in the old annihilator still annihilate the extended
module after every scalar extension. -/
theorem map_annihilator_le_tensorAnn :
    (Module.annihilator R M).map (algebraMap R S) ≤ Module.annihilator S (S ⊗[R] M) := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  change algebraMap R S r ∈ Module.annihilator S (S ⊗[R] M)
  apply Module.mem_annihilator.mpr
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    rw [TensorProduct.smul_tmul', algebraMap_smul S, TensorProduct.smul_tmul,
      Module.mem_annihilator.mp hr m, TensorProduct.tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- The annihilator support of the extended module maps into the
base change of the original affine annihilator support. -/
def tensorAnnihilatorSupportFactor :
    Spec (CommRingCat.of (S ⧸ Module.annihilator S (S ⊗[R] M))) ⟶
      Spec (CommRingCat.of (S ⊗[R] (R ⧸ Module.annihilator R M))) :=
  let E := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (Module.annihilator R M)
  Spec.map (CommRingCat.ofHom
    ((Ideal.Quotient.factor (map_annihilator_le_tensorAnn (M := M))).comp E.symm.toRingHom))

instance tensorAnnihilatorSupportFactor_isClosedImmersion :
    IsClosedImmersion (tensorAnnihilatorSupportFactor (R := R) (S := S) (M := M)) := by
  unfold tensorAnnihilatorSupportFactor
  exact IsClosedImmersion.spec_of_surjective _
    ((Ideal.Quotient.factor_surjective (map_annihilator_le_tensorAnn (M := M))).comp
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (Module.annihilator R M)).symm.surjective)

/-- The support factor preserves the map to the new affine ambient. -/
@[reassoc]
theorem tensorAnnihilatorSupportFactor_over :
    tensorAnnihilatorSupportFactor (R := R) (S := S) (M := M) ≫
      Spec.algebraMap S (S ⊗[R] (R ⧸ Module.annihilator R M)) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Module.annihilator S (S ⊗[R] M)))) := by
  unfold tensorAnnihilatorSupportFactor Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (Ideal.Quotient.factor (map_annihilator_le_tensorAnn (M := M)))
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (Module.annihilator R M)).symm
        (algebraMap S (S ⊗[R] (R ⧸ Module.annihilator R M)) x)) = _
  rw [AlgEquiv.commutes]
  rfl

end HilbertQuarter.RelativeQuotRestriction
