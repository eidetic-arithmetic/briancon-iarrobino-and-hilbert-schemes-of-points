import AffineSheafQuotient
import AffineTildePullback
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Pullback of an actual marked affine quotient -/
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.AffineSheafQuotient
open AffineSheaves
set_option backward.isDefEq.respectTransparency false

variable {R S : CommRingCat} (f : R ⟶ S) {M : ModuleCat R} (N : Submodule R M)

/-- The extended kernel as a submodule of the scalar extension of the source. -/
def extendedKernel : Submodule S ((ModuleCat.extendScalars f.hom).obj M) :=
  letI := f.hom.toAlgebra
  N.baseChange S

private theorem extend_mkQ_ker :
    LinearMap.ker ((ModuleCat.extendScalars f.hom).map (ModuleCat.ofHom N.mkQ)).hom =
      extendedKernel f N := by
  let := f.hom.toAlgebra
  ext x
  exact SetLike.ext_iff.mp (lTensor_mkQ S N) x

private def extendedQuotientEquiv :
    (((ModuleCat.extendScalars f.hom).obj M) ⧸ extendedKernel f N) ≃ₗ[S]
      (ModuleCat.extendScalars f.hom).obj (ModuleCat.of R (M ⧸ N)) :=
  letI := f.hom.toAlgebra
  let p := (ModuleCat.extendScalars f.hom).map (ModuleCat.ofHom N.mkQ)
  let h : Function.Surjective p := LinearMap.lTensor_surjective S N.mkQ_surjective
  (Submodule.quotEquivOfEq _ _ (extend_mkQ_ker f N).symm).trans
    (p.hom.quotKerEquivOfSurjective h)

private theorem extend_mkQ_marked :
    ModuleCat.ofHom (extendedKernel f N).mkQ ≫ (extendedQuotientEquiv f N).toModuleIso.hom =
      (ModuleCat.extendScalars f.hom).map (ModuleCat.ofHom N.mkQ) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let := f.hom.toAlgebra
  let p := (ModuleCat.extendScalars f.hom).map (ModuleCat.ofHom N.mkQ)
  let h : Function.Surjective p := LinearMap.lTensor_surjective S N.mkQ_surjective
  change p.hom.quotKerEquivOfSurjective h
    (Submodule.quotEquivOfEq _ _ (extend_mkQ_ker f N).symm (Submodule.Quotient.mk x)) = p x
  rw [Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk p.hom h x

/-- The actual affine pullback of the canonical marked quotient is the quotient
by the extended kernel, with its marking transported along `tildePullback`. -/
theorem pullback_ofKernel :
    let P := ofKernel N
    let Q := ofKernel (extendedKernel f N)
    let F := Scheme.Modules.pullback (Spec.map f)
    ∃ E : Q.target ≅ F.obj P.target,
      (tildePullback f).hom.app M ≫ Q.hom ≫ E.hom = F.map P.hom := by
  intro P Q F
  let T := tildePullback f
  let H := (tilde.functor S).mapIso (extendedQuotientEquiv f N).toModuleIso
  refine ⟨H ≪≫ (T.app (ModuleCat.of R (M ⧸ N))).symm, ?_⟩
  change T.hom.app M ≫ (tilde.functor S).map (ModuleCat.ofHom (extendedKernel f N).mkQ) ≫
    (tilde.functor S).map (extendedQuotientEquiv f N).toModuleIso.hom ≫
    T.inv.app (ModuleCat.of R (M ⧸ N)) = F.map ((tilde.functor R).map (ModuleCat.ofHom N.mkQ))
  rw [← Functor.map_comp_assoc, extend_mkQ_marked]
  have h := T.hom.naturality (ModuleCat.ofHom N.mkQ)
  change F.map ((tilde.functor R).map (ModuleCat.ofHom N.mkQ)) ≫
      T.hom.app (ModuleCat.of R (M ⧸ N)) = T.hom.app M ≫
        (tilde.functor S).map ((ModuleCat.extendScalars f.hom).map (ModuleCat.ofHom N.mkQ)) at h
  rw [← Category.assoc, ← h, Category.assoc, T.hom_inv_id_app]
  exact Category.comp_id _

end HilbertQuarter.AffineSheafQuotient
