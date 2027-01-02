import AffineFreeFramePullback
import AffineMarkedFramePullback

/-! # The transition matrix of an actual affine sheaf marking -/

noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped Matrix

namespace HilbertQuarter.SmoothJets

open AffineSheafQuotient

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type} [CommRing R] {e : ℕ} {M : (Spec (CommRingCat.of R)).Modules}

local notation "RS" => CommRingCat.of R
local notation "P" => ModuleCat.of RS (Fin e → R)
local notation "L" => moduleSpecΓFunctor (R := RS)

private theorem affineFrameSection_coordinates (b : M ≅ SheafOfModules.free (Fin e))
    (x : Fin e → R) :
    (L).map ((piTildeFrame R e).hom ≫ b.inv) ((tilde.isoTop P).hom x) =
      (sectionsFrame b).equivFun.symm x := by
  let F : (Fin e → R) →ₗ[R] (L).obj M :=
    ((L).map ((piTildeFrame R e).hom ≫ b.inv)).hom.comp (tilde.isoTop P).hom.hom
  change F x = (sectionsFrame b).equivFun.symm x
  have hF : F = (sectionsFrame b).equivFun.symm.toLinearMap := by
    apply (Pi.basisFun R (Fin e)).ext
    intro j
    rw [Pi.basisFun_apply]
    change (L).map ((piTildeFrame R e).hom ≫ b.inv) ((tilde.isoTop P).hom (Pi.single j 1)) = _
    rw [← sectionsFrame_piTildeFrame]
    let w := freeSectionsBasis (S := R) (e := e) j
    change (L).map ((piTildeFrame R e).hom ≫ b.inv)
        ((L).map (piTildeFrame R e).inv w) = _
    rw [Functor.map_comp, ModuleCat.comp_apply]
    have he : (L).map (piTildeFrame R e).hom ((L).map (piTildeFrame R e).inv w) =
        w := Iso.inv_hom_id_apply ((L).mapIso (piTildeFrame R e)) _
    rw [he]
    change sectionsFrame b j = (sectionsFrame b).equivFun.symm (Pi.single j 1)
    simp [Basis.equivFun_symm_apply]
  exact LinearMap.congr_fun hF x

/-- The matrix of two actual free frames changes the affine tilde
marking from the first frame to the second. -/
theorem tildeFrameChange_sheafFrameTransition {A : Type} [CommRing A] [Algebra A R]
    (b c : M ≅ SheafOfModules.free (Fin e)) :
    b ≪≫ (piTildeFrame R e).symm ≪≫ tildeFrameChange (A := A) (sheafFrameTransition b c) =
      c ≪≫ (piTildeFrame R e).symm := by
  let H : (Fin e → R) ≃ₗ[R] (Fin e → R) :=
    markedTransitionVector (AlgEquiv.refl : R ≃ₐ[A] R) (sheafFrameTransition b c)
  have hH (x : Fin e → R) : H.symm x =
      (sectionsFrame b).equivFun ((sectionsFrame c).equivFun.symm x) := by
    let F := (sectionsFrame c).equivFun.symm.trans (sectionsFrame b).equivFun
    change LinearMap.toMatrix' F.toLinearMap *ᵥ x = F x
    exact LinearMap.toMatrix'_mulVec _ _
  apply Iso.ext_inv
  let J := tilde.adjunction (R := RS)
  apply (J.homEquiv P M).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change J.homEquiv P M ((tilde.functor RS).map H.symm.toModuleIso.hom ≫ (piTildeFrame R e).hom ≫
    b.inv) x = J.homEquiv P M ((piTildeFrame R e).hom ≫ c.inv) x
  rw [J.homEquiv_naturality_left, ModuleCat.comp_apply]
  simp only [Adjunction.homEquiv_unit]
  change (L).map ((piTildeFrame R e).hom ≫ b.inv) ((tilde.isoTop P).hom (H.symm x)) =
    (L).map ((piTildeFrame R e).hom ≫ c.inv) ((tilde.isoTop P).hom x)
  rw [affineFrameSection_coordinates, affineFrameSection_coordinates, hH,
    LinearEquiv.symm_apply_apply]

end HilbertQuarter.SmoothJets
