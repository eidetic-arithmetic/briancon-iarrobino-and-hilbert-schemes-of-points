import RelativeQuotFrames
import AffineSheafFrameRestriction
import SheafRestrictionIdentityFrame
import SmoothFrameNaturality

/-! # The actual pair of frames on the original common principal open -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest PolyModule SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e : ℕ} {N : X.Modules} (U V : FramedModel (q := q) N r e)
    {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)

private theorem otherPrincipalFrame_eq_pullTrivializationOn :
    U.otherPrincipalFrame V H =
      pullTrivializationOn (U.toAmbientModel.principalIso V.toAmbientModel H).hom
        (V.toAmbientModel.principalMap h) (U.toAmbientModel.principalMap g)
        (U.toAmbientModel.principalIso_hom_fac V.toAmbientModel H).symm (V.principalFrame h) := by
  unfold FramedModel.otherPrincipalFrame pullTrivializationOn pullTrivialization restrictTrivialization
  rw [restrictFunctorCongr_eqToIso]

/-- In the original principal spectrum of the second chart, its actual
frame and the transported first frame have the prescribed overlap matrix. -/
theorem principalFrameTransition_on_other :
    let j := U.toAmbientModel.principalMap g
    let k := V.toAmbientModel.principalMap h
    let t := (U.toAmbientModel.principalIso V.toAmbientModel H).inv
    let ht : k = t ≫ j := (U.toAmbientModel.principalIso_inv_fac V.toAmbientModel H).symm
    sheafFrameTransition (pullTrivializationOn t j k ht (U.principalFrame g)) (V.principalFrame h) =
      mapFrame (U.toAmbientModel.principalAlgEquiv V.toAmbientModel H).toAlgHom
        (U.principalFrameTransition V H) := by
  intro j k t ht
  let s := (U.toAmbientModel.principalIso V.toAmbientModel H).hom
  let a := U.principalFrame g
  let b := U.otherPrincipalFrame V H
  let c := V.principalFrame h
  let E := U.toAmbientModel.principalIso V.toAmbientModel H
  have he : t ≫ s = 𝟙 _ := E.inv_hom_id
  have hk : k = (t ≫ s) ≫ k := by rw [he, Category.id_comp]
  have hb : b = pullTrivializationOn s k j
      (U.toAmbientModel.principalIso_hom_fac V.toAmbientModel H).symm c :=
    otherPrincipalFrame_eq_pullTrivializationOn U V H
  have h' : pullTrivializationOn t j k ht b = c := by
    calc
      _ = pullTrivializationOn (t ≫ s) k k hk c := by
        rw [hb]
        exact pullTrivializationOn_comp t s k k j ht
          (U.toAmbientModel.principalIso_hom_fac V.toAmbientModel H).symm c
      _ = pullTrivializationOn (𝟙 _) k k (Category.id_comp k).symm c :=
        pullTrivializationOn_congr he k k hk _ c
      _ = c := pullTrivializationOn_id k c
  change sheafFrameTransition (pullTrivializationOn t j k ht a) c = _
  rw [← h']
  let d := (Scheme.Modules.restrictFunctorCongr ht).app N ≪≫
    (Scheme.Modules.restrictFunctorComp t j).app N
  change sheafFrameTransition (d ≪≫ restrictTrivialization t a) (d ≪≫ restrictTrivialization t b) = _
  rw [sheafFrameTransition_precomp]
  let F := U.toAmbientModel.principalAlgEquiv V.toAmbientModel H
  let f := CommRingCat.ofHom F.toRingHom
  let _ : IsIso f := inferInstanceAs (IsIso F.toRingEquiv.toCommRingCatIso.hom)
  have hf : t = Spec.map f := (U.toAmbientModel.principalAlgEquiv_spec V.toAmbientModel H).symm
  have hT (t' : _ ⟶ _) [IsOpenImmersion t'] (ht' : t' = Spec.map f) :
      sheafFrameTransition (restrictTrivialization t' a) (restrictTrivialization t' b) =
        Units.map f.hom.mapMatrix.toMonoidHom (sheafFrameTransition a b) := by
    subst t'
    exact (sheafFrameTransition_restrict f a b).symm
  exact hT t hf

end HilbertQuarter.QuotScheme.FramedModel
