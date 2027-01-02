import PresentedQuotRelativeClasses
import RelativeQuotPrincipalFrameComparisonGoal

/-! # Ambient marked agreement from a principal overlap -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest Overlap PolyModule RelativeQuotRestriction SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e : ℕ} {N : X.Modules}
    (U V : FramedModel (q := q) N r e)

local notation "Y" => pullback (Spec.algebraMap K B) q
local notation "E" => Functor.obj (Scheme.Modules.pullback (pullback.snd (Spec.algebraMap K B) q)) N
local notation "π" => pullback.fst (Spec.algebraMap K B) q

/-- Both affine presentations of a common principal ambient open have the
same range in the base-changed ambient scheme. -/
theorem baseChangePrincipalMap_opensRange {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h) :
    (U.baseChangePrincipalMap (A := B) g).opensRange =
      (V.baseChangePrincipalMap (A := B) h).opensRange := by
  let T := principalAmbientTransition (A := B)
    (U.toAmbientModel.principalAlgEquiv V.toAmbientModel H)
  let _ : IsIso (CommRingCat.ofHom T.toRingHom) := T.toRingEquiv.toCommRingCatIso.isIso_hom
  let _ : IsIso (spec T.toRingHom) := by
    unfold spec
    infer_instance
  have hc : spec T.toRingHom ≫ U.baseChangePrincipalMap (A := B) g =
      V.baseChangePrincipalMap (A := B) h := U.baseChangePrincipalMap_transition (A := B) V H
  refine (Scheme.Hom.opensRange_comp_of_isIso (spec T.toRingHom)
    (U.baseChangePrincipalMap (A := B) g)).symm.trans ?_
  apply TopologicalSpace.Opens.ext
  exact congrArg (fun f : affine (LocalizedTest V.J h B) ⟶ Y => Set.range f) hc

set_option maxHeartbeats 800000 in
/-- Families with support inside the common principal open are isomorphic
as ambient marked quotients if their restricted frames and localized
polynomial kernels agree. -/
theorem principalOverlap_same_of_frame {n : ℕ} {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)
    (hframe : U.PrincipalOverlapFrameGoal (B := B) V H)
    (i : Index U.a e n) (j : Index V.a e n)
    (u : PresentedChart i U.J →ₐ[K] B) (v : PresentedChart j V.J →ₐ[K] B)
    (hu : IsUnit (u (principalSupportDet i U.J g)))
    (hv : IsUnit (v (principalSupportDet j V.J h)))
    (hker : supportedKernel j V.J h v hv =
      principalTransitionKernel (U.toAmbientModel.principalAlgEquiv V.toAmbientModel H)
        (mapFrame (U.toAmbientModel.principalAlgEquiv V.toAmbientModel H).toAlgHom
          (U.principalFrameTransition V H)) (supportedKernel i U.J g u hu))
    (P Q : MarkedRelativeQuotPresentation π E n)
    (hP : (P.supportIdeal.support : Set ↥(Y : Scheme.{0})) ⊆ (U.baseChangePrincipalMap (A := B) g).opensRange)
    (hQ : (Q.supportIdeal.support : Set ↥(Y : Scheme.{0})) ⊆ (V.baseChangePrincipalMap (A := B) h).opensRange)
    (hPu : HasPresentedChartMark U.J (U.baseChangeAmbientMap B) π
      (U.baseChangeAmbientTildeFrame B) (affinePresentedChartPoint i U.J u) P)
    (hQv : HasPresentedChartMark V.J (V.baseChangeAmbientMap B) π
      (V.baseChangeAmbientTildeFrame B) (affinePresentedChartPoint j V.J v) Q) :
    P.Same Q := by
  obtain ⟨a, ha⟩ := hPu
  obtain ⟨a', ha'⟩ := hQv
  obtain ⟨d, hd⟩ := U.principalMarkedRestriction_same_of_frame V H hframe
    i j u v hu hv hker P.hom Q.hom a a' ha ha'
  have hP' : (P.supportIdeal.support : Set ↥(Y : Scheme.{0})) ⊆ (V.baseChangePrincipalMap (A := B) h).opensRange := by
    rw [← U.baseChangePrincipalMap_opensRange (B := B) V H]
    exact hP
  exact MarkedRelativeQuotPresentation.same_of_marked_restriction
    (V.baseChangePrincipalMap (A := B) h) P Q hP' hQ d hd

end HilbertQuarter.QuotScheme.FramedModel
