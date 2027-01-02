import AffineMarkedRestrictionComparison
import PresentedQuotAffineLocalizedMarking
import RelativeQuotPrincipalBaseChange

/-! # The frame comparison needed on an actual common principal open -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineSheafQuotient AffineTest PolyModule SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e : ℕ} {N : X.Modules}
    (U V : FramedModel (q := q) N r e)

local notation "E" => Functor.obj (Scheme.Modules.pullback (pullback.snd (Spec.algebraMap K B) q)) N

/-- The source marking recovered by restricting the actual chart family
to a principal ambient open. -/
def baseChangePrincipalTildeFrame (g : Pol K U.a) :
    (E).restrict (U.baseChangePrincipalMap (A := B) g) ≅
      tilde (ModuleCat.of (CommRingCat.of (LocalizedTest U.J g B))
        (Fin e → LocalizedTest U.J g B)) :=
  let i := Spec.map (affineSheafLocalizationHom (A := B) U.J g)
  let j := U.baseChangeAmbientMap B
  let k := U.baseChangePrincipalMap (A := B) g
  let P := Scheme.Modules.pullback i
  (Scheme.Modules.restrictFunctorIsoPullback k).app E ≪≫
    ((Scheme.Modules.pullbackComp i j).app E).symm ≪≫
    P.mapIso (((Scheme.Modules.restrictFunctorIsoPullback j).app E).symm ≪≫
      U.baseChangeAmbientTildeFrame B) ≪≫
    freeTildePullback (affineSheafLocalizationHom (A := B) U.J g) e

/-- The precise compatibility of the source markings required to
apply the marked kernel transition on the actual common principal open. -/
def PrincipalOverlapFrameGoal {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h) : Prop :=
  let F := U.toAmbientModel.principalAlgEquiv V.toAmbientModel H
  let G := mapFrame F.toAlgHom (U.principalFrameTransition V H)
  let T := principalAmbientTransition (A := B) F
  let f := CommRingCat.ofHom T.toRingHom
  let j := U.baseChangePrincipalMap (A := B) g
  let k := V.baseChangePrincipalMap (A := B) h
  let Z := restrictFunctorIsoPullbackComp (Spec.map f) j k
    (U.baseChangePrincipalMap_transition (A := B) V H)
  let P := Scheme.Modules.pullback (Spec.map f)
  Z.app E ≪≫ P.mapIso (U.baseChangePrincipalTildeFrame (B := B) g) ≪≫
      freeTildePullback f e ≪≫
      tildeFrameChange (A := B) (HilbertQuarter.QuotScheme.principalFrameTransition (A := B) G) =
    V.baseChangePrincipalTildeFrame (B := B) h

open Overlap

/-- The local marked comparison of the actual restricted quotient maps
follows from the source-frame comparison and the principal kernel transition. -/
theorem principalMarkedRestriction_same_of_frame {n : ℕ}
    {g : Pol K U.a} {h : Pol K V.a}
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
    {Q Q' : (pullback (Spec.algebraMap K B) q).Modules}
    (p : E ⟶ Q) (p' : E ⟶ Q')
    (a : Q.restrict (U.baseChangeAmbientMap B) ≅
      (presentedAffineMarkedFamily U.J (affinePresentedChartPoint i U.J u)).target)
    (a' : Q'.restrict (V.baseChangeAmbientMap B) ≅
      (presentedAffineMarkedFamily V.J (affinePresentedChartPoint j V.J v)).target)
    (ha : (Scheme.Modules.restrictFunctor (U.baseChangeAmbientMap B)).map p ≫ a.hom =
      (U.baseChangeAmbientTildeFrame B).hom ≫
        (presentedAffineMarkedFamily U.J (affinePresentedChartPoint i U.J u)).hom)
    (ha' : (Scheme.Modules.restrictFunctor (V.baseChangeAmbientMap B)).map p' ≫ a'.hom =
      (V.baseChangeAmbientTildeFrame B).hom ≫
        (presentedAffineMarkedFamily V.J (affinePresentedChartPoint j V.J v)).hom) :
    let k := V.baseChangePrincipalMap (A := B) h
    ∃ d : Q.restrict k ≅ Q'.restrict k,
      (Scheme.Modules.restrictFunctor k).map p ≫ d.hom = (Scheme.Modules.restrictFunctor k).map p' := by
  intro k
  let F := U.toAmbientModel.principalAlgEquiv V.toAmbientModel H
  let G := mapFrame F.toAlgHom (U.principalFrameTransition V H)
  let T := principalAmbientTransition (A := B) F
  let G' := HilbertQuarter.QuotScheme.principalFrameTransition (A := B) G
  let W := supportedKernel i U.J g u hu
  obtain ⟨d, hd⟩ := supportedKernel_marks_ambient_restriction i U.J g u hu
    (U.baseChangeAmbientMap B) p (U.baseChangeAmbientTildeFrame B) a ha
  have hV := supportedKernel_marks_ambient_restriction j V.J h v hv
    (V.baseChangeAmbientMap B) p' (V.baseChangeAmbientTildeFrame B) a' ha'
  dsimp only at hV
  rw [hker] at hV
  obtain ⟨d', hd'⟩ := hV
  exact markedRestriction_same_of_frame T G' (U.baseChangePrincipalMap (A := B) g) k
    (U.baseChangePrincipalMap_transition (A := B) V H) p p' W
    (U.baseChangePrincipalTildeFrame (B := B) g) (V.baseChangePrincipalTildeFrame (B := B) h)
    d d' hd hd' hframe

end HilbertQuarter.QuotScheme.FramedModel
