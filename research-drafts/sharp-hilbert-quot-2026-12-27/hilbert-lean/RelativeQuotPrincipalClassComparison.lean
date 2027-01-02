import RelativeQuotPrincipalSupportedClasses
import RelativeQuotPrincipalMaps

/-! # Marked classes on a normalized principal transition -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest Overlap PolyModule RelativeQuotRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e n : ℕ} {N : X.Modules}
    (U V : FramedModel (q := q) N r e)

local notation "Y" => pullback (Spec.algebraMap K B) q
local notation "E" => Functor.obj (Scheme.Modules.pullback (pullback.snd (Spec.algebraMap K B) q)) N
local notation "π" => pullback.fst (Spec.algebraMap K B) q

private theorem baseChangePrincipalMap_le_ambient (g : Pol K U.a) :
    (U.baseChangePrincipalMap (A := B) g).opensRange ≤ (U.baseChangeAmbientMap B).opensRange := by
  rintro _ ⟨x, rfl⟩
  let v := Spec.map (affineSheafLocalizationHom (A := B) U.J g)
  exact ⟨v x, (Scheme.Hom.comp_apply v (U.baseChangeAmbientMap B) x).symm⟩

/-- For a test of the actual normalized principal transition, the source and
target chart classifications give the same ambient marked quotient class,
provided the restricted source frames are compatible. -/
theorem affinePointRelativeClassesEquiv_principalTransition_of_frame
    [IsSeparated q] [SheafOfModules.IsQuasicoherent E]
    (hE : ∀ W : Scheme.affineOpens Y, Module.Finite Γ(Y, W) Γ(E, W))
    {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)
    (hframe : U.PrincipalOverlapFrameGoal (B := B) V H)
    (i : Index U.a e n) (j : Index V.a e n)
    (p : PrincipalTransitionSource i j (U.overlapRingEquiv V H) (U.overlapMatrix V H) B) :
    let s := principalSupportPoints i U.J g p.val
    let t := principalSupportPoints j V.J h
      (principalTransitionPoints i j (U.overlapRingEquiv V H) (U.overlapMatrix V H) p).val
    (U.affinePointRelativeClassesEquiv B hE (affinePresentedChartPoint i U.J s.val)).val =
      (V.affinePointRelativeClassesEquiv B hE (affinePresentedChartPoint j V.J t.val)).val := by
  intro s t
  obtain ⟨P, hP, hPs⟩ := U.exists_principal_supported_normalizedMark hE g i s.val s.property
  obtain ⟨Q, hQ, hQt⟩ := V.exists_principal_supported_normalizedMark hE h j t.val t.property
  have hker : supportedKernel j V.J h t.val t.property =
      principalTransitionKernel (U.overlapRingEquiv V H) (U.overlapMatrix V H)
        (supportedKernel i U.J g s.val s.property) :=
    principalTransitionPoints_kernel i j (U.overlapRingEquiv V H) (U.overlapMatrix V H) p
  have hs := U.principalOverlap_same_of_frame V H hframe i j s.val t.val s.property t.property
    hker P Q hP hQ hPs hQt
  have hPs' := (presentedRelativeClassesEquiv_classOf_eq_iff U.J (U.baseChangeAmbientMap B) π
    (U.baseChangeAmbientMap_over B) (U.baseChangeAmbientTildeFrame B) hE _
    P (hP.trans (U.baseChangePrincipalMap_le_ambient g))).mpr hPs
  have hQt' := (presentedRelativeClassesEquiv_classOf_eq_iff V.J (V.baseChangeAmbientMap B) π
    (V.baseChangeAmbientMap_over B) (V.baseChangeAmbientTildeFrame B) hE _
    Q (hQ.trans (V.baseChangePrincipalMap_le_ambient h))).mpr hQt
  exact hPs'.trans (((MarkedRelativeQuotPresentation.classOf_eq_iff P Q).mpr hs).trans hQt'.symm)

end HilbertQuarter.QuotScheme.FramedModel
