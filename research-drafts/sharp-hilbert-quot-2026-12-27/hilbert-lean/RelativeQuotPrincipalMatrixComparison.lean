import AffineFrameMarking
import RelativeQuotPrincipalFrameComparisonGoal

/-! # Reduction of the principal marking comparison to its frame matrix -/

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

/-- To check that the two actual principal markings are related by the
algebraic transition, it suffices to identify their matrix of sheaf frames. -/
theorem principalOverlapFrameGoal_of_sheafFrameTransition {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)
    (hm : let F := U.toAmbientModel.principalAlgEquiv V.toAmbientModel H
          let G := mapFrame F.toAlgHom (U.principalFrameTransition V H)
          let T := principalAmbientTransition (A := B) F
          let f := CommRingCat.ofHom T.toRingHom
          let j := U.baseChangePrincipalMap (A := B) g
          let k := V.baseChangePrincipalMap (A := B) h
          let Z := restrictFunctorIsoPullbackComp (Spec.map f) j k
            (U.baseChangePrincipalMap_transition (A := B) V H)
          let P := Scheme.Modules.pullback (Spec.map f)
          let α := Z.app E ≪≫ P.mapIso (U.baseChangePrincipalTildeFrame (B := B) g) ≪≫
            freeTildePullback f e
          let β := V.baseChangePrincipalTildeFrame (B := B) h
          let I := piTildeFrame (LocalizedTest V.J h B) e
          sheafFrameTransition (α ≪≫ I) (β ≪≫ I) =
            HilbertQuarter.QuotScheme.principalFrameTransition (A := B) G) :
    U.PrincipalOverlapFrameGoal (B := B) V H := by
  let F := U.toAmbientModel.principalAlgEquiv V.toAmbientModel H
  let G := mapFrame F.toAlgHom (U.principalFrameTransition V H)
  let T := principalAmbientTransition (A := B) F
  let f := CommRingCat.ofHom T.toRingHom
  let j := U.baseChangePrincipalMap (A := B) g
  let k := V.baseChangePrincipalMap (A := B) h
  let Z := restrictFunctorIsoPullbackComp (Spec.map f) j k
    (U.baseChangePrincipalMap_transition (A := B) V H)
  let P := Scheme.Modules.pullback (Spec.map f)
  let α := Z.app E ≪≫ P.mapIso (U.baseChangePrincipalTildeFrame (B := B) g) ≪≫
    freeTildePullback f e
  let β := V.baseChangePrincipalTildeFrame (B := B) h
  let I := piTildeFrame (LocalizedTest V.J h B) e
  let G' := HilbertQuarter.QuotScheme.principalFrameTransition (A := B) G
  change sheafFrameTransition (α ≪≫ I) (β ≪≫ I) = G' at hm
  have hchange := tildeFrameChange_sheafFrameTransition (A := B) (α ≪≫ I) (β ≪≫ I)
  rw [hm] at hchange
  change Z.app E ≪≫ P.mapIso (U.baseChangePrincipalTildeFrame (B := B) g) ≪≫
    freeTildePullback f e ≪≫ tildeFrameChange (A := B) G' = β
  simpa only [α, I, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl] using hchange

end HilbertQuarter.QuotScheme.FramedModel
