import RelativeQuotFrames
import SmoothFrameNaturality
import QuotPrincipalTransition

/-! # Quot chart transitions for genuine framed ambient opens -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule SmoothJets Overlap

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e n : ℕ} {N : X.Modules} (A B : FramedModel (q := q) N r e)
    {g : Pol K A.a} {h : Pol K B.a}
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h)

abbrev FramedModel.overlapRingEquiv : PrincipalAmbient A.J g ≃ₐ[K] PrincipalAmbient B.J h :=
  A.toAmbientModel.principalAlgEquiv B.toAmbientModel H

/-- The new frame expressed in the transported old frame. -/
def FramedModel.overlapMatrix : (Matrix (Fin e) (Fin e) (PrincipalAmbient B.J h))ˣ :=
  mapFrame (A.overlapRingEquiv B H).toAlgHom (A.principalFrameTransition B H)

def FramedModel.quotBasisDet (i : Index A.a e n) (j : Index B.a e n) :
    SupportedChart i A.J g :=
  principalTransitionDet i j (A.overlapRingEquiv B H) (A.overlapMatrix B H)

/-- The actual normalized chart morphism on the determinant open cut out
by the new word basis. -/
def FramedModel.principalQuotChartMap (i : Index A.a e n) (j : Index B.a e n) :
    basic (A.quotBasisDet B H i j) ⟶ principalSupportPatch j B.J h :=
  principalTransitionMorphism i j (A.overlapRingEquiv B H) (A.overlapMatrix B H)

/-- The principal support opens of two actual framed ambient charts are
isomorphic by restricting the quotient and changing its coordinates. -/
def FramedModel.principalQuotIso (n : ℕ) :
    (principalSupportOpen (e := e) (n := n) A.J g : Scheme) ≅
      (principalSupportOpen (e := e) (n := n) B.J h : Scheme) :=
  principalSupportTransitionIso (A.overlapRingEquiv B H) (A.overlapMatrix B H)
end HilbertQuarter.QuotScheme
