import RelativeQuotPrincipalMaps
import RelativeQuotAmbientRefinement
import QuotPrincipalTransitionRefinement

/-! # Scheme restriction for framed principal overlaps -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule SmoothJets

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e n : ℕ} {N : X.Modules} (A B : FramedModel (q := q) N r e)
    {g g' : Pol K A.a} {h h' : Pol K B.a}

theorem FramedModel.principalQuotIso_refine
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h)
    (H' : A.toAmbientModel.principal g' = B.toAmbientModel.principal h')
    (HA : PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g') ≤
      PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g))
    (HB : PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h') ≤
      PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h))
    (frame : mapFrame (principalAmbientRefine B.J HB) (A.overlapMatrix B H) = A.overlapMatrix B H') :
    (presentedConditions A.J).cutScheme.homOfLE (principalSupportOpen_mono (e := e) (n := n) A.J HA) ≫
        (A.principalQuotIso B H n).hom =
      (A.principalQuotIso B H' n).hom ≫
        (presentedConditions B.J).cutScheme.homOfLE (principalSupportOpen_mono (e := e) (n := n) B.J HB) :=
  principalSupportTransition_refine_of_ambient HA HB (A.overlapRingEquiv B H)
    (A.overlapRingEquiv B H') (A.overlapMatrix B H) (A.overlapMatrix B H')
    (A.toAmbientModel.principalAlgEquiv_refine B.toAmbientModel H H' HA HB) frame

end HilbertQuarter.QuotScheme
