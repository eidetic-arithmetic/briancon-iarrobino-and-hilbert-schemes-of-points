import RelativeQuotOverlapGluing
import QuotPrincipalTransition

/-! # Normalized principal tests of the full overlap -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest Overlap PolyModule

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e n : ℕ} {N : X.Modules}
    (U V : FramedModel (q := q) N r e)

/-- The normalized target point is the image of the source point under the
actual full-overlap isomorphism on their common principal support open. -/
theorem principalSupportRealize_overlapIso
    {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)
    (i : Index U.a e n) (j : Index V.a e n)
    (p : PrincipalTransitionSource i j (U.overlapRingEquiv V H) (U.overlapMatrix V H) B) :
    (principalSupportRealize U.J g i p.val ≫
      (U.toAmbientModel.scheme (e := e) (n := n)).homOfLE
        (U.principalSupportOpen_le_overlap V n H)) ≫ (U.overlapIso V n).hom =
      principalSupportRealize V.J h j
        (principalTransitionPoints i j (U.overlapRingEquiv V H) (U.overlapMatrix V H) p).val ≫
          (V.toAmbientModel.scheme (e := e) (n := n)).homOfLE
            (V.principalSupportOpen_le_overlap U n H.symm) := by
  rw [Category.assoc, U.overlapIso_hom_principal V n H, ← Category.assoc]
  exact congrArg (fun z => z ≫ (V.toAmbientModel.scheme (e := e) (n := n)).homOfLE
    (V.principalSupportOpen_le_overlap U n H.symm))
    (principalSupportTransition_realize (U.overlapRingEquiv V H) (U.overlapMatrix V H) i j p)

end HilbertQuarter.QuotScheme.FramedModel
