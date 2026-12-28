import PresentedQuotRelativeFamily
import RelativeQuotFramedAffineBaseChange

/-! # Marked families on the base change of the actual framed ambient scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest PolyModule RelativeQuotRestriction

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e n : ℕ} {N : X.Modules} (A : FramedModel (q := q) N r e)
    (B : Type) [CommRing B] [Algebra K B]

local notation "Y" => pullback (Spec.algebraMap K B) q
local notation "E" => Functor.obj (Scheme.Modules.pullback (pullback.snd (Spec.algebraMap K B) q)) N

/-- A point of a framed Quot model over an affine test gives a marked
relative family on the actual base-changed ambient scheme. The family
restricts to the represented quotient with the original frame. -/
theorem affinePoint_hasRelativeFamily [IsSeparated q] [SheafOfModules.IsQuasicoherent E]
    (hE : ∀ W : Scheme.affineOpens Y, Module.Finite Γ(Y, W) Γ(E, W))
    (u : AffinePresentedPoints (A := B) (e := e) (n := n) A.J) :
    ∃ (Q : Scheme.Modules Y) (p : E ⟶ Q), Epi p ∧
      IsRelativeQuotFamily (pullback.fst (Spec.algebraMap K B) q) Q n ∧
      ∃ a : Q.restrict (A.baseChangeAmbientMap B) ≅ (presentedAffineMarkedFamily A.J u).target,
        (Scheme.Modules.restrictFunctor (A.baseChangeAmbientMap B)).map p ≫ a.hom =
          (A.baseChangeAmbientTildeFrame B).hom ≫ (presentedAffineMarkedFamily A.J u).hom := by
  exact presentedAffineMarkedFamily_extends A.J u (A.baseChangeAmbientMap B)
    (pullback.fst (Spec.algebraMap K B) q) (A.baseChangeAmbientMap_over B) hE
    (A.baseChangeAmbientTildeFrame B)

end HilbertQuarter.QuotScheme.FramedModel
