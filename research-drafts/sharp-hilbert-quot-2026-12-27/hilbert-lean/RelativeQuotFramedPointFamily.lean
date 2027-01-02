import PresentedQuotRelativeFamily
import RelativeQuotFramedAffineBaseChange

/-! # Marked families on the base change of the actual framed ambient scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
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
local notation "R" => CommRingCat.of (B ⊗[K] (Pol K A.a ⧸ A.J))
local notation "P" => ModuleCat.of R (Fin e → R)

/-- The ambient family of a framed point is carried by the original
annihilator subscheme inside the base-changed framed open. -/
theorem affinePoint_hasRelativeFamily_on_annihilator
    [IsSeparated q] [SheafOfModules.IsQuasicoherent E]
    (hE : ∀ W : Scheme.affineOpens Y, Module.Finite Γ(Y, W) Γ(E, W))
    (u : AffinePresentedPoints (A := B) (e := e) (n := n) A.J) :
    let V := ModuleCat.of R
      ((Fin e → R) ⧸ AffineSheafQuotient.kernelEquiv P (presentedAffineSheafPoints A.J u).val)
    let k := annihilatorSupportι V ≫ A.baseChangeAmbientMap B
    let Q := (Scheme.Modules.pushforward k).obj (tilde (annihilatorSupportModule V))
    IsClosedImmersion k ∧
      ∃ p : E ⟶ Q, Epi p ∧ IsRelativeQuotFamily (pullback.fst (Spec.algebraMap K B) q) Q n ∧
        ∃ a : Q.restrict (A.baseChangeAmbientMap B) ≅ (presentedAffineMarkedFamily A.J u).target,
          (Scheme.Modules.restrictFunctor (A.baseChangeAmbientMap B)).map p ≫ a.hom =
            (A.baseChangeAmbientTildeFrame B).hom ≫ (presentedAffineMarkedFamily A.J u).hom :=
  presentedAffineMarkedFamily_extends_on_annihilator A.J u (A.baseChangeAmbientMap B)
    (pullback.fst (Spec.algebraMap K B) q) (A.baseChangeAmbientMap_over B) hE
    (A.baseChangeAmbientTildeFrame B)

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

/-- A marked family carried by the base-changed framed open recovers an
affine point of that framed Quot model. -/
theorem affinePoint_of_supportedRelativeFamily
    {Q : Scheme.Modules Y} (p : E ⟶ Q) [Epi p]
    (hQ : IsRelativeQuotFamily (pullback.fst (Spec.algebraMap K B) q) Q n)
    (C : Set ↥(Y : Scheme.{0})) (hC : IsClosed C)
    (hinside : C ⊆ ((A.baseChangeAmbientMap B).opensRange : Set ↥(Y : Scheme.{0})))
    (hzero : VanishesOn Q ⟨Cᶜ, hC.isOpen_compl⟩) :
    ∃ u : AffinePresentedPoints (A := B) (e := e) (n := n) A.J,
      ∃ a : Q.restrict (A.baseChangeAmbientMap B) ≅ (presentedAffineMarkedFamily A.J u).target,
        (Scheme.Modules.restrictFunctor (A.baseChangeAmbientMap B)).map p ≫ a.hom =
          (A.baseChangeAmbientTildeFrame B).hom ≫ (presentedAffineMarkedFamily A.J u).hom := by
  exact presentedAffineMarkedFamily_of_supportedEpimorphism A.J (A.baseChangeAmbientMap B)
    (pullback.fst (Spec.algebraMap K B) q) (A.baseChangeAmbientMap_over B)
    p hQ C hC hinside hzero (A.baseChangeAmbientTildeFrame B)

end HilbertQuarter.QuotScheme.FramedModel
