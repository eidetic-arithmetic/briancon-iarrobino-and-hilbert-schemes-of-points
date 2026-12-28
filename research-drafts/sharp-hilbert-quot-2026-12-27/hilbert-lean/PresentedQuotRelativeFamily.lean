import PresentedQuotAffineSheaf
import RelativeQuotAffineFamilyConstruction
import Mathlib.RingTheory.FiniteStability

/-! # The relative family of an affine test of the presented Quot scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 350000

namespace HilbertQuarter.QuotScheme

open AffineSheafQuotient PolyModule RelativeQuotRestriction

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
    (J : Ideal (Pol K m))

local notation "S" => A ⊗[K] (Pol K m ⧸ J)
local notation "R" => CommRingCat.of S
local notation "P" => ModuleCat.of R (Fin e → S)

/-- The marked quotient on the affine ambient represented by an affine
test of the presented Quot scheme. -/
def presentedAffineMarkedFamily (u : AffinePresentedPoints (A := A) (e := e) (n := n) J) :
    Presentation P :=
  ofKernel (kernelEquiv P (presentedAffineSheafPoints J u).val)

/-- An affine test point of a presented chart gives an actual marked
relative family in a separated ambient scheme with the stated affine frame.
Restriction recovers the represented marked quotient. -/
theorem presentedAffineMarkedFamily_extends
    (u : AffinePresentedPoints (A := A) (e := e) (n := n) J)
    {X : Scheme} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A)) [IsSeparated f]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A S)))
    {E : X.Modules} [E.IsQuasicoherent]
    (hE : ∀ W : X.affineOpens, Module.Finite Γ(X, W) Γ(E, W))
    (b : E.restrict j ≅ tilde P) :
    ∃ (Q : X.Modules) (p : E ⟶ Q), Epi p ∧ IsRelativeQuotFamily f Q n ∧
      ∃ a : Q.restrict j ≅ (presentedAffineMarkedFamily J u).target,
        (Scheme.Modules.restrictFunctor j).map p ≫ a.hom =
          b.hom ≫ (presentedAffineMarkedFamily J u).hom := by
  let _ := ChartRing.varType m
  let _ : Algebra.FiniteType K (Pol K m ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K J) Ideal.Quotient.mk_surjective
  let W := kernelEquiv P (presentedAffineSheafPoints J u).val
  let V := ModuleCat.of R ((Fin e → S) ⧸ W)
  have h := (presentedAffineSheafPoints J u).property
  let _ : Module.Finite A V := h.1
  let _ : Module.Projective A V := h.2.1
  let _ : Epi (presentedAffineMarkedFamily J u).hom := (presentedAffineMarkedFamily J u).epi
  let p := b.hom ≫ (presentedAffineMarkedFamily J u).hom
  let _ : Epi p := inferInstanceAs (Epi (b.hom ≫ (presentedAffineMarkedFamily J u).hom))
  exact exists_marked_relativeQuotFamily_of_affine V n h.2.2 j f hj hE p

end HilbertQuarter.QuotScheme
