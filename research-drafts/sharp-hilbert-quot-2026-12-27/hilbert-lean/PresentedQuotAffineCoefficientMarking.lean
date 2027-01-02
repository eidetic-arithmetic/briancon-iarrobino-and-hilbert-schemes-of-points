import AffineFreeKernelPullback
import PresentedQuotRelativeFamily

/-! # Marked pullback of a presented affine Quot point -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme

open AffineSheafQuotient PolyModule SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {m e n : ℕ}
    (J : Ideal (Pol K m)) (β : A →ₐ[K] B)

local notation "D" => Pol K m ⧸ J
local notation "R₀" => CommRingCat.of (A ⊗[K] D)
local notation "R₁" => CommRingCat.of (B ⊗[K] D)
local notation "f" => CommRingCat.ofHom (AlgHom.toRingHom (coefficientMap (S := D) β))
local notation "F" => Scheme.Modules.pullback (Spec.map f)
local notation "P₀" => ModuleCat.of R₀ (Fin e → R₀)
local notation "P₁" => ModuleCat.of R₁ (Fin e → R₁)

/-- Changing the coefficients of an arbitrary affine presented point
pulls back its marked quotient sheaf on the affine tensor-spectrum chart. -/
theorem presentedAffineMarkedFamily_changeCoefficients
    (u : AffinePresentedPoints (A := A) (e := e) (n := n) J) :
    let P := presentedAffineMarkedFamily J u
    let Q := presentedAffineMarkedFamily J (changeAffinePresentedPoint J β u)
    ∃ a : (F).obj P.target ≅ Q.target,
      (F).map P.hom ≫ a.hom = (freeTildePullback f e).hom ≫ Q.hom := by
  intro P Q
  let W := kernelEquiv P₀ (presentedAffineSheafPoints J u).val
  let W' := kernelEquiv P₁ (presentedAffineSheafPoints J (changeAffinePresentedPoint J β u)).val
  have hW := presentedAffineSheafPoints_natural J β u
  change W' = Submodule.span R₁ ((fun v : Fin e → R₀ => (f).hom ∘ v) '' (W : Set _)) at hW
  change ∃ a : (F).obj (ofKernel W).target ≅ (ofKernel W').target,
    (F).map (ofKernel W).hom ≫ a.hom = (freeTildePullback f e).hom ≫ (ofKernel W').hom
  rw [hW]
  exact pullback_ofFreeKernel f e W

end HilbertQuarter.QuotScheme
