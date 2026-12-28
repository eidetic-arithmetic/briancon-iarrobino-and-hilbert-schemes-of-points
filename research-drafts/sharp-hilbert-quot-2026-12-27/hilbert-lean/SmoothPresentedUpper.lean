import PresentedQuotientTensor
import SmoothAffineDescent
import MeshAffineBounds

/-! # The sharp upper bound on a standard-smooth affine scheme -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HilbertQuarter.QuotScheme
open PolyModule SmoothJets Mesh AffineTest

/-- The actual glued cut scheme represents finite affine kernels, with
the correct extension of the kernels over every field extension. -/
def presentedRepresents {K : Type} [Field K] {a e n : ℕ} (J : Ideal (Pol K a)) :
    RepresentsAffineKernels (S := Pol K a ⧸ J) (presentedConditions (e := e) (n := n) J).cutBase e n where
  point F _ _ := presentedTensorPoints (F := F) J
  natural _F _G _ _ _ _ j p := presentedTensorPoints_natural J j p

/-- The actual affine Quot scheme of a standard-smooth presented algebra
has the leading upper bound with the same uniform length-to-rank cutoff. -/
theorem standard_smooth_presented_upper {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (a : ℕ) (J : Ideal (Pol K a))
        [Algebra.IsStandardSmoothOfRelativeDimension r K (Pol K a ⧸ J)],
        topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme ≤
          ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C,hC⟩ := quot_support_upper_of_presentation (m := r-1) (by omega) hε
  refine ⟨C,?_⟩
  intro e n he hn K _ a J _
  let D := presentedConditions (e := e) (n := n) J
  let : Algebra.IsStandardSmoothOfRelativeDimension ((r-1)+1) K (Pol K a ⧸ J) := by
    rwa [show r-1+1 = r by omega]
  rw [affineLeadingDimension_eq (by omega) he]
  exact hC e n he hn K D.cutScheme D.cutBase D.cutPresentation
    (affine_quotientSupportDescent D.cutBase (presentedRepresents J))

end HilbertQuarter.QuotScheme
