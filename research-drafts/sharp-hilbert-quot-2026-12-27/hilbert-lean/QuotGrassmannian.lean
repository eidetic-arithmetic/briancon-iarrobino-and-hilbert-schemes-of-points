import PresentedQuotAffineEquivalence
import QuotGrassmannianBaseChange

/-! # Affine test description of the Grassmannian scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme
open AffineTest Monomial PolyModule QuotFunctor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {b q : ℕ}

/-- The actual scheme classifies Grassmannian points over every affine
coefficient algebra, including nonreduced algebras. -/
def grassmannianAffineEquiv :
    AffinePresentedPoints (A := A) (e := b) (n := q) (grassmannianIdeal K) ≃
      Module.Grassmannian A (A ⊗[K] (Fin b → K)) q :=
  (affinePresentedQuotientEquiv (grassmannianIdeal K)).trans grassmannianKernelEquiv

/-- The source Grassmannian point is obtained by evaluating its representing
polynomial kernel at zero. -/
theorem grassmannianAffineEquiv_toSubmodule
    (p : AffinePresentedPoints (A := A) (e := b) (n := q) (grassmannianIdeal K)) :
    (grassmannianAffineEquiv p).toSubmodule =
      ((affinePresentedQuotientEquiv (grassmannianIdeal K)) p).val.map
        (grassmannianEvaluate (K := K)) := rfl


/-- The Grassmannian equivalence is natural for every map of coefficient
algebras. -/
theorem grassmannianAffineEquiv_natural {B : Type} [CommRing B] [Algebra K B]
    (j : A →ₐ[K] B)
    (p : AffinePresentedPoints (A := A) (e := b) (n := q) (grassmannianIdeal K)) :
    grassmannianAffineEquiv (changeAffinePresentedPoint (grassmannianIdeal K) j p) =
      Module.Grassmannian.map j (grassmannianAffineEquiv p) := by
  apply Module.Grassmannian.ext
  change (grassmannianAffineEquiv (changeAffinePresentedPoint (grassmannianIdeal K) j p)).toSubmodule =
    (Module.Grassmannian.map j (grassmannianAffineEquiv p)).toSubmodule
  rw [grassmannianAffineEquiv_toSubmodule, affinePresentedQuotientEquiv_natural]
  exact grassmannianEvaluate_extend j _ _ (grassmannianAffineEquiv_toSubmodule p)

end HilbertQuarter.QuotScheme
