import SmoothAffineGeometricBounds
import HilbertScheme

/-! # Rank one on a presented smooth affine scheme -/
noncomputable section
open AlgebraicGeometry
open scoped TensorProduct
namespace HilbertQuarter.HilbertScheme
open PolyModule QuotScheme

variable {K F S : Type} [Field K] [Field F] [Algebra K F] [CommRing S] [Algebra K S]

abbrev AffineIdealPoint (K S F : Type) [Field K] [CommRing S] [Algebra K S]
    [Field F] [Algebra K F] (n : ℕ) :=
  {J : Ideal (F ⊗[K] S) // Module.Finite F ((F ⊗[K] S) ⧸ J) ∧
    Module.finrank F ((F ⊗[K] S) ⧸ J) = n}

/-- Rank-one kernels are ideals of the actual base-changed
coordinate algebra, with the same colength. -/
def presentedHilbertKernels (n : ℕ) :
    SmoothJets.AffineKernelPoint K S 1 n F ≃
      AffineIdealPoint K S F n := by
  let E : (Fin 1 → F ⊗[K] S) ≃ₗ[F ⊗[K] S] F ⊗[K] S :=
    LinearEquiv.funUnique (Fin 1) _ _
  refine (Submodule.orderIsoMapComap E).toEquiv.subtypeEquiv fun N => ?_
  let u := (Submodule.Quotient.equiv N (Submodule.orderIsoMapComap E N) E rfl).restrictScalars F
  exact and_congr ⟨fun _ => Module.Finite.equiv u,fun _ => Module.Finite.equiv u.symm⟩
    (u.finrank_eq ▸ Iff.rfl)

def presentedFieldIdeals {m n : ℕ} (J : Ideal (Pol K m)) :
    FieldPointDimension.Points (presentedConditions (e := 1) (n := n) J).cutBase F ≃
      AffineIdealPoint K (Pol K m ⧸ J) F n :=
  ((presentedRepresents J).point F).trans (presentedHilbertKernels n)

/-- The sharp smooth affine Hilbert bound with the rank-one coefficient. -/
theorem smooth_presented_dimension_bounds {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      ∀ (K : Type) [Field K] (m : ℕ) (J : Ideal (Pol K m))
        [Nontrivial (Pol K m ⧸ J)]
        [SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K m ⧸ J))],
        (↑⌈(1-ε)*Mesh.affineLeadingDimension r 1 n⌉₊ : WithBot ℕ∞) ≤
          topologicalKrullDim (presentedConditions (e := 1) (n := n) J).cutScheme ∧
        topologicalKrullDim (presentedConditions (e := 1) (n := n) J).cutScheme ≤
          ↑⌊(1+ε)*Mesh.affineLeadingDimension r 1 n⌋₊ := by
  obtain ⟨C,hC⟩ := QuotScheme.smooth_presented_dimension_bounds_nontrivial hr hε
  exact ⟨C,fun n hn => hC 1 n one_pos (by simpa using hn)⟩
end HilbertQuarter.HilbertScheme
