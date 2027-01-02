import MeshGrassmannianSchemeMap
import PresentedQuotAffineInjectiveTest
import PresentedQuotAffineLocalizedKernel

/-! # Comparing the graph restriction on the localization -/

noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory Module

namespace HilbertQuarter.Mesh
open AffineTest ChartRing Overlap Monomial PolyModule QuotScheme
attribute [local instance] varType

variable {K A B M : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {b q m e : ℕ}
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [Module (Pol K m) M] [IsScalarTower K (Pol K m) M]
    (i : (Fin b → K) →ₗ[K] M) (hi : Function.Injective i)
    (hzero : ∀ j, (moduleCoordinates K M m j).comp i = 0)
    (p : (Fin e → Pol K m) →ₗ[Pol K m] M) (hp : Function.Surjective p)
    (J : Ideal (Pol K m)) (hJ : ∀ r ∈ J, ∀ z : M, r • z = 0)

local notation "n₀" => q + (finrank K M - finrank K (Fin b → K))

/-- Injective coefficient extension detects agreement of the Grassmannian map
with a normalized chart map on their common affine domain. -/
theorem grassmannianSocleFamilyMap_eq_chart_of_markedKernel
    (N : Grassmannian A (A ⊗[K] (Fin b → K)) q)
    (j : A →ₐ[K] B) (hj : Function.Injective j)
    (L : Index m e n₀) (f : PresentedChart L J →ₐ[K] A)
    (hker : presentedPolynomialKernel L J (j.comp f) =
      grassmannianMarkedKernel i hi hzero p (Grassmannian.map j N)) :
    let g : AffinePresentedPoints (A := A) (e := b) (n := q) (grassmannianIdeal K) :=
      grassmannianAffineEquiv.symm N
    g.val ≫ grassmannianSocleFamilyMap (q := q) i hi hzero p hp J hJ = presentedChartMap J L f := by
  let g : AffinePresentedPoints (A := A) (e := b) (n := q) (grassmannianIdeal K) :=
    grassmannianAffineEquiv.symm N
  let w := grassmannianMarkedPoint i hi hzero p J hJ hp N
  let z := affinePresentedChartPoint L J f
  have hconst : changeAffinePresentedPoint J j z = affinePresentedChartPoint L J (j.comp f) := by
    apply Subtype.ext
    change spec j.toRingHom ≫ presentedChartMap J L f = presentedChartMap J L (j.comp f)
    rw [presentedChartMap, presentedChartMap, ← Category.assoc]
    unfold spec
    rw [← Spec.map_comp]
    rfl
  have heq : changeAffinePresentedPoint J j w = changeAffinePresentedPoint J j z := by
    change changeAffinePresentedPoint J j (grassmannianMarkedPoint i hi hzero p J hJ hp N) = _
    rw [grassmannianMarkedPoint_natural, hconst]
    apply (affinePresentedQuotientEquiv J).injective
    have h := (affinePresentedQuotientEquiv J).apply_symm_apply
      (grassmannianMarkedPointKernel i hi hzero p J hJ hp
        (Grassmannian.map j N))
    apply Subtype.ext
    exact (congrArg Subtype.val h).trans
      (hker.symm.trans (affinePresentedChartPoint_kernel L J (j.comp f)).symm)
  have hwz := changeAffinePresentedPoint_injective j hj J heq
  have hg := grassmannianSocleFamilyMap_affine_point (A := CommRingCat.of A) (q := q) i hi hzero p hp J hJ g
  rw [show grassmannianAffineEquiv g = N from grassmannianAffineEquiv.apply_symm_apply N] at hg
  exact hg.trans (congrArg Subtype.val hwz)

end HilbertQuarter.Mesh
