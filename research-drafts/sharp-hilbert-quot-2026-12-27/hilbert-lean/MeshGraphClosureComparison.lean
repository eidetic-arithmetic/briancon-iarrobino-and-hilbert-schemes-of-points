import FiniteParameterScheme
import MeshGraphCellComparison
import MeshGraphMarkedPoint
import PresentedQuotPunctualChartClosure

/-! # The Grassmannian graph map and the prime chart-closure map -/

noncomputable section
open scoped Classical TensorProduct
open AlgebraicGeometry CategoryTheory Module

namespace HilbertQuarter.Mesh
open AffineTest ChartRing Monomial Overlap PolyModule QuotFunctor QuotScheme
attribute [local instance] varType

variable {K M U V : Type} [Field K] [Fintype U] [Fintype V] {b m e : ℕ}
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [Module (Pol K m) M] [IsScalarTower K (Pol K m) M]
    (i : (Fin b → K) →ₗ[K] M) (hi : Function.Injective i)
    (hzero : ∀ j, (moduleCoordinates K M m j).comp i = 0)
    (p : (Fin e → Pol K m) →ₗ[Pol K m] M) (hp : Function.Surjective p)
    (J : Ideal (Pol K m)) (hJ : ∀ r ∈ J, ∀ z : M, r • z = 0)

local notation "q" => Fintype.card V
local notation "n₀" => q + (finrank K M - finrank K (Fin b → K))
local notation "ParameterRing" => MvPolynomial (U × V) K
local notation "F" => FractionRing ParameterRing

/-- If the normalized fraction-field point has the marked graph kernel,
the principal-open graph map to its chart closure agrees with the
restriction of the Grassmannian map on the same parameter open. -/
theorem grassmannianSocleFamilyMap_graphClosure
    (basis : Basis (U ⊕ V) K (Fin b → K)) (L : Index m e n₀)
    (ev : R L K true →ₐ[K] F)
    (hker : (QuotFunctor.represents L.L K F L.h true ev).val.restrictScalars F =
      (coefficientGraphSpan (fun u => (1 : F) ⊗ₜ[K] i (basis (.inl u)))
        (fun v => (1 : F) ⊗ₜ[K] i (basis (.inr v)))
        (algebraMap ParameterRing F ∘ MvPolynomial.X)).comap (tensorMarkedRead p F)) :
    let P := RingHom.ker ev.toRingHom
    ∃ f : PresentedChart L J →ₐ[K] (R L K true ⧸ P), ∃ s : ParameterRing, s ≠ 0 ∧
      ∃ j : (R L K true ⧸ P) →ₐ[K] Localization.Away s,
        DenseRange (spec (A := R L K true ⧸ P) (B := Localization.Away s) j.toRingHom) ∧
        let g : AffinePresentedPoints (A := Localization.Away s) (e := b) (n := q)
            (grassmannianIdeal K) := grassmannianAffineEquiv.symm
          (graphGrassmannianPoint (basis.baseChange (Localization.Away s))
            (algebraMap ParameterRing (Localization.Away s) ∘ MvPolynomial.X))
        g.val ≫ grassmannianSocleFamilyMap i hi hzero p hp J hJ =
          spec (A := R L K true ⧸ P) (B := Localization.Away s) j.toRingHom ≫ presentedChartMap (A := R L K true ⧸ P) J L f := by
  let P := RingHom.ker ev.toRingHom
  let c : U × V → F := algebraMap ParameterRing F ∘ MvPolynomial.X
  let N := graphGrassmannianPoint (basis.baseChange F) c
  have hmarked : (QuotFunctor.represents L.L K F L.h true ev).val =
      grassmannianMarkedKernel i hi hzero p N := by
    ext v
    exact SetLike.ext_iff.mp (hker.trans (graphMarkedKernel_restrictScalars i hi hzero p basis c).symm) v
  let W := grassmannianMarkedPointKernel i hi hzero p J hJ hp N
  have hr : ∀ r ∈ J, ∀ j : Fin e, MvPolynomial.map (algebraMap K F) r • gen F m e j ∈
      (QuotFunctor.represents L.L K F L.h true ev).val := by
    rw [hmarked]
    exact W.property.1
  obtain ⟨f, hf⟩ := punctualChartClosure_to_presentedChart L J ev hr
  let _ : Algebra.FiniteType K (R L K true) := inferInstance
  obtain ⟨s, hs, g, _, hdense, j, hj, hjs, hgf⟩ :=
    finiteType_fractionField_dominant_closure_with_lift (S := ParameterRing) ev
  let A := Localization.Away s
  let x : U × V → A := algebraMap ParameterRing A ∘ MvPolynomial.X
  let N' := graphGrassmannianPoint (basis.baseChange A) x
  have hx : j ∘ x = c := funext fun k => hjs (MvPolynomial.X k)
  have hG : Grassmannian.map j N' = N := by
    change Grassmannian.map j (graphGrassmannianPoint (basis.baseChange A) x) = N
    rw [graphGrassmannianPoint_map, hx]
  have hF : presentedPolynomialKernel L J (j.comp (g.comp f)) =
      grassmannianMarkedKernel i hi hzero p (Grassmannian.map j N') := by
    rw [← AlgHom.comp_assoc, hf F (j.comp g), hgf, hmarked, hG]
  refine ⟨f, s, hs, g, hdense, ?_⟩
  have h := grassmannianSocleFamilyMap_eq_chart_of_markedKernel i hi hzero p hp J hJ
    N' j hj L (g.comp f) hF
  refine h.trans ?_
  unfold presentedChartMap spec
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

end HilbertQuarter.Mesh
