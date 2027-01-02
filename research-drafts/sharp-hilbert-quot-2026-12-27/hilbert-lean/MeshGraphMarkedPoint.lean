import MeshGraphGrassmannianPoint
import MeshGrassmannianMarking

/-! # The normalized polynomial kernel and the marked graph plane -/

noncomputable section
open scoped Classical TensorProduct

namespace HilbertQuarter.Mesh
open ChartPoints ChartRing Jets MatrixChart Module Monomial PolyModule
attribute [local instance] varType

variable {K A H M U V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup H] [Module K H] [Module.Finite K H] [Fintype U] [Fintype V]
    [AddCommGroup M] [Module K M] [Module.Finite K M] {m e : ℕ}
    [Module (Pol K m) M] [IsScalarTower K (Pol K m) M]
    (i : H →ₗ[K] M) (hi : Function.Injective i)
    (hzero : ∀ j, (moduleCoordinates K M m j).comp i = 0)
    (p : (Fin e → Pol K m) →ₗ[Pol K m] M)

/-- The inverse image of the extended graph span is the Grassmannian
polynomial kernel for the same marked presentation. -/
theorem graphMarkedKernel_restrictScalars
    (b : Basis (U ⊕ V) K H) (c : U × V → A) :
    (grassmannianMarkedKernel i hi hzero p
      (graphGrassmannianPoint (b.baseChange A) c)).restrictScalars A =
      (coefficientGraphSpan (fun u => (1 : A) ⊗ₜ[K] i (b (.inl u)))
        (fun v => (1 : A) ⊗ₜ[K] i (b (.inr v))) c).comap
          (tensorMarkedRead p A) := by
  change Submodule.comap (tensorMarkedRead p A)
    ((graphGrassmannianPoint (b.baseChange A) c).toSubmodule.map (i.baseChange A)) = _
  rw [graphGrassmannianPoint_toSubmodule, coefficientGraphSpan_map]
  simp only [Function.comp_def, Basis.baseChange_apply, LinearMap.baseChange_tmul]

end HilbertQuarter.Mesh
