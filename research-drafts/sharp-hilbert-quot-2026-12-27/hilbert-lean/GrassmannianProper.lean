import GrassmannianFiniteCharts
import GrassmannianValuativeCriterion
import MeshGrassmannianSchemeMap
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Properness of the Grassmannian and the closed marked socle family -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme

/-- The actual Grassmannian of quotient planes is proper over the ground field. -/
theorem grassmannianBase_isProper (K : Type) [Field K] (b r : ℕ) :
    IsProper (grassmannianBase K b r) := by
  let _ := grassmannianBase_quasiCompact K b r
  exact
    { toIsSeparated := presentedCut_isSeparated (grassmannianIdeal K)
      toUniversallyClosed := UniversallyClosed.of_valuativeCriterion _
        (grassmannianBase_valuative_existence K b r)
      toLocallyOfFiniteType := grassmannianBase_locallyOfFiniteType K b r }

end HilbertQuarter.QuotScheme

namespace HilbertQuarter.Mesh

open ChartRing Monomial PolyModule QuotFunctor QuotScheme
attribute [local instance] varType

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    {b q e m : ℕ} [Module (Pol K m) M] [IsScalarTower K (Pol K m) M]
    (i : (Fin b → K) →ₗ[K] M) (hi : Function.Injective i)
    (hzero : ∀ j, (moduleCoordinates K M m j).comp i = 0)
    (p : (Fin e → Pol K m) →ₗ[Pol K m] M) (hp : Function.Surjective p)
    (J : Ideal (Pol K m)) (hJ : ∀ z ∈ J, ∀ x : M, z • x = 0)

/-- The actual marked morphism from the Grassmannian into the presented
Quot scheme is a closed immersion. -/
theorem grassmannianSocleFamilyMap_isClosedImmersion :
    IsClosedImmersion (grassmannianSocleFamilyMap (q := q) i hi hzero p hp J hJ) := by
  let D := presentedConditions (e := e)
    (n := q + (Module.finrank K M - Module.finrank K (Fin b → K))) J
  let F := grassmannianSocleFamilyMap (q := q) i hi hzero p hp J hJ
  have hF : F ≫ D.cutBase = grassmannianBase K b q :=
    grassmannianSocleFamilyMap_over i hi hzero p hp J hJ
  let _ : IsSeparated D.cutBase := presentedCut_isSeparated J
  let _ : IsProper (F ≫ D.cutBase) := by
    rw [hF]
    exact grassmannianBase_isProper K b q
  exact (IsClosedImmersion.iff_isProper_and_mono F).mpr
    ⟨IsProper.of_comp F D.cutBase, grassmannianSocleFamilyMap_mono i hi hzero p hp J hJ⟩

end HilbertQuarter.Mesh
