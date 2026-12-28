import QuotSupportGluing
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Principal refinements for changes of normalized Quot basis -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace HilbertQuarter
open AffineTest

/-- To cover an affine scheme by principal opens, it suffices that every
field-valued point makes one denominator a unit. Residue fields give the
test at every point of the underlying scheme. -/
def principalCoverOfFieldUnits {K R T : Type} [Field K] [CommRing R] [Algebra K R]
    (d : T → R)
    (h : ∀ (F : Type) [Field F] [Algebra K F] (p : R →ₐ[K] F), ∃ t, IsUnit (p (d t))) :
    (affine R).OpenCover.{0} where
  I₀ := T
  X := fun t => basic (d t)
  f := fun t => inclusion (d t)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_,inferInstance⟩
    intro x
    let z : PrimeSpectrum R := x
    let F := z.asIdeal.ResidueField
    let p : R →ₐ[K] F := IsScalarTower.toAlgHom K R F
    obtain ⟨t,ht⟩ := h F p
    refine ⟨t,?_⟩
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (d t))))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (d t)) (d t)]
    exact fun hz => (isUnit_iff_ne_zero.mp ht) (Ideal.algebraMap_residueField_eq_zero.mpr hz)

namespace QuotScheme
open ChartRing Overlap PolyModule

variable {K : Type} [Field K] {m e n : ℕ} (J : Ideal (Pol K m)) (g : Pol K m)
local notation "U" => principalSupportOpen (e := e) (n := n) J g

/-- Refine the actual principal support cover by extra normalized basis
determinants. Residue-field coverage suffices on each universal patch. -/
def principalSupportRefinement {T : Type}
    (d : ∀ i : Index m e n, T → Localization.Away (principalSupportDet i J g))
    (h : ∀ (i : Index m e n) (F : Type) [Field F] [Algebra K F]
      (p : Localization.Away (principalSupportDet i J g) →ₐ[K] F),
      ∃ t, IsUnit (p (d i t))) :
    (U : Scheme).OpenCover.{0} :=
  (principalSupportCover J g).bind fun i => principalCoverOfFieldUnits (K := K) (d i) (h i)

end QuotScheme
end HilbertQuarter
