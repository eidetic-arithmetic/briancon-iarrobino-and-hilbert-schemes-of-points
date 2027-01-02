import GrassmannianValuationExtension
import PresentedQuotSeparated
import QuotGrassmannian

/-! # Existence of valuative lifts for the actual Grassmannian scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme

open AffineTest

set_option backward.isDefEq.respectTransparency false in
/-- The structure map of the Grassmannian admits a lift over every
valuation ring, by extending the marked quotient over the fraction field. -/
theorem grassmannianBase_valuative_existence (K : Type) [Field K] (b r : ℕ) :
    ValuativeCriterion.Existence (grassmannianBase K b r) := by
  intro S
  obtain ⟨c, hc⟩ := Spec.map_surjective S.i₂
  let : Algebra K S.R := c.hom.toAlgebra
  let : Algebra K S.K := ((algebraMap S.R S.K).comp c.hom).toAlgebra
  let : IsScalarTower K S.R S.K := IsScalarTower.of_algebraMap_eq' rfl
  let j := IsScalarTower.toAlgHom K S.R S.K
  have ht : S.i₁ ≫ grassmannianBase K b r = spec (algebraMap K S.K) := by
    rw [S.commSq.w, ← hc]
    change Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ Spec.map c = _
    rw [← Spec.map_comp]
    rfl
  let p : AffinePresentedPoints (A := S.K) (e := b) (n := r) (grassmannianIdeal K) :=
    ⟨S.i₁, ht⟩
  obtain ⟨L, hL⟩ := grassmannian_exists_valuationExtension
    (V := S.R) (grassmannianAffineEquiv p)
  let p' := (grassmannianAffineEquiv (A := S.R) (b := b) (q := r)).symm L
  have hp' : grassmannianAffineEquiv p' = L := Equiv.apply_symm_apply _ _
  have h : changeAffinePresentedPoint (grassmannianIdeal K) j p' = p := by
    apply grassmannianAffineEquiv.injective
    rw [grassmannianAffineEquiv_natural, hp', hL]
  exact CommSq.HasLift.mk'
    ⟨p'.val, congrArg Subtype.val h, p'.property.trans hc⟩

end HilbertQuarter.QuotScheme
