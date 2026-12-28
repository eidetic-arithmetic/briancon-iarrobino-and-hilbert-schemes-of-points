import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # Algebraicity over a full finite-dimensional parameter field -/
noncomputable section
open Algebra Cardinal

namespace HilbertQuarter

/-- Equality of finite transcendence degrees makes the field algebraic over
the fraction field of the intermediate parameter algebra. -/
theorem fractionField_algebraic_of_same_finite_trdeg (K A F : Type)
    [Field K] [CommRing A] [Field F] [Algebra K A] [Algebra A F] [Algebra K F]
    [FaithfulSMul K A] [FaithfulSMul A F] [IsScalarTower K A F]
    (d : ℕ) (ha : trdeg K A = (d : Cardinal)) (hf : trdeg K F = (d : Cardinal)) :
    letI := FractionRing.liftAlgebra (R := A) (K := F)
    Algebra.IsAlgebraic (FractionRing A) F := by
  let := FractionRing.liftAlgebra (R := A) (K := F)
  let := FractionRing.isScalarTower_liftAlgebra (R := A) (K := F)
  have h := trdeg_add_eq K A (A := F)
  rw [ha, hf, add_comm] at h
  have hh : trdeg A F + (d : Cardinal) = 0 + (d : Cardinal) := h.trans (zero_add _).symm
  let : Algebra.IsAlgebraic A F := trdeg_eq_zero_iff.mp ((add_nat_inj d).mp hh)
  let := IsDomain.of_faithfulSMul A F
  exact Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective A (FractionRing A))

end HilbertQuarter
