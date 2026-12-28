import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Finite column independence on a basic open

A left inverse over the fraction field lifts after clearing the
denominators of its finitely many entries. The resulting row equations
specialize over every field where the common denominator is nonzero.
-/

noncomputable section
namespace HilbertQuarter.BasicOpenColumns
open scoped Classical BigOperators
open Matrix

variable {I J B : Type*}

def mapFamily {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (v : I → J → R) :
    I → J → S := fun i j => f (v i j)

def columnMap {R : Type*} [CommRing R] [Fintype I] (v : I → J → R) :
    (I → R) →ₗ[R] (J → R) :=
  (Matrix.of fun j i => v i j).mulVecLin

theorem columnMap_single {R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (v : I → J → R) (i : I) : columnMap v (Pi.single i 1) = v i := by
  funext j
  simp [columnMap, mulVec, dotProduct, Pi.single_apply, mul_ite]

def quotientColumns {R : Type*} [CommRing R] [Fintype I] (tail : B → J → R) (v : I → J → R) :
    (I → R) →ₗ[R] ((J → R) ⧸ Submodule.span R (Set.range tail)) :=
  (Submodule.span R (Set.range tail)).mkQ.comp (columnMap v)

theorem quotientColumns_injective_iff {F : Type*} [Field F] [Fintype I] [DecidableEq I]
    (tail : B → J → F) (v : I → J → F) :
    Function.Injective (quotientColumns tail v) ↔
      LinearIndependent F (fun i => (Submodule.span F (Set.range tail)).mkQ (v i)) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  have h : quotientColumns tail v = Fintype.linearCombination F
      (fun i => (Submodule.span F (Set.range tail)).mkQ (v i)) := by
    apply (Pi.basisFun F I).ext
    intro i
    simp [quotientColumns, Pi.basisFun_apply, columnMap_single,
      Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  rw [h]

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [Fintype I] in
private theorem row_formula (L : (J → K) →ₗ[K] (I → K)) (v : J → K) (i : I) :
    ∑ j, L (Pi.single j 1) i * v j = L v i := by
  calc
    _ = (∑ j, v j • L (Pi.single j 1)) i := by simp [Finset.sum_apply, mul_comm]
    _ = L (∑ j, v j • Pi.single j 1) i := by simp [map_sum]
    _ = _ := by
      have h : (∑ j, v j • Pi.single j 1) = v := by
        simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun K J).sum_repr v
      rw [h]

/-- A matrix over the domain kills the tail columns and sends the selected
columns to a common nonzero scalar times the coordinate vectors. -/
theorem cleared_left_inverse (tail : B → J → R) (v : I → J → R)
    (h : Function.Injective
      (quotientColumns (mapFamily (algebraMap R K) tail) (mapFamily (algebraMap R K) v))) :
    ∃ r : R, r ≠ 0 ∧ ∃ Q : Matrix I J R,
      (∀ b, Q *ᵥ tail b = 0) ∧ ∀ i, Q *ᵥ v i = Pi.single i r := by
  let F := algebraMap R K
  let T := Submodule.span K (Set.range (mapFamily F tail))
  let q := quotientColumns (mapFamily F tail) (mapFamily F v)
  obtain ⟨ret, hret⟩ := q.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let L : (J → K) →ₗ[K] (I → K) := ret.comp T.mkQ
  have htail (b : B) : L (mapFamily F tail b) = 0 := by
    have he : T.mkQ (mapFamily F tail b) = 0 :=
      (Submodule.Quotient.mk_eq_zero T).mpr (Submodule.subset_span ⟨b,rfl⟩)
    change ret (T.mkQ (mapFamily F tail b)) = 0
    rw [he, map_zero]
  have hkept (i : I) : L (mapFamily F v i) = Pi.single i 1 := by
    change ret (T.mkQ (mapFamily F v i)) = _
    rw [← columnMap_single (mapFamily F v) i]
    exact DFunLike.congr_fun hret (Pi.single i 1)
  let row (a : I × J) := L (Pi.single a.2 1) a.1
  obtain ⟨r,hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) row
  choose qs hqs using hr
  let Q : Matrix I J R := Matrix.of fun i j => qs (i,j)
  have hrow (i : I) (j : J) : F (Q i j) = F (r : R) * L (Pi.single j 1) i := by
    change (algebraMap R K) (qs (i,j)) = (algebraMap R K) (r : R) * row (i,j)
    rw [← Algebra.smul_def]
    exact hqs _
  have hcalc (z : J → R) (i : I) : F ((Q *ᵥ z) i) =
      F (r : R) * L (fun j => F (z j)) i := by
    simp only [mulVec, dotProduct, map_sum, map_mul, hrow, mul_assoc]
    rw [← Finset.mul_sum, row_formula]
  refine ⟨r, nonZeroDivisors.coe_ne_zero r, Q, ?_, ?_⟩
  · intro b
    funext i
    apply IsFractionRing.injective R K
    rw [hcalc]
    have hh : (fun j => F (tail b j)) = mapFamily F tail b := rfl
    simp [hh, htail]
  · intro i
    funext j
    apply IsFractionRing.injective R K
    rw [hcalc]
    have hh : (fun j => F (v i j)) = mapFamily F v i := rfl
    rw [hh, hkept]
    by_cases he : j = i <;> simp [he, F]

variable {F : Type*} [Field F]

omit [DecidableEq J] [IsDomain R] in
theorem injective_of_cleared_left_inverse (ψ : R →+* F) (tail : B → J → R) (v : I → J → R)
    {r : R} (hr : ψ r ≠ 0) (Q : Matrix I J R)
    (ht : ∀ b, Q *ᵥ tail b = 0) (hv : ∀ i, Q *ᵥ v i = Pi.single i r) :
    Function.Injective (quotientColumns (mapFamily ψ tail) (mapFamily ψ v)) := by
  let A := (Q.map ψ).mulVecLin
  let T := Submodule.span F (Set.range (mapFamily ψ tail))
  have hT : T ≤ LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change A (mapFamily ψ tail b) = 0
    funext i
    have he := congrArg (fun y : I → R => ψ (y i)) (ht b)
    simpa only [A, mulVecLin_apply, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
      mapFamily, Pi.zero_apply, map_zero] using he
  let C := T.liftQ A hT
  let q := quotientColumns (mapFamily ψ tail) (mapFamily ψ v)
  have hC : C.comp q = ψ r • LinearMap.id := by
    apply (Pi.basisFun F I).ext
    intro i
    simp only [Pi.basisFun_apply]
    change C (T.mkQ (columnMap (mapFamily ψ v) (Pi.single i 1))) = _
    rw [columnMap_single]
    change A (mapFamily ψ v i) = ψ r • Pi.single i 1
    funext j
    have he := congrArg (fun y : I → R => ψ (y j)) (hv i)
    by_cases hj : j = i <;>
      simpa [A, mulVecLin_apply, mulVec, dotProduct, mapFamily, Pi.single_apply, hj] using he
  intro x y hxy
  have he := congrArg C hxy
  change (C.comp q) x = (C.comp q) y at he
  rw [hC] at he
  exact smul_right_injective (I → F) hr he

/-- One nonzero coefficient suffices for every field-valued point of the
basic open. The coefficient is chosen using only generic data. -/
theorem exists_generic_open (tail : B → J → R) (v : I → J → R)
    (h : Function.Injective
      (quotientColumns (mapFamily (algebraMap R K) tail) (mapFamily (algebraMap R K) v))) :
    ∃ r : R, r ≠ 0 ∧ ∀ (F : Type*) [Field F] (ψ : R →+* F), ψ r ≠ 0 →
      Function.Injective (quotientColumns (mapFamily ψ tail) (mapFamily ψ v)) := by
  obtain ⟨r,hr,Q,hT,hv⟩ := cleared_left_inverse tail v h
  exact ⟨r,hr,fun _ _ ψ hψ => injective_of_cleared_left_inverse ψ tail v hψ Q hT hv⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem basicOpen_dense (r : R) (hr : r ≠ 0) :
    Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.isOpen_basicOpen.dense
    ⟨⟨⊥, Ideal.isPrime_bot⟩, (PrimeSpectrum.mem_basicOpen _ _).mpr (by simpa using hr)⟩

end HilbertQuarter.BasicOpenColumns
