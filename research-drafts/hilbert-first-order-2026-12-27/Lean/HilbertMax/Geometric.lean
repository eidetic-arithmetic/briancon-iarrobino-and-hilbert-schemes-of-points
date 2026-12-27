import HilbertMax.BrianconIarrobino
import HilbertMax.FiberModule

/-!
# Briançon–Iarrobino for embedded first-order deformations

For each finite subscheme, the tangent vectors here are the dual-number
ideals reducing to its ideal, with quotient free of the prescribed rank.
The operations on that fiber are given by the formulas in `FiberModule`.
-/

noncomputable section
namespace HilbertMax
open Module HilbertMax.FirstOrder

variable {K : Type*} [Field K] [IsAlgClosed K] {r k : ℕ}

theorem fat_point_fiber (hr : 3 ≤ r) (hk : 1 ≤ k) (p : Fin r → K) :
    letI := point_finite p k
    lengthK (pointIdeal p ^ k) = referenceLength r k ∧
      finrank K (Fiber (pointIdeal p ^ k)) = referenceTangent r k := by
  have := point_finite p k
  simpa only [fiber_finrank] using point_attains hr hk p

/-- The maximum, maximizers, and strict smaller-length inequality with
the tangent dimension measured directly on the first-order fiber. -/
theorem theorem_A_deformations (K : Type*) [Field K] [IsAlgClosed K] (hr : 3 ≤ r) (hk : 1 ≤ k) :
    let n := (k+r-1).choose r
    let t := (k+r-2).choose (r-1) * (k+r-1).choose (r-1)
    let R := MvPolynomial (Fin r) K
    let m := fun p : Fin r → K => RingHom.ker (MvPolynomial.eval p)
    IsGreatest {d | ∃ (I : Ideal R) (_h : FiniteDimensional K (R ⧸ I)),
      finrank K (R ⧸ I) = n ∧ finrank K (Fiber I) = d} t ∧
    (∀ p : Fin r → K, ∃ _h : FiniteDimensional K (R ⧸ (m p)^k),
      finrank K (R ⧸ (m p)^k) = n ∧ finrank K (Fiber ((m p)^k)) = t) ∧
    (∀ (I : Ideal R) [FiniteDimensional K (R ⧸ I)], finrank K (R ⧸ I) = n →
      finrank K (Fiber I) ≤ t ∧ (finrank K (Fiber I) = t ↔ ∃ p : Fin r → K, I = (m p)^k)) ∧
    (∀ (I : Ideal R) [FiniteDimensional K (R ⧸ I)], 0 < finrank K (R ⧸ I) →
      finrank K (R ⧸ I) < n →
      (finrank K (Fiber I) : ℝ) / finrank K (R ⧸ I) < (t : ℝ) / n) := by
  intro n t R m
  have he : m = pointIdeal := funext fun p => (point_ker p).symm
  rw [he]
  refine ⟨⟨⟨_,point_finite (0 : Fin r → K) k,fat_point_fiber hr hk _⟩,?_⟩,
    fun p => ⟨point_finite p k,fat_point_fiber hr hk p⟩,?_,?_⟩
  · rintro d ⟨I,h,hn,rfl⟩
    rw [fiber_finrank]
    exact (full_bound hr hk I hn).1
  · intro I h hn
    rw [fiber_finrank]
    exact full_bound hr hk I hn
  intro I h hp hn
  rw [fiber_finrank]
  exact shorter_per_unit hr hk I hp hn

end HilbertMax
