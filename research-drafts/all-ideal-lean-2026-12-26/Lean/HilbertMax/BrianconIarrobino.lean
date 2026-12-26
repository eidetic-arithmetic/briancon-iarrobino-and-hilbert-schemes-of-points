import HilbertMax.Sharp

/-!
# Briançon–Iarrobino in every dimension and characteristic

The affine Hilbert tangent space is written in the ideal coordinates
of Part I of Paper 32, as `Hom_R(I, R/I)`. The result quantifies over all
ideals of the polynomial ring with the indicated colength. A positive
finite rank already entails finite dimensionality in Mathlib.
-/

noncomputable section
namespace HilbertMax

open Module MvPolynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {r k : ℕ}

theorem point_attains (hr : 3 ≤ r) (hk : 1 ≤ k) (p : Fin r → K) :
    lengthK (pointIdeal p ^ k) = referenceLength r k ∧
    tang (pointIdeal p ^ k) = referenceTangent r k :=
  ⟨point_reference p hk,
    (full_bound hr hk _ (point_reference p hk)).2.mpr ⟨p,rfl⟩⟩

theorem max_tangent (K : Type*) [Field K] [IsAlgClosed K] (hr : 3 ≤ r) (hk : 1 ≤ k) :
    IsGreatest {t | ∃ I : Ideal (Poly K r), lengthK I = referenceLength r k ∧ tang I = t}
      (referenceTangent r k) := by
  obtain ⟨hn,ht⟩ := point_attains hr hk (0 : Fin r → K)
  refine ⟨⟨_,hn,ht⟩,?_⟩
  rintro _ ⟨I,hI,rfl⟩
  exact (full_bound hr hk I hI).1

theorem shorter_per_unit (hr : 3 ≤ r) (hk : 1 ≤ k) (I : Ideal (Poly K r))
    (hp : 0 < lengthK I) (hn : lengthK I < referenceLength r k) :
    (tang I : ℝ) / lengthK I < (referenceTangent r k : ℝ) / referenceLength r k := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast referenceLength_pos r hk)]
  exact_mod_cast shorter_bound hr hk I hp hn

/-- Paper 32, Theorem A. The length-`n` maximum, its full equality locus,
and strict comparison per unit length for every positive smaller length. -/
theorem theorem_A (K : Type*) [Field K] [IsAlgClosed K] (hr : 3 ≤ r) (hk : 1 ≤ k) :
    let n := (k+r-1).choose r
    let t := (k+r-2).choose (r-1) * (k+r-1).choose (r-1)
    let R := MvPolynomial (Fin r) K
    let dim := fun I : Ideal R => finrank K (I →ₗ[R] (R ⧸ I))
    let m := fun p : Fin r → K => RingHom.ker (MvPolynomial.eval p)
    IsGreatest {d | ∃ I : Ideal R, finrank K (R ⧸ I) = n ∧ dim I = d} t ∧
    (∀ p : Fin r → K, finrank K (R ⧸ (m p)^k) = n ∧ dim ((m p)^k) = t) ∧
    (∀ I : Ideal R, finrank K (R ⧸ I) = n →
      dim I ≤ t ∧ (dim I = t ↔ ∃ p : Fin r → K, I = (m p)^k)) ∧
    (∀ I : Ideal R, 0 < finrank K (R ⧸ I) → finrank K (R ⧸ I) < n →
      (dim I : ℝ) / finrank K (R ⧸ I) < (t : ℝ) / n) := by
  intro n t R dim m
  have he : m = pointIdeal := funext fun p => (point_ker p).symm
  rw [he]
  exact ⟨max_tangent K hr hk,point_attains hr hk,full_bound hr hk,shorter_per_unit hr hk⟩

end HilbertMax
