import HilbertMax.Spectrum

/-!
# From arbitrary support to one stable diagram

Choose a component with tangent dimension per unit length at least
the average, and specialize that component. If the resulting diagram
retains the whole length, the original ideal was supported at a single
point and the degree cutoff still detects powers of its ideal.
-/

noncomputable section
namespace HilbertMax
open Module Finset

variable {r : ℕ} {K : Type*} [Field K]

theorem compare_ratio {u v w a b c : ℕ} (hb : 0 < b)
    (h : u*b ≤ v*a) (h' : v*c ≤ w*b) : u*c ≤ w*a := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    u*c*b = u*b*c := by ring
    _ ≤ v*a*c := Nat.mul_le_mul_right _ h
    _ = v*c*a := by ring
    _ ≤ w*b*a := Nat.mul_le_mul_right _ h'
    _ = w*a*b := by ring

theorem global_specialization [IsAlgClosed K] (I : Ideal (Poly K r)) (hp : 0 < lengthK I) :
    ∃ D : Finset (Exp r), IsLowerSet (↑D : Set (Exp r)) ∧ Stable D ∧
      0 < D.card ∧ D.card ≤ lengthK I ∧
      tang I * D.card ≤ finrank ℚ (arrows ℚ D) * lengthK I ∧
      (D.card = lengthK I →
        ∃ p : Fin r → K, ∀ k, (∀ a ∈ D, deg a < k) → pointIdeal p ^ k ≤ I) := by
  have : FiniteDimensional K (Poly K r ⧸ I) := FiniteDimensional.of_finrank_pos hp
  rcases support_dichotomy hp with ⟨p,n,h⟩ | ⟨J,L,hJ,hL,hc,he⟩
  · obtain ⟨D,hl,hs,hd,ht,hv⟩ := centered_specialization h
    exact ⟨D,hl,hs,hp.trans_eq hd.symm,hd.le,
      by rw [hd]; exact Nat.mul_le_mul_right _ ht,fun _ => ⟨p,hv⟩⟩
  have hj := length_lt hJ
  have hl := length_lt hL
  have := finite_of_le hJ.le
  have := finite_of_le hL.le
  have hd : lengthK I = lengthK J + lengthK L := by rw [he,split_length hc]
  have ht : tang I = tang J + tang L := by rw [he,split_tang hc]
  obtain ⟨B,hb,hbi,hbt⟩ : ∃ B : Ideal (Poly K r), 0 < lengthK B ∧ lengthK B < lengthK I ∧
      tang I * lengthK B ≤ tang B * lengthK I := by
    by_cases h : tang L * lengthK J ≤ tang J * lengthK L
    · refine ⟨J,by omega,hj,?_⟩
      rw [ht,hd,add_mul,mul_add]
      omega
    refine ⟨L,by omega,hl,?_⟩
    rw [ht,hd,add_mul,mul_add]
    omega
  obtain ⟨D,hD,hs,hp',hd',ht',_⟩ := global_specialization B hb
  exact ⟨D,hD,hs,hp',hd'.trans hbi.le,compare_ratio hb hbt ht',
    fun h => ((hd'.trans_lt hbi).ne h).elim⟩
termination_by lengthK I

end HilbertMax
