import HilbertMax.Powers

/-!
# Punctual ideals and equality

At one support point the stable specialization also detects containment
of every power of its maximal ideal. At simplex length, vanishing in all
degrees from the cutoff up therefore identifies the original ideal.
-/

noncomputable section
namespace HilbertMax
open Module Finset

set_option synthInstance.maxHeartbeats 100000

variable {r M : ℕ} {K : Type*} [Field K] {I J : Ideal (Poly K r)}

def projQ (h : I ≤ J) : (Poly K r ⧸ I) →ₗ[Poly K r] (Poly K r ⧸ J) :=
  (Ideal.Quotient.factorₐ (Poly K r) h).toLinearMap

@[simp] theorem projQ_quo (h : I ≤ J) (p : Poly K r) : projQ h (quo I p) = quo J p := rfl

theorem projQ_surjective (h : I ≤ J) : Function.Surjective (projQ h) := by
  intro y
  obtain ⟨p,rfl⟩ := quo_surjective J y
  exact ⟨quo I p,rfl⟩

theorem finite_of_le (h : I ≤ J) [FiniteDimensional K (Poly K r ⧸ I)] :
    FiniteDimensional K (Poly K r ⧸ J) :=
  Module.Finite.of_surjective ((projQ h).restrictScalars K) (projQ_surjective h)

theorem ideal_eq_of_length [FiniteDimensional K (Poly K r ⧸ I)]
    (h : I ≤ J) (he : lengthK I = lengthK J) : I = J := by
  have := finite_of_le h
  have hi : Function.Injective ((projQ h).restrictScalars K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr (projQ_surjective h)
  apply le_antisymm h
  intro p hp
  rw [← quo_eq_zero]
  apply hi
  change projQ h (quo I p) = projQ h 0
  rw [projQ_quo,map_zero,quo_eq_zero]
  exact hp

theorem pull_symm_le (e : Change K r) (I J : Ideal (Poly K r)) :
    I ≤ pull e.symm J ↔ pull e I ≤ J := by
  constructor
  · intro h p hp
    have hh : e.symm (e p) ∈ J := h hp
    simpa using hh
  intro h p hp
  exact h (show e.symm p ∈ pull e I from mem_pull.mpr (by simpa))

theorem centered_specialization {p : Fin r → K} (hI : pointIdeal p ^ M ≤ I) :
    ∃ D : Finset (Exp r), IsLowerSet (↑D : Set (Exp r)) ∧ Stable D ∧
      D.card = lengthK I ∧ tang I ≤ finrank ℚ (arrows ℚ D) ∧
      ∀ k, (∀ a ∈ D, deg a < k) → pointIdeal p ^ k ≤ I := by
  have := point_finite p M
  have := finite_of_le hI
  rw [point_power,← pull_symm_le] at hI
  obtain ⟨D,hl,hs,hc,ht,hv⟩ := stable_specialization (vanish_iff_power.mpr hI)
  rw [pull_length] at hc
  rw [pull_tang] at ht
  refine ⟨D,hl,hs,hc,ht,fun k hk => ?_⟩
  rw [point_power,← pull_symm_le,← vanish_iff_power]
  exact hv k hk

end HilbertMax
