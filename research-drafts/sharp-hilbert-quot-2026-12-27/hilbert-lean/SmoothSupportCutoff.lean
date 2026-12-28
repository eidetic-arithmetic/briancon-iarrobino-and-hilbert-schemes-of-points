import SmoothSupportGluing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace HilbertQuarter.SmoothJets

/-- An ideal acting nilpotently on a finite-dimensional module annihilates it in
order at most its dimension. This is independent of the number of generators of
the ideal and of the characteristic. -/
theorem ideal_smul_finrank_eq_bot {K R M : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M] [Module.Finite K M]
    (J : Ideal R) (hJ : ∃ d : ℕ, J ^ d • (⊤ : Submodule R M) = ⊥) :
    J ^ Module.finrank K M • (⊤ : Submodule R M) = ⊥ := by
  let n := Module.finrank K M
  let W (j : ℕ) : Submodule R M := J ^ j • (⊤ : Submodule R M)
  let V (j : ℕ) := (W j).restrictScalars K
  have hstep (j : ℕ) : W (j+1) = J • W j := by
    dsimp [W]
    rw [pow_succ', Submodule.mul_smul]
  have hanti : Antitone W := fun _ _ h => Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have hstable (j : ℕ) (h : W (j+1) = W j) : W j = ⊥ := by
    have hs (k : ℕ) : W (j+k) = W j := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ, hstep, ih, ← hstep j, h]
    obtain ⟨d,hd⟩ := hJ
    exact bot_unique ((hs d) ▸ ((hanti (Nat.le_add_left d j)).trans (le_of_eq hd)))
  change W n = ⊥
  by_contra h
  have hlt (j : ℕ) (hj : j < n) : V (j+1) < V j := by
    rw [show V (j+1) = (W (j+1)).restrictScalars K from rfl,
      show V j = (W j).restrictScalars K from rfl, Submodule.restrictScalars_lt]
    apply lt_of_le_of_ne (hanti (Nat.le_succ j))
    intro he
    exact h (bot_unique ((hanti hj.le).trans (le_of_eq (hstable j he))))
  have hdim (j : ℕ) (hj : j ≤ n) : Module.finrank K (V j) + j ≤ n := by
    induction j with
    | zero => exact (Submodule.finrank_le (V 0)).trans_eq (by simp [n])
    | succ j ih =>
      have h₁ := Submodule.finrank_lt_finrank_of_lt (hlt j hj)
      have h₂ := ih (Nat.le_of_succ_le hj)
      omega
  have hzero : Module.finrank K (V n) = 0 := by have := hdim n le_rfl; omega
  apply h
  apply (Submodule.restrictScalars_injective K R M)
  change V n = (⊥ : Submodule R M).restrictScalars K
  simpa using (Submodule.finrank_eq_zero.mp hzero)

end HilbertQuarter.SmoothJets
