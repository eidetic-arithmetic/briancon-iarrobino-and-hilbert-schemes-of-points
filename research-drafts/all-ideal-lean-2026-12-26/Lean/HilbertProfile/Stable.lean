import HilbertProfile.Rigidity

/-!
# Theorem A for strongly stable monomial ideals

The estimate is uniform in the coefficient field. Equality in the
per-unit-length comparison forces both the full reference length
and the simplex staircase.
-/

noncomputable section

namespace HilbertMax

open Module Finset BrianconIarrobinoHallMassHankel

variable {m k : ℕ}

theorem stable_bound_field (K : Type*) [Field K] (hm : 1 ≤ m) (hk : 1 ≤ k)
    (D : Finset (Exp (m+2))) (hl : IsLowerSet (↑D : Set (Exp (m+2))))
    (hs : Stable D) (hp : 0 < D.card) (hn : D.card ≤ Nat.choose (k+m+1) (m+2)) :
    let n := Nat.choose (k+m+1) (m+2)
    let t := Nat.choose (k+m) (m+1) * Nat.choose (k+m+1) (m+1)
    let T := finrank K (arrows K D)
    T*n ≤ t*D.card ∧ (T*n = t*D.card → D = simplex (m+2) k) := by
  intro n t T
  let N := max k ((baseSet D).sup (heightAt D))
  have hkN : k ≤ N := le_max_left _ _
  have hN (a) : heightAt D a ≤ N := (order_le_sup D a).trans (le_max_right _ _)
  have hb : binPoly (m+2) (k : ℝ) = n := by
    rw [binPoly_nat_eq_choose _ _ hk,show k+(m+2)-1 = k+m+1 by omega]
  have ht : binPoly (m+1) (k : ℝ) * binPoly (m+1) ((k : ℝ)+1) = t := by
    rw [← Nat.cast_succ, binPoly_nat_eq_choose _ _ hk, binPoly_nat_eq_choose _ _ (by omega),
      show k+(m+1)-1 = k+m by omega,show k.succ+(m+1)-1 = k+m+1 by omega]
    exact (Nat.cast_mul _ _).symm
  have h₀ (s) (_ : 1 ≤ s) := coords_nonneg D s
  have h₁ (s : ℕ) (_ : 1 ≤ s) := coords_antitone hm D (Nat.le_succ s)
  have h₂ := coords_step hm hl hs
  have h₃ := coords_zero hm hN
  have h₄ := coords_mass hm hN
  have h₅ : (T : ℝ) ≤ profileB m N D.card (coords D) := profile_bound K hm hl hs hN
  have hnp : 0 < n := hp.trans_le hn
  rcases hn.eq_or_lt with he|he
  · have hm' : binPoly (m+2) (k : ℝ) = D.card := hb.trans (congrArg Nat.cast he.symm)
    have h₄' := h₄.trans_eq hm'.symm
    obtain ⟨hu,hunique⟩ := briancon_profile_inequality hm hk hkN (coords D)
      h₀ h₁ h₂ h₃ h₄'
    rw [hm', ht] at hu hunique
    have hle : T ≤ t := by exact_mod_cast h₅.trans hu
    have he' : D.card = n := he
    rw [he']
    refine ⟨Nat.mul_le_mul_right _ hle,fun h => ?_⟩
    have ht' : T = t := Nat.eq_of_mul_eq_mul_right hnp h
    rw [ht'] at h₅
    exact simplex_rigid hm hk hkN hl hs hN he.le
      (hunique.mp (le_antisymm hu h₅))
  · have hlt : (D.card : ℝ) < binPoly (m+2) (k : ℝ) := by rw [hb]; exact_mod_cast he
    have hp' : 0 < (D.card : ℝ) := by positivity
    have h := per_unit_length_strict_bound hm hk hkN hp' hlt (coords D) h₀ h₁ h₂ h₃ h₄
    rw [hb,ht] at h
    have hdiv := (div_le_div_of_nonneg_right h₅ hp'.le).trans_lt h
    rw [div_lt_div_iff₀ hp' (by positivity)] at hdiv
    have hlt' : T*n < t*D.card := by exact_mod_cast hdiv
    exact ⟨hlt'.le,fun heq => (hlt'.ne heq).elim⟩

theorem stable_bound (hm : 1 ≤ m) (hk : 1 ≤ k) (D : Finset (Exp (m+2)))
    (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (hs : Stable D) (hp : 0 < D.card)
    (hn : D.card ≤ Nat.choose (k+m+1) (m+2)) :
    let n := Nat.choose (k+m+1) (m+2)
    let t := Nat.choose (k+m) (m+1) * Nat.choose (k+m+1) (m+1)
    let T := finrank ℚ (arrows ℚ D)
    T*n ≤ t*D.card ∧ (T*n = t*D.card → D.card = n ∧ ∀ a ∈ D, deg a < k) := by
  obtain ⟨hle,he⟩ := stable_bound_field ℚ hm hk D hl hs hp hn
  refine ⟨hle,fun h => ?_⟩
  rw [he h]
  exact ⟨by rw [simplex_card _ hk,show k+(m+2)-1 = k+m+1 by omega],
    fun _ ha => mem_simplex.mp ha⟩

end HilbertMax
