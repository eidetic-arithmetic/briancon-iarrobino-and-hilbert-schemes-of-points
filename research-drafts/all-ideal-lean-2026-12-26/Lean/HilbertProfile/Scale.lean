import Mathlib
import BrianconIarrobinoHallMassHankel.BrianconProfile

/-!
# Simplicial coordinates for integer cardinalities
-/

noncomputable section

namespace HilbertMax

open BrianconIarrobinoHallMassHankel

variable {m : ℕ}

theorem binPoly_large (hm : 1 ≤ m) {x : ℝ} (hx : 1 ≤ x) : x ≤ binPoly m x := by
  induction m, hm using Nat.le_induction with
  | base => exact (binPoly_one _).symm.le
  | succ m _ ih =>
    rw [binPoly_succ, le_div_iff₀ (by positivity)]
    exact mul_le_mul ih (by linarith) (by positivity) (by linarith)

theorem simplicial_exists (hm : 1 ≤ m) (n : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ binPoly m x = n := by
  have h : (0 : ℝ) ≤ n := by positivity
  have hc : Continuous (binPoly m) := by
    unfold binPoly
    fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ n+1 by positivity)
    hc.continuousOn (show (n : ℝ) ∈ Set.Icc (binPoly m 0) (binPoly m (n+1)) by
      rw [binPoly_at_zero hm]
      exact ⟨h,(le_add_of_nonneg_right zero_le_one).trans (binPoly_large hm (by linarith))⟩)
  exact ⟨x,hx.1,he⟩

def simplicial (m n : ℕ) :=
  if h : 1 ≤ m then (simplicial_exists h n).choose else 0

theorem simplicial_nonneg (m n : ℕ) : 0 ≤ simplicial m n := by
  unfold simplicial
  split
  next h => exact (simplicial_exists h n).choose_spec.1
  exact le_rfl

theorem binPoly_simplicial (hm : 1 ≤ m) (n : ℕ) :
    binPoly m (simplicial m n) = n := by
  unfold simplicial
  rw [dite_eq_left hm]
  exact (simplicial_exists hm n).choose_spec.2

theorem simplicial_le (hm : 1 ≤ m) (n : ℕ) {y : ℝ} (hy : 0 ≤ y)
    (h : (n : ℝ) ≤ binPoly m y) : simplicial m n ≤ y := by
  by_contra! hh
  have he := binPoly_lt_of_lt hm hy hh
  rw [binPoly_simplicial hm] at he
  exact h.not_gt he

theorem simplicial_mono (hm : 1 ≤ m) : Monotone (simplicial m) := by
  intro a b hab
  apply simplicial_le hm _ (simplicial_nonneg _ _)
  rw [binPoly_simplicial hm]
  exact_mod_cast hab

theorem simplicial_zero (hm : 1 ≤ m) : simplicial m 0 = 0 :=
  le_antisymm (simplicial_le hm _ le_rfl (by rw [binPoly_at_zero hm]; simp))
    (simplicial_nonneg _ _)

end HilbertMax
