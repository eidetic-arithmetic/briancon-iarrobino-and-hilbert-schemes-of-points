import MeshAssignment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The right-endpoint simplex estimate

The grid charge is bounded by the full simplex charge. Right endpoints
make this estimate exact with no boundary-cell allowance.
-/
noncomputable section
namespace HilbertQuarter.MeshGrid
open Finset
open scoped BigOperators

theorem binomial_first (m : ℕ) {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) :
    x^(m+1) + (↑(m+1) : ℝ)*w*x^m ≤ (x+w)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      x^(m+1+1) + (↑(m+1+1) : ℝ)*w*x^(m+1) ≤
          (x^(m+1) + (↑(m+1) : ℝ)*w*x^m)*(x+w) := by
        rw [pow_succ x (m+1),pow_succ x m]
        push_cast
        have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+1)) (sq_nonneg w))
          (pow_nonneg hx m)
        push_cast at h
        nlinarith only [h]
      _ ≤ (x+w)^(m+1)*(x+w) := mul_le_mul_of_nonneg_right ih (add_nonneg hx hw)
      _ = _ := (pow_succ (x+w) (m+1)).symm

private theorem strip_step {m : ℕ} (hm : 0 < m) (B w : ℝ) (hw : 0 ≤ w) :
    (↑(m+1) : ℝ)*w * max 0 (B-w)^m + max 0 (B-w)^(m+1) ≤ max 0 B^(m+1) := by
  by_cases hb : w ≤ B
  · rw [max_eq_right (sub_nonneg.mpr hb),max_eq_right (hw.trans hb)]
    have h := binomial_first m (sub_nonneg.mpr hb) hw
    rwa [sub_add_cancel,add_comm] at h
  · have hn : B-w ≤ 0 := by linarith
    simp [max_eq_left hn,zero_pow (show m ≠ 0 by omega),pow_nonneg (le_max_left _ _) _]

private theorem strip (N : ℕ) {m : ℕ} (hm : 0 < m) (B w : ℝ) (hw : 0 ≤ w) :
    (↑(m+1) : ℝ)*w * (∑ i : Fin N, max 0 (B-w*((i.val : ℝ)+1))^m) ≤ max 0 B^(m+1) := by
  induction N generalizing B with
  | zero => simp [pow_nonneg (le_max_left _ _) _]
  | succ N ih =>
    rw [Fin.sum_univ_succ,mul_add]
    simp only [Fin.val_zero,Nat.cast_zero,zero_add,mul_one,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    simp_rw [show ∀ i : Fin N, B - w * ((i.val : ℝ) + 1 + 1) = (B-w)-w*((i.val : ℝ)+1) by
      intro i; ring]
    simpa only [Nat.cast_add,Nat.cast_one] using (add_le_add (le_refl _) (ih (B-w))).trans (strip_step hm B w hw)

private theorem split_sum {m N : ℕ} (f : (Fin (m+1) → Fin N) → ℝ) :
    (∑ v, f v) = ∑ i : Fin N, ∑ v : Fin m → Fin N, f (Fin.cons i v) := by
  calc
    _ = ∑ z : Fin N × (Fin m → Fin N), f (Fin.cons z.1 z.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Fin N)) _ _
        (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

private theorem simplex_fin {m : ℕ} (N : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (B : ℝ) :
    (↑(m+1).factorial : ℝ) * (∏ i, w i) *
      (∑ v : Fin m → Fin N, max 0 (B - ∑ i, w i*((v i).val+1 : ℝ))) ≤ max 0 B^(m+1) := by
  induction m generalizing B with
  | zero => simp
  | succ m ih =>
    let y := w 0
    let ws := fun i : Fin m => w i.succ
    let C := (↑(m+1).factorial : ℝ) * ∏ i, ws i
    rw [split_sum,Fin.prod_univ_succ,Nat.factorial_succ,Nat.cast_mul]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have hc (i : Fin N) := ih ws (fun j => hw j.succ) (B-y*((i.val : ℝ)+1))
    have he (i : Fin N) (v : Fin m → Fin N) :
        B - (w 0*((i.val : ℝ)+1) + ∑ j, w j.succ*((v j).val+1 : ℝ)) =
          B-y*((i.val : ℝ)+1) - ∑ j, ws j*((v j).val+1 : ℝ) := by dsimp [y,ws]; ring
    simp_rw [he]
    rw [show (↑(m+1+1) : ℝ) * ↑(m+1).factorial * (w 0 * ∏ j : Fin m, w j.succ) =
      ((↑(m+1+1) : ℝ)*y)*C by dsimp [y,ws,C]; ring, mul_assoc, Finset.mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hc i)) _)
      (strip N (m := m+1) (by omega) B y (hw 0))
    exact mul_nonneg (Nat.cast_nonneg _) (hw 0)

/-- Exact upper bound for a right-endpoint grid with one weight per
coordinate. -/
theorem simplex {J : Type*} [Fintype J] [DecidableEq J] (N : ℕ) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) (B : ℝ) :
    (↑(Fintype.card J+1).factorial : ℝ) * (∏ i, w i) *
      (∑ v : J → Fin N, max 0 (B - ∑ i, w i*((v i).val+1 : ℝ))) ≤
        max 0 B^(Fintype.card J+1) := by
  classical
  let e := Fintype.equivFin J
  have h₁ : ∏ i, w i = ∏ i, w (e.symm i) :=
    Fintype.prod_equiv e _ _ (fun i => by simp)
  have h₂ (v : J → Fin N) :
      ∑ i, w i*((v i).val+1 : ℝ) = ∑ i, w (e.symm i)*((v (e.symm i)).val+1 : ℝ) :=
    Fintype.sum_equiv e _ _ (fun i => by simp)
  have h₃ :
      (∑ v : J → Fin N, max 0 (B - ∑ i, w i*((v i).val+1 : ℝ))) =
        ∑ v : Fin (Fintype.card J) → Fin N, max 0 (B - ∑ i, w (e.symm i)*((v i).val+1 : ℝ)) := by
    apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin N)))
    intro v
    rw [h₂ v]
    rfl
  rw [h₁,h₃]
  exact simplex_fin N _ (fun i => hw _) B

end HilbertQuarter.MeshGrid
