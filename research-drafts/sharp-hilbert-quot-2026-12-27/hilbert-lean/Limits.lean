import Aggregate

/-!
Integer formulation of the last limiting argument, uniform in frame rank.
A and B encode the leading coefficient to the power r as A/B.
A tolerance 1/k is imposed on the dimension, rather than on its r-th power.
The hypotheses on the geometric estimates are explicit in Certificate.
-/
namespace HilbertQuarter.Limits
open Aggregate

def scale (m e n : Nat) := e^2 * n^(2*m)

structure Certificate (m A B k e n dim : Nat) where
  points : List Point
  d : Nat
  w : Nat
  dpos : 0 < d
  total : (points.map v).sum = n
  budgets : ∀ p ∈ points, valid p e w m d
  coefficient : B * w^2 ≤ A * d^(m+1)
  /-- Includes support motion and all losses from rounding and sparse records. -/
  loss : B * (k * (dim - (points.map y).sum))^(m+1) ≤ A * scale m e n

def upper (m A B k e n dim : Nat) :=
  B * (k*dim)^(m+1) ≤ A * (k+1)^(m+1) * scale m e n

theorem main_term {m A B k e n dim : Nat} (hm : 1 ≤ m)
    (c : Certificate m A B k e n dim) :
    B * (c.points.map y).sum^(m+1) ≤ A * scale m e n := by
  have g := global_bound c.points e c.w m c.d 0 hm c.budgets (by
    intro P hp
    simp only [Nat.add_zero]
    exact Support.member_le_sum _ _ (List.mem_map.mpr ⟨P,hp,rfl⟩))
  rw [c.total, Nat.sub_zero, Nat.mul_assoc, ← Nat.pow_add,
      show m-1+(m+1) = 2*m by omega, Nat.mul_pow, Nat.mul_pow e] at g
  have h := Nat.mul_le_mul_left B g
  have t := Nat.mul_le_mul_left (e^2 * n^(2*m)) c.coefficient
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := m+1) c.dpos)
  unfold scale
  grind

theorem from_certificate {m A B k e n dim : Nat} (hm : 1 ≤ m)
    (c : Certificate m A B k e n dim) : upper m A B k e n dim := by
  let T := (c.points.map y).sum
  let U := max T (k * (dim-T))
  have hU : B * U^(m+1) ≤ A * scale m e n := by
    unfold U
    rcases Nat.le_total T (k*(dim-T)) with h|h
    · rw [Nat.max_eq_right h]; exact c.loss
    · rw [Nat.max_eq_left h]; exact main_term hm c
  have hk : k*dim ≤ (k+1)*U := by
    have a : T ≤ U := Nat.le_max_left _ _
    have b : k*(dim-T) ≤ U := Nat.le_max_right _ _
    have h := Nat.mul_le_mul_left k (show dim ≤ T+(dim-T) by omega)
    rw [Nat.mul_add] at h
    have z := Nat.mul_le_mul_left k a
    rw [Nat.add_mul,Nat.one_mul]; omega
  apply Nat.le_trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hk (m+1)))
  rw [Nat.mul_pow]
  have h := Nat.mul_le_mul_left ((k+1)^(m+1)) hU
  grind

/-- n/e tends to infinity. The same cutoff must work for every rank. -/
def uniform (P : Nat → Nat → Nat → Prop) :=
  ∀ k, 0 < k → ∃ C, ∀ e n, 0 < e → C*e ≤ n → P k e n

theorem uniform_upper (m A B : Nat) (hm : 1 ≤ m) (D : Nat → Nat → Nat)
    (bridge : uniform (fun k e n => Nonempty (Certificate m A B k e n (D e n)))) :
    uniform (fun k e n => upper m A B k e n (D e n)) := by
  intro k hk
  obtain ⟨C,h⟩ := bridge k hk
  refine ⟨C,fun e n he hn => ?_⟩
  obtain ⟨c⟩ := h e n he hn
  exact from_certificate hm c
end HilbertQuarter.Limits
