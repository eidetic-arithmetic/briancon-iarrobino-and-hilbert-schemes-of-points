import MeshCore
import MeshStaircase

/-!
# Charging rounded slopes against staircase drops
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset MeshCharge
variable {p q N : ℕ}

theorem point_charge (u : Grid p q N) (a b : ℕ) (d : ℝ)
    (v : Fin p ⊕ Fin q → ℝ) {err : ℝ}
    (ha : ∀ i : Fin p, (a:ℝ)/d ≤ v (.inl i)+err)
    (hb : ∀ i : Fin q, (b:ℝ)/d ≤ v (.inr i)+err) :
    (X u*a+Y u*b)/d ≤ ∑ i, (((u i).val : ℝ)+1) * (v i+err) := by
  rw [X,Y,add_div,Fintype.sum_sum_type]
  simp only [div_eq_mul_inv,mul_assoc,sum_mul]
  exact add_le_add
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using ha i) (by positivity)))
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hb i) (by positivity)))

variable {W : Type}

theorem weighted_average_rectangle (S : Finset W) (w f : W → ℝ)
    (favg low δ : ℝ) (hδ : 0 ≤ δ) (hf : ∀ x ∈ S, 0 ≤ f x)
    (hw : ∀ x ∈ S, low ≤ w x ∧ w x ≤ (1+δ)*low)
    (havg : (S.card : ℝ)*favg = ∑ x ∈ S, f x) (havg0 : 0 ≤ favg) :
    ∑ x ∈ S, w x*favg ≤ (1+δ)*∑ x ∈ S, w x*f x := by
  have h0 : ∑ x ∈ S, low*f x ≤ ∑ x ∈ S, w x*f x :=
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hw x hx).1 (hf x hx)
  calc
    _ ≤ ∑ _x ∈ S, (1+δ)*low*favg :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hw x hx).2 havg0
    _ = (1+δ)*low*((S.card:ℝ)*favg) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [havg,mul_assoc,mul_sum]
      exact mul_le_mul_of_nonneg_left h0 (by linarith)

end HilbertQuarter.Mesh
