import MeshInterior
import MeshRectanglePrice

/-!
# Thin cylinders for small affine slopes

The vertical width is controlled by the affine error and the sum of
the slopes across one horizontal side. The rectangular price is then
linear in this width.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι]

theorem flat_box (g : Point ι → ℝ) (w : ℕ) (a p x : Point ι) (fit : ι → ℝ)
    {L z h T : ℕ} {B E E₀ : ℝ} (hfit : ∀ i, 0 ≤ fit i ∧ fit i ≤ B)
    (hx : ∀ i, x i ≤ p i + L ∧ p i ≤ x i + L)
    (hz : |(z : ℝ) - affineHeight g w a fit x| ≤ E)
    (hc : |(h : ℝ) - affineHeight g w a fit p| ≤ E₀)
    (hT : E + E₀ + Fintype.card ι * ((L : ℝ) * B) ≤ (T : ℝ)) :
    h - T ≤ z ∧ z < (h - T) + (2 * T + 1) := by
  have h₁ := affineHeight_sub_le g w a fit hfit x p L (fun i => (hx i).2)
  have h₂ := affineHeight_sub_le g w a fit hfit p x L (fun i => (hx i).1)
  have hlo : (h : ℝ) ≤ z + T := by
    linarith [(abs_le.mp hz).1, (abs_le.mp hc).2]
  have hhi : (z : ℝ) ≤ h + T := by
    linarith [(abs_le.mp hz).2, (abs_le.mp hc).1]
  have hlo' : h ≤ z + T := by exact_mod_cast hlo
  have hhi' : z ≤ h + T := by exact_mod_cast hhi
  omega

/-- A per-cell thin-cylinder price proportional to its base volume
sums to the same fraction of the entire root base volume. -/
theorem sum_flat_grid_price {k L : ℕ} (E : Finset (Digit ι k)) (price : Digit ι k → ℝ)
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hp : ∀ d ∈ E, price d ≤ C * (L : ℝ) ^ Fintype.card ι * η) :
    ∑ d ∈ E, price d ≤ C * ((k : ℝ) * L) ^ Fintype.card ι * η := by
  have hcard : (E.card : ℝ) ≤ (k : ℝ) ^ Fintype.card ι := by
    exact_mod_cast (E.card_le_univ.trans_eq (by simp))
  calc
    _ ≤ ∑ _ ∈ E, C * (L : ℝ) ^ Fintype.card ι * η := Finset.sum_le_sum hp
    _ = E.card * (C * (L : ℝ) ^ Fintype.card ι * η) := by simp
    _ ≤ (k : ℝ) ^ Fintype.card ι * (C * (L : ℝ) ^ Fintype.card ι * η) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [mul_pow]; ring

end HilbertQuarter.Mesh
