import MeshJetScales

/-!
# Comparing a dominant support with the full volume-matched depth
-/
noncomputable section
namespace HilbertQuarter.MeshSupport
open Mesh Lower

theorem baseRadius_fraction (m : ℕ) {x y b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hxy : b*x ≤ y) :
    b*baseRadius m x ≤ baseRadius m y := by
  have hRx := baseRadius_nonneg m hx
  have hRy := baseRadius_nonneg m hy
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) hRy
  rw [mul_pow,baseRadius_pow m hx,baseRadius_pow m hy]
  have hbpow : b^(m+1) ≤ b := by
    simpa [pow_one] using pow_le_pow_of_le_one hb hb₁ (show 1 ≤ m+1 by omega)
  calc
    _ ≤ b*((fac (m+1):ℝ)*x) := mul_le_mul_of_nonneg_right hbpow (by positivity)
    _ = (fac (m+1):ℝ)*(b*x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)

theorem dominant_depth {m e n v : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (hv : (1-ε/4)*(n:ℝ) ≤ v) :
    ⌊(1-ε)*baseRadius m ((n:ℝ)/e)⌋₊ ≤ ⌊(1-ε/4)*baseRadius m ((v:ℝ)/e)⌋₊ := by
  have hb : 0 ≤ 1-ε/4 := by linarith
  have hRp := baseRadius_fraction m
    (show 0 ≤ (n:ℝ)/e by positivity) (show 0 ≤ (v:ℝ)/e by positivity) hb (by linarith)
    (show (1-ε/4)*((n:ℝ)/e) ≤ (v:ℝ)/e from by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hv (Nat.cast_nonneg _))
  have hR := baseRadius_nonneg m (show 0 ≤ (n:ℝ)/e by positivity)
  apply Nat.floor_mono
  calc
    _ ≤ ((1-ε/4)^2)*baseRadius m ((n:ℝ)/e) := by
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hε,sq_nonneg ε]) hR
    _ = (1-ε/4)*((1-ε/4)*baseRadius m ((n:ℝ)/e)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hRp hb

end HilbertQuarter.MeshSupport
