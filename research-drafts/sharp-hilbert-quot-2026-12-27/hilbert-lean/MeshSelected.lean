import MeshErrors
import MeshCentralInstance

/-!
# Transferring the selected dyadic scales to the central instance
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Box Staircase Lower CentralReady
open scoped Classical

theorem numeratorCap_le {s : ℕ} {M γ : ℝ} (hM : 1 ≤ M) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    (numeratorCap s M γ : ℝ) ≤ (CentralReady.denominator s : ℝ)*(M+2) := by
  unfold numeratorCap
  have hD : (1:ℝ) ≤ CentralReady.denominator s := by
    exact_mod_cast (show 0 < CentralReady.denominator s by unfold CentralReady.denominator; positivity)
  have hc := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (CentralReady.denominator s : ℝ)*(M+γ) by positivity)
  nlinarith only [hc,hD,mul_nonneg (Nat.cast_nonneg (α := ℝ) (CentralReady.denominator s))
    (sub_nonneg.mpr hγ')]

theorem width_floor (b T ℓ A j Q : ℕ) (hb : ℓ*A+Q ≤ b) :
    Q ≤ width A (2^ℓ) (lastWidth b T ℓ A) j := by
  have h0 : Q ≤ b+T-ℓ*A := by omega
  exact (h0.trans Nat.lt_two_pow_self.le).trans (width_last _ _ _ _ (by positivity))

theorem radius_relative {ρ r w k : ℕ} (hr : 0 < r) (hk : 0 < k) (hρ : r*ρ ≤ w)
    {κ : ℝ} (hκ : 1/(r:ℝ) ≤ κ) : (ρ:ℝ) ≤ κ*((k*w : ℕ):ℝ) := by
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hp : (ρ:ℝ)*(r:ℝ) ≤ ((k*w : ℕ):ℝ) := by
    rw [mul_comm]
    exact_mod_cast hρ.trans (Nat.le_mul_of_pos_left _ hk)
  have hp' := (le_div_iff₀ hr').mpr hp
  rw [show ((k*w:ℕ):ℝ)/(r:ℝ) = (1/(r:ℝ))*((k*w:ℕ):ℝ) by ring] at hp'
  exact hp'.trans (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _))

theorem err_relative {m k w : ℕ} {B η κ : ℝ} (hk : 0 < k)
    (hκ : (m:ℝ)*(η+(3*B+η)/(k:ℝ)) ≤ κ) :
    (m:ℝ)*(k*(w:ℝ)*η + w*(3*B+η)) ≤ κ*((k*w:ℕ):ℝ) := by
  have he := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℝ) (k*w))
  have hK : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  push_cast at he ⊢
  convert he using 1
  field_simp

end HilbertQuarter.Mesh
