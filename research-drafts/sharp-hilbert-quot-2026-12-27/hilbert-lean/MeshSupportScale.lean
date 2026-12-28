import MeshAffineUpper
import MeshSupportTail

/-!
# Uniform support costs for the actual affine schemes
-/
noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.MeshSupport
open Mesh Lower ChartRing ChartPoints MatrixChart Parameters Module

def rankPower (m e : ℕ) : ℝ :=
  (e:ℝ)^2 * (((fac (m+1):ℝ)/e)^(2*exponent m)) / (4*(fac m:ℝ)^2)

theorem rankPower_nonneg (m e : ℕ) : 0 ≤ rankPower m e := by
  unfold rankPower
  positivity

theorem rankDimension_eq_power (m e n : ℕ) :
    rankDimension m e n = rankPower m e * (n:ℝ)^(2*exponent m) := by
  have hp : 0 ≤ (fac (m+1):ℝ)/e := by positivity
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  unfold rankDimension rankPower baseArea
  rw [show (fac (m+1):ℝ)*((n:ℝ)/e) = ((fac (m+1):ℝ)/e)*n by ring]
  rw [mul_pow,div_pow]
  have hpow : ((((fac (m+1):ℝ)/e)*n)^exponent m)^2 =
      (((fac (m+1):ℝ)/e)*n)^(2*exponent m) := by
    rw [mul_comm 2,Real.rpow_mul (mul_nonneg hp hn),Real.rpow_two]
  rw [hpow,Real.mul_rpow hp hn]
  ring

theorem rankDimension_monotone (m e : ℕ) : Monotone (rankDimension m e) := by
  intro v n hv
  rw [rankDimension_eq_power,rankDimension_eq_power]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hv)
    (mul_nonneg (by norm_num) (exponent_nonneg m))) (rankPower_nonneg m e)

theorem coarse_upper (K : Type) [Field K] (m e n : ℕ) (p : Bool) :
    topologicalKrullDim (QuotScheme.scheme K p m e n) ≤ ↑((e+(m+1)*n)*n) := by
  rw [QuotScheme.dim_eq]
  exact Atlas.bound

theorem uniform_local_cost {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ e : ℕ, 0 < e → ∀ (K : Type) [Field K], ∃ D : ℕ → ℕ,
      (∀ v, topologicalKrullDim (QuotScheme.scheme K true m e v) ≤ ↑(D v)) ∧
      ∀ v, (D v : ℝ) ≤ (1+δ)*rankPower m e*(v:ℝ)^(2*exponent m) + ((B*e : ℕ):ℝ)*v := by
  obtain ⟨C,hC⟩ := QuotScheme.affine_upper hm hδ
  let B := (m+1)*C+1
  refine ⟨B,fun e he K _ => ?_⟩
  let D (v : ℕ) := if C*e ≤ v then ⌊(1+δ)*rankDimension m e v⌋₊ else (e+(m+1)*v)*v
  refine ⟨D,?_,?_⟩
  · intro v
    unfold D
    split_ifs with hv
    · exact hC e v he hv K true
    · exact coarse_upper K m e v true
  · intro v
    have hscale : 0 ≤ (1+δ)*rankDimension m e v := by unfold rankDimension; positivity
    rw [mul_assoc (1+δ),← rankDimension_eq_power]
    unfold D
    split_ifs with hv
    · exact (Nat.floor_le hscale).trans (le_add_of_nonneg_right (by positivity))
    · refine le_trans ?_ (le_add_of_nonneg_left hscale)
      have hlin : e+(m+1)*v ≤ B*e := by
        calc
          _ ≤ e+(m+1)*(C*e) := Nat.add_le_add_left
            (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_ge hv))) _
          _ = _ := by unfold B; ring
      exact_mod_cast Nat.mul_le_mul_right v hlin

theorem linear_absorbs {m e n Q : ℕ} (hm : 2 ≤ m) (he : 0 < e)
    (hQ : 1 ≤ Q) (hn : Q^3*e ≤ n) {δ C : ℝ} (hδ : 0 < δ)
    (hbig : C*(4*(fac m:ℝ)^2) ≤ δ*Q) :
    C*(e:ℝ)*n ≤ δ*rankDimension m e n := by
  have he' : (0:ℝ)<e := Nat.cast_pos.mpr he
  let H := (n:ℝ)/e
  have hH : (Q:ℝ)^3 ≤ H := (le_div_iff₀ he').mpr (by exact_mod_cast hn)
  have hH' : (1:ℝ) ≤ H := (one_le_pow₀ (Nat.cast_le.mpr hQ)).trans hH
  have hen : e ≤ n := by exact_mod_cast (one_le_div he').mp hH'
  have hfactor : 0 < (4*(fac m:ℝ)^2) := by
    have h : (0:ℝ) < fac m := Nat.cast_pos.mpr (fac_pos m)
    positivity
  have ht : (e:ℝ)*H = n := by unfold H; field_simp
  have hpower : (e:ℝ)*n*Q ≤ (e:ℝ)^2*H^((4:ℝ)/3) := by
    rw [show (4:ℝ)/3 = 1+1/3 by norm_num, Real.rpow_add (zero_lt_one.trans_le hH'), Real.rpow_one]
    have heq : (e:ℝ)*n*Q = ((e:ℝ)^2*H)*Q := by rw [← ht]; ring
    rw [heq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (third_root hH) (by positivity)
  apply le_of_mul_le_mul_right _ hfactor
  calc
    _ = (C*(4*(fac m:ℝ)^2))*((e:ℝ)*n) := by ring
    _ ≤ (δ*Q)*((e:ℝ)*n) := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (hpower.trans (scale_power hm he hen)) hδ.le
      nlinarith only [h]

end HilbertQuarter.MeshSupport
