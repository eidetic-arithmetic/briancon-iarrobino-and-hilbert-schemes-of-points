import MeshPositions
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-!
# The dimension scale for varying generator rank
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Lower

def exponent (m : ℕ) : ℝ := (m : ℝ) / (m+1)

def baseArea (m : ℕ) (v : ℝ) : ℝ :=
  ((fac (m+1) : ℝ)*v)^exponent m / (fac m : ℝ)

def rankDimension (m e n : ℕ) : ℝ :=
  ((e : ℝ)*baseArea m ((n : ℝ)/e))^2/4

theorem exponent_nonneg (m : ℕ) : 0 ≤ exponent m := by unfold exponent; positivity

theorem exponent_le_one (m : ℕ) : exponent m ≤ 1 := by
  unfold exponent
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem fac_pos (m : ℕ) : 0 < fac m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem area_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ baseArea m x := by
  have h := Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg (fac (m+1))) hx) (exponent m)
  exact div_nonneg h (Nat.cast_nonneg _)

theorem area_pos (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < baseArea m x := by
  have hm : 0 < (fac m : ℝ) := Nat.cast_pos.mpr (fac_pos m)
  have hr : 0 < (fac (m+1) : ℝ) := Nat.cast_pos.mpr (fac_pos (m+1))
  exact div_pos (Real.rpow_pos_of_pos (mul_pos hr hx) _) hm


theorem aggregate_area (m : ℕ) {e : ℕ} (he : 0 < e) (h : Fin e → ℕ) :
    ∑ j, baseArea m (h j) ≤ (e : ℝ) * baseArea m ((∑ j, (h j : ℝ)) / e) := by
  let w : Fin e → ℝ := fun _ => (e : ℝ)⁻¹
  have he' : 0 < (e : ℝ) := Nat.cast_pos.mpr he
  have hw : (∑ j, w j) = 1 := by
    simp [w,nsmul_eq_mul,he'.ne']
  have hc := (Real.concaveOn_rpow (exponent_nonneg m) (exponent_le_one m)).le_map_sum
    (t := univ) (w := w) (p := fun j => (fac (m+1) : ℝ)*(h j : ℝ))
    (fun _ _ => inv_nonneg.mpr he'.le) hw (fun j _ => show 0 ≤ (fac (m+1) : ℝ)*(h j : ℝ) from by positivity)
  simp only [w,smul_eq_mul,← mul_sum] at hc
  have h0 : 0 < (fac m : ℝ) := Nat.cast_pos.mpr (fac_pos m)
  have hf : (e : ℝ)⁻¹ * ((fac (m+1) : ℝ) * ∑ j, (h j : ℝ)) =
      (fac (m+1) : ℝ) * ((∑ j, (h j : ℝ)) / (e : ℝ)) := by ring
  rw [hf] at hc
  unfold baseArea
  simp only [div_eq_mul_inv,← sum_mul]
  refine (mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ he').mp hc) (inv_nonneg.mpr h0.le)).trans_eq ?_
  ring


theorem exponent_lower {m : ℕ} (hm : 2 ≤ m) : (4:ℝ)/3 ≤ 2*exponent m := by
  unfold exponent
  have hp : (0:ℝ) < m+1 := by positivity
  calc
    (4:ℝ)/3 ≤ (2*(m:ℝ))/(m+1) := (le_div_iff₀ hp).mpr (by linarith [(show (2:ℝ) ≤ m by exact_mod_cast hm)])
    _ = _ := by ring

theorem scale_power {m e n : ℕ} (hm : 2 ≤ m) (he : 0 < e) (hn : e ≤ n) :
    (e : ℝ)^2 * ((n : ℝ)/e)^((4:ℝ)/3) ≤ (4*(fac m : ℝ)^2)*rankDimension m e n := by
  let H := (n : ℝ)/e
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hH : 1 ≤ H := (one_le_div he').mpr (Nat.cast_le.mpr hn)
  have hF : (1:ℝ) ≤ fac (m+1) := by exact_mod_cast fac_pos (m+1)
  have hfac : (fac m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fac_pos m)).ne'
  have hB : H^((4:ℝ)/3) ≤ ((fac (m+1) : ℝ)*H)^(2*exponent m) := by
    apply (Real.rpow_le_rpow_of_exponent_le hH (exponent_lower hm)).trans
    exact Real.rpow_le_rpow (zero_le_one.trans hH) (le_mul_of_one_le_left (zero_le_one.trans hH) hF)
      (mul_nonneg (by norm_num) (exponent_nonneg m))
  rw [show (4*(fac m : ℝ)^2)*rankDimension m e n = (e : ℝ)^2 *
      ((fac (m+1) : ℝ)*H)^(2*exponent m) by
    unfold rankDimension baseArea
    change (4*(fac m : ℝ)^2)*(((e:ℝ)*(((fac (m+1):ℝ)*H)^exponent m/(fac m:ℝ)))^2/4) = _
    rw [mul_comm 2 (exponent m),Real.rpow_mul (by positivity),Real.rpow_two]
    field_simp]
  exact mul_le_mul_of_nonneg_left hB (sq_nonneg (e : ℝ))

theorem grid_record_bound {U : Type} [Fintype U] [DecidableEq U]
    {m e n D k : ℕ} [NeZero D] (O : Finset (Box.Idx U e n))
    (hD : Fintype.card U * 4 = D)
    (hm : 2 ≤ m) (he : 0 < e) (hn : e ≤ n) (hsize : O.card = n)
    (hk : k^12 * Box.gridFactor D (Fintype.card U)^3 * e ≤ n) :
    (k : ℝ) * (Box.bill D O : ℝ) ≤ (4*(fac m : ℝ)^2)*rankDimension m e n := by
  let H := (n : ℝ)/e
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hH : 0 ≤ H := by positivity
  have hpow := Box.bill_small D O hD k (by omega) (by omega)
  rw [hsize] at hpow
  have hc : ((k : ℝ) * (Box.bill D O : ℝ))^12 ≤ (e : ℝ)^8 * (n : ℝ)^16 := by
    exact_mod_cast hpow
  have heq : (((e : ℝ)^2 * H^((4:ℝ)/3)))^12 = (e : ℝ)^8 * (n : ℝ)^16 := by
    rw [mul_pow,← Real.rpow_natCast (H^((4:ℝ)/3)) 12,← Real.rpow_mul hH,
      show ((4:ℝ)/3)*((12:ℕ):ℝ) = ((16:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    unfold H
    field_simp
  rw [← heq] at hc
  exact ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide)).mp hc).trans
    (scale_power hm he hn)

end HilbertQuarter.Mesh
