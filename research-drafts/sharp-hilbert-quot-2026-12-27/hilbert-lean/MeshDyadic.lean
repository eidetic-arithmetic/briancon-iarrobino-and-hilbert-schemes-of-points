import MeshRectanglePrice
import MeshExterior

/-!
# The dyadic boxes outside the central region
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Box
open scoped Classical
variable {U : Type} [Fintype U] [DecidableEq U] {e n : ℕ}

def dyadic (x : ℕ) := Nat.log 2 (x+1)
def dyadicWidth (x : ℕ) : ℕ := 2^x

theorem dyadic_mem (x : ℕ) :
    dyadicWidth (dyadic x)-1 ≤ x ∧
      x < dyadicWidth (dyadic x)-1 + dyadicWidth (dyadic x) := by
  have h := Nat.pow_log_le_self 2 (x := x+1) (by omega)
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x+1)
  have hp : 0 < dyadicWidth (dyadic x) := by unfold dyadicWidth; positivity
  unfold dyadic dyadicWidth at *
  rw [pow_succ] at h'
  omega

theorem dyadic_volume (D : ℕ) [NeZero D] {O : Finset (Idx U e n)}
    (hO : Down O) {x : Idx U e n} (hx : x ∈ band O (grid D O))
    (b C : ℕ) (h : size O x.1 * (2^D)^Fintype.card U ≤ 2^(Fintype.card U*b+C)) :
    ∑ i, dyadic (exponents x i) ≤ Fintype.card U*b+C := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← Finset.prod_pow_eq_pow_sum]
  refine (prod_le_prod fun i _ => Nat.pow_log_le_self _ (Nat.succ_ne_zero (exponents x i))).trans ?_
  exact (outer_product D hO (mem_filter.mp hx).1).trans h

theorem dyadic_cost (l : U → ℕ) {j k : U} (hjk : l k ≤ l j) :
    rectanglePrice (fun i => dyadicWidth (l i)) j k ≤
      (rectangleFactor (Fintype.card U) * Real.sqrt 2) *
        (2 : ℝ)^((∑ i, (l i : ℝ)) - ((l j : ℝ)+l k)/2) := by
  have hpos (i : U) : 0 < dyadicWidth (l i) := by unfold dyadicWidth; positivity
  have hl : dyadicWidth (l k) ≤ dyadicWidth (l j) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hjk
  apply (rectanglePrice_le _ hpos hl).trans_eq
  simp only [dyadicWidth,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_eq_rpow]
  have hp : (0:ℝ) < 2 := by norm_num
  rw [Real.rpow_sub hp,mul_div_assoc]
  congr 1
  congr 1
  · simp_rw [← Real.rpow_natCast]
    rw [← Real.rpow_sum_of_pos hp]
  · rw [← pow_add,← Real.rpow_natCast ((2:ℝ)) (l j+l k),← Real.rpow_mul hp.le]
    push_cast
    congr 1
    ring


def tailRatio (U : Type) [Fintype U] : ℝ :=
  (2:ℝ)^(-(1:ℝ)/(4*(Fintype.card U : ℝ)^2))

omit [DecidableEq U] in
theorem tailRatio_pos : 0 < tailRatio U := Real.rpow_pos_of_pos (by norm_num) _

omit [DecidableEq U] in
theorem tailRatio_lt_one (hr : 3 ≤ Fintype.card U) : tailRatio U < 1 := by
  have h : (0:ℝ) < Fintype.card U := Nat.cast_pos.mpr (by omega)
  unfold tailRatio
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) (by positivity))

theorem exterior_boxes {L b C T : ℕ} {S : Finset (U → Fin L)}
    (j k : (U → Fin L) → U) (hr : 3 ≤ Fintype.card U)
    (hj : ∀ l ∈ S, l (k l) ≤ l (j l))
    (hk : ∀ l ∈ S, ∀ i, i ≠ j l → l i ≤ l (k l))
    (hvol : ∀ l ∈ S, (∑ i, (l i).val) ≤ Fintype.card U*b+C)
    (hout : ∀ l ∈ S, ∃ i, T ≤ displacement b (l i).val) :
    (∑ l ∈ S, rectanglePrice (fun i => dyadicWidth (l i).val) (j l) (k l)) ≤
      ((rectangleFactor (Fintype.card U) * Real.sqrt 2) *
        (2:ℝ)^(((Fintype.card U : ℝ)-1)*b+2*(C:ℝ))) *
      ((tailRatio U)^T*(2*(1-tailRatio U)⁻¹)^(Fintype.card U)) := by
  let r := (Fintype.card U : ℝ)
  have hr0 : 0 < r := Nat.cast_pos.mpr (by omega)
  let E := (rectangleFactor (Fintype.card U) * Real.sqrt 2) *
        (2:ℝ)^((r-1)*b+2*(C:ℝ))
  have hE : 0 ≤ E := by unfold E rectangleFactor; positivity
  let t := tailRatio U
  apply le_trans ?_ (mul_le_mul_of_nonneg_left (exterior_series tailRatio_pos.le
    (tailRatio_lt_one hr) b L T S hout) hE)
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  refine (dyadic_cost (fun i => (l i).val) (hj l hl)).trans ?_
  have hp : ((∑ i, (l i).val : ℕ):ℝ) ≤ ((Fintype.card U*b+C : ℕ):ℝ) :=
    Nat.cast_le.mpr (hvol l hl)
  push_cast at hp
  have ht := centered_exponent (fun i => (l i).val) b (hj l hl) (hk l hl) hr (by positivity : (0:ℝ)≤C) hp
  have hu := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ht
  have hh : (2:ℝ)^(-(∑ i, (displacement b (l i).val : ℝ))/(2*r^2)) =
      (t*t)^(∑ i, displacement b (l i).val) := by
    rw [← Nat.cast_sum]
    exact geometric_factor hr0
  rw [show (2:ℝ)^((r-1)*b+2*(C:ℝ)-(∑ i, (displacement b (l i).val : ℝ))/(2*r^2)) =
      (2:ℝ)^((r-1)*b+2*(C:ℝ)) * (t*t)^(∑ i, displacement b (l i).val) by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ)≤2),← neg_div,hh]] at hu
  unfold E
  have hF : 0 ≤ rectangleFactor (Fintype.card U) * Real.sqrt 2 := by
    unfold rectangleFactor
    positivity
  simpa only [mul_assoc,t] using mul_le_mul_of_nonneg_left hu hF

end HilbertQuarter.Mesh
