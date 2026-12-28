import MeshPositions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The exponent in the dyadic rectangular estimate
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset
variable {U : Type} [Fintype U] [DecidableEq U]

theorem spread {x : U → ℝ} {j k : U} (hjk' : x k ≤ x j)
    (hk : ∀ i, i ≠ j → x i ≤ x k) (hr : 3 ≤ Fintype.card U) (i : U) :
    x j - x i ≤ (Fintype.card U : ℝ) * (x j + x k) - 2 * ∑ u, x u := by
  let r := (Fintype.card U : ℝ)
  have hr' : 3 ≤ r := by dsimp [r]; exact_mod_cast hr
  let t := univ.erase j
  have ht : (t.card : ℝ) = r-1 := by
    simp only [t,card_erase_of_mem (mem_univ _),card_univ,r]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hsum : ∑ u, x u = (∑ u ∈ t, x u) + x j := (sum_erase_add _ _ (mem_univ j)).symm
  have hs : (∑ u ∈ t, x u) ≤ (r-1)*x k := by
    rw [← ht,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun u hu => hk u (mem_erase.mp hu).1
  by_cases hi : i = j
  · rw [hi,hsum]
    nlinarith only [hs,mul_nonneg (by linarith : 0 ≤ r-2) (sub_nonneg.mpr hjk')]
  have hit : i ∈ t := mem_erase.mpr ⟨hi,mem_univ _⟩
  have ht' : ((t.erase i).card : ℝ) = r-2 := by
    rw [card_erase_of_mem hit,Nat.cast_sub (Nat.succ_le_of_lt (card_pos.mpr ⟨i,hit⟩)),Nat.cast_one,ht]
    ring
  have hs' : (∑ u ∈ t.erase i, x u) ≤ (r-2)*x k := by
    rw [← ht',← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun u hu => hk u (mem_erase.mp (mem_erase.mp hu).2).1
  rw [hsum,← sum_erase_add _ _ hit]
  have he := hk i hi
  nlinarith only [hs',he,mul_nonneg (by linarith : 0 ≤ r-3) (sub_nonneg.mpr hjk')]


theorem exterior_exponent {x : U → ℝ} {j k : U} (hjk' : x k ≤ x j)
    (hk : ∀ i, i ≠ j → x i ≤ x k)
    (hr : 3 ≤ Fintype.card U) {C : ℝ} (hC : 0 ≤ C) (h : ∑ i, x i ≤ C) :
    (∑ i, x i) - (x j+x k)/2 ≤
      2*C - (∑ i, |x i|) / (2 * (Fintype.card U : ℝ)^2) := by
  let r := (Fintype.card U : ℝ)
  let S := ∑ i, x i
  let A := (x j+x k)/2
  have hr' : 3 ≤ r := by dsimp [r]; exact_mod_cast hr
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr'
  have hs : S ≤ C := h
  have hspread (i) : x j-x i ≤ 2*(r*A-S) := by
    have hh := spread hjk' hk hr i
    change x j-x i ≤ 2*((Fintype.card U : ℝ)*((x j+x k)/2)-(∑ i, x i))
    linarith only [hh]
  have htop (i) : x i ≤ x j := by
    by_cases he : i = j
    · simp [he]
    · exact (hk i he).trans hjk'
  have hM : S ≤ r*x j := by
    simpa [S,r,nsmul_eq_mul] using (sum_le_sum (s := univ) fun i _ => htop i)
  have ha (i) : |x i| ≤ |S/r| + 2*(r*A-S) := by
    have hlo : S/r ≤ x j := (div_le_iff₀ hr0).mpr (hM.trans_eq (mul_comm _ _))
    have hhi : x j ≤ S/r + 2*(r*A-S) := by
      have he : ∑ i, (x j-2*(r*A-S)) ≤ S :=
        sum_le_sum fun i _ => sub_le_comm.mp (hspread i)
      simp only [sum_const,nsmul_eq_mul,card_univ,← show r = (Fintype.card U : ℝ) from rfl] at he
      have hl := (le_div_iff₀ hr0).mpr (by linarith only [he] :
        (x j - 2*(r*A-S)) * r ≤ S)
      linarith only [hl]
    rcases abs_cases (x i) with ⟨hi,_⟩ | ⟨hi,_⟩
    · rw [hi]
      exact (htop i).trans (hhi.trans (add_le_add_left (le_abs_self _) _))
    · rw [hi]
      have hl := neg_le_abs (S/r)
      linarith only [hlo,hspread i,hl]
  have habs : ∑ i, |x i| ≤ r*(|S/r| + 2*(r*A-S)) := by
    simpa only [r,sum_const,nsmul_eq_mul,card_univ] using (sum_le_sum (s := univ) fun i _ => ha i)
  change S - A ≤ 2*C - (∑ i, |x i|) / (2*r^2)
  apply le_sub_comm.mp
  apply (div_le_iff₀ (show 0 < 2*r^2 by positivity)).mpr
  refine habs.trans ?_
  rw [abs_div,abs_of_pos hr0,mul_add,mul_div_cancel₀ _ hr0.ne']
  have habsS : |S| ≤ 2*C-S := by
    apply abs_le.mpr
    constructor <;> linarith only [hC,hs]
  have hprod := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 2*r^2-2*r-1 by nlinarith only [hr',sq_nonneg (r-3)])
  have hprod' := mul_nonneg hC
    (show 0 ≤ 2*r^2+2*r-1 by nlinarith only [hr',sq_nonneg (r-3)])
  nlinarith only [habsS,hprod,hprod']


def displacement (b j : ℕ) := (j-b)+(b-j)

theorem displacement_eq (b j : ℕ) : (displacement b j : ℝ) = |(j : ℝ)-b| := by
  rcases le_total b j with h | h
  · rw [displacement,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [displacement,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring

theorem sum_displacement {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (b L : ℕ) :
    (∑ j : Fin L, t ^ displacement b j.val) ≤ 2 * (1-t)⁻¹ := by
  let f : Fin L → Bool × Fin (L+b+1) := fun j =>
    (decide (b ≤ j.val),⟨displacement b j.val,by unfold displacement; omega⟩)
  have hi : Function.Injective f := by
    intro i j he
    have h1 : decide (b ≤ i.val) = decide (b ≤ j.val) := congrArg Prod.fst he
    have h2 : displacement b i.val = displacement b j.val := congrArg (fun x => x.2.val) he
    apply Fin.ext
    simp only [decide_eq_decide] at h1
    unfold displacement at h2
    omega
  have he : (∑ j : Fin L, t ^ displacement b j.val) ≤
      ∑ z : Bool × Fin (L+b+1), t ^ z.2.val :=
    sum_le_sum_of_injOn f hi.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => pow_nonneg ht _)
  refine he.trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← two_mul,Fin.sum_univ_eq_sum_range]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ((summable_geometric_of_lt_one ht ht').sum_le_tsum _ (fun _ _ => pow_nonneg ht _)).trans_eq
    (tsum_geometric_of_lt_one ht ht')


theorem exterior_series {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (b L T : ℕ)
    (s : Finset (U → Fin L)) (hs : ∀ j ∈ s, ∃ i, T ≤ displacement b (j i).val) :
    (∑ j ∈ s, (t*t) ^ ∑ i, displacement b (j i).val) ≤
      t^T * (2*(1-t)⁻¹)^(Fintype.card U) := by
  have hp (j) (hj : j ∈ s) : T ≤ ∑ i, displacement b (j i).val := by
    obtain ⟨i,hi⟩ := hs j hj
    exact hi.trans (single_le_sum (fun k _ => Nat.zero_le (displacement b (j k).val)) (mem_univ i))
  calc
    _ ≤ ∑ j ∈ s, t^T * t ^ ∑ i, displacement b (j i).val := by
      apply sum_le_sum
      intro j hj
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht'.le (hp j hj)) (pow_nonneg ht _)
    _ ≤ t^T * ∑ j : U → Fin L, t ^ ∑ i, displacement b (j i).val := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pow_nonneg ht _) (pow_nonneg ht _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
      simp_rw [← prod_pow_eq_pow_sum]
      rw [← Fintype.prod_sum (fun (_ : U) (j : Fin L) => t ^ displacement b j.val)]
      rw [← show (∏ _ : U, 2*(1-t)⁻¹) = (2*(1-t)⁻¹) ^ Fintype.card U by simp]
      let a := ∑ j : Fin L, t ^ displacement b j.val
      change (∏ _ : U, a) ≤ ∏ _ : U, 2*(1-t)⁻¹
      simp only [prod_const]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg ht _)
        (sum_displacement ht ht' b L) _


theorem centered_exponent (l : U → ℕ) (b : ℕ) {j k : U}
    (hjk : l k ≤ l j) (hk : ∀ i, i ≠ j → l i ≤ l k)
    (hr : 3 ≤ Fintype.card U) {C : ℝ} (hC : 0 ≤ C)
    (hs : (∑ i, (l i : ℝ)) ≤ Fintype.card U * (b : ℝ) + C) :
    (∑ i, (l i : ℝ)) - ((l j : ℝ)+l k)/2 ≤
      ((Fintype.card U : ℝ)-1)*b + 2*C -
        (∑ i, (displacement b (l i) : ℝ))/(2*(Fintype.card U : ℝ)^2) := by
  let x := fun i => (l i : ℝ) - b
  have h (i) (hi : i ≠ j) : x i ≤ x k :=
    sub_le_sub_right (Nat.cast_le.mpr (hk i hi)) _
  have h' : x k ≤ x j := sub_le_sub_right (Nat.cast_le.mpr hjk) _
  have hS : (∑ i, x i) = (∑ i, (l i : ℝ)) - Fintype.card U * (b : ℝ) := by
    simp [x,sum_sub_distrib,nsmul_eq_mul]
  have h0 : (∑ i, x i) ≤ C := by rw [hS]; linarith only [hs]
  have he := exterior_exponent h' h hr hC h0
  unfold x at he
  rw [show (∑ i, ((l i : ℝ)-b)) = ∑ i, x i from rfl,hS] at he
  simp_rw [← displacement_eq] at he
  linarith only [he]

theorem geometric_factor {S : ℕ} {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (-(S : ℝ)/(2*r^2)) = ((2 : ℝ)^(-(1:ℝ)/(4*r^2)) *
        (2 : ℝ)^(-(1:ℝ)/(4*r^2)))^S := by
  have ht : 0 < (2 : ℝ) := by norm_num
  rw [← Real.rpow_add ht]
  rw [← Real.rpow_natCast ((2:ℝ)^(-(1:ℝ)/(4*r^2) + -(1:ℝ)/(4*r^2))) S,
    ← Real.rpow_mul ht.le]
  congr 1
  have hpos := Real.rpow_pos_of_pos hr (2:ℝ)
  field_simp
  ring


end HilbertQuarter.Mesh
