import MeshRank

/-!
# Near equality across generator positions

The tangent deficit of the concave power controls positions with
atypical size. The scalar mesh gap controls missing low terms in
positions whose sizes are typical.
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset
open scoped Classical BigOperators

def tangentDeficit (α x : ℝ) : ℝ := 1 + α*(x-1) - x^α

private theorem tangent_nonneg {α x : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hx : 0 ≤ x) :
    0 ≤ tangentDeficit α x := by
  have h := rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith) hα₀ hα₁
  rw [show 1+(x-1) = x by ring] at h
  exact sub_nonneg.mpr h

private theorem tangent_pos {α x : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hx : 0 ≤ x) (hne : x ≠ 1) : 0 < tangentDeficit α x := by
  have h := rpow_one_add_lt_one_add_mul_self (s := x-1) (by linarith)
    (sub_ne_zero.mpr hne) hα₀ hα₁
  rw [show 1+(x-1) = x by ring] at h
  exact sub_pos.mpr h

private theorem tangent_toward_one {α x t : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hx : 0 ≤ x) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    tangentDeficit α (t*x+(1-t)) ≤ tangentDeficit α x := by
  have h := (Real.concaveOn_rpow hα₀ hα₁).2
    (show x ∈ Set.Ici 0 from hx) (show (1:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr zero_le_one)
    ht₀ (by linarith : 0 ≤ 1-t) (by ring : t+(1-t) = 1)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at h
  have hs : tangentDeficit α (t*x+(1-t)) ≤ t*tangentDeficit α x := by
    unfold tangentDeficit
    nlinarith only [h]
  exact hs.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht₁ (tangent_nonneg hα₀ hα₁ hx))

private theorem tangent_left {α x y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    tangentDeficit α y ≤ tangentDeficit α x := by
  let t := (1-y)/(1-x)
  have ht₀ : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht₁ : t ≤ 1 := by
    apply (div_le_one (by linarith : 0 < 1-x)).mpr
    linarith
  have he : t*x+(1-t) = y := by
    dsimp only [t]
    have hn : 1-x ≠ 0 := by linarith
    field_simp
    ring
  rw [← he]
  exact tangent_toward_one hα₀ hα₁ hx ht₀ ht₁

private theorem tangent_right {α x y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hy : 1 < y) (hyx : y ≤ x) : tangentDeficit α y ≤ tangentDeficit α x := by
  let t := (y-1)/(x-1)
  have ht₀ : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht₁ : t ≤ 1 := by
    apply (div_le_one (by linarith : 0 < x-1)).mpr
    linarith
  have he : t*x+(1-t) = y := by
    dsimp only [t]
    have hn : x-1 ≠ 0 := by linarith
    field_simp
    ring
  rw [← he]
  exact tangent_toward_one hα₀ hα₁ (by linarith) ht₀ ht₁

private theorem exponent_bounds {m : ℕ} (hm : 0 < m) : 0 < exponent m ∧ exponent m < 1 := by
  unfold exponent
  refine ⟨div_pos (by exact_mod_cast hm) (by positivity),?_⟩
  exact (div_lt_one (by positivity)).mpr (by linarith)

def positionGap (m : ℕ) (η δ : ℝ) : ℝ :=
  min (min (tangentDeficit (exponent m) (1-η)) (tangentDeficit (exponent m) (1+η)))
    (δ*(1-η)^exponent m)

theorem positionGap_pos {m : ℕ} (hm : 0 < m) {η δ : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hδ : 0 < δ) :
    0 < positionGap m η δ := by
  obtain ⟨hα₀,hα₁⟩ := exponent_bounds hm
  unfold positionGap
  refine lt_min (lt_min (tangent_pos hα₀ hα₁ (by linarith) (by linarith))
    (tangent_pos hα₀ hα₁ (by linarith) (by linarith))) ?_
  exact mul_pos hδ (Real.rpow_pos_of_pos (by linarith) _)

private theorem baseArea_ratio (m : ℕ) {x H : ℝ} (hx : 0 ≤ x) (hH : 0 < H) :
    baseArea m x = baseArea m H * (x/H)^exponent m := by
  unfold baseArea
  rw [div_mul_eq_mul_div,← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  have hne : H ≠ 0 := hH.ne'
  field_simp

/-- Every marked position pays a fixed fraction of the mean-position
mass. A position pays through its size deficit or through the local gap
in its mass at typical sizes. -/
theorem position_charge {m e n : ℕ} (hm : 0 < m) (he : 0 < e) (hn : 0 < n)
    (h : Fin e → ℕ) (hsum : ∑ i, h i = n) (cost err : Fin e → ℝ) (bad : Finset (Fin e))
    {η δ : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hδ : 0 < δ)
    (hbnd : ∀ i, cost i ≤ baseArea m (h i)/2 + err i)
    (hbad : ∀ i ∈ bad, 1-η ≤ (h i : ℝ)/((n : ℝ)/e) →
      (h i : ℝ)/((n : ℝ)/e) ≤ 1+η → cost i ≤ (1-δ)*(baseArea m (h i)/2) + err i) :
    (∑ i, cost i) + positionGap m η δ * (baseArea m ((n : ℝ)/e)/2) * (bad.card : ℝ) ≤
      (e : ℝ)*(baseArea m ((n : ℝ)/e)/2) + ∑ i, err i := by
  let H := (n : ℝ)/e
  let C := baseArea m H/2
  let α := exponent m
  let g := positionGap m η δ
  let x (i : Fin e) := (h i : ℝ)/H
  have hH : 0 < H := by dsimp [H]; positivity
  have hC : 0 < C := div_pos (area_pos _ hH) (by norm_num)
  obtain ⟨hα₀,hα₁⟩ := exponent_bounds hm
  have hx (i) : 0 ≤ x i := by dsimp [x]; positivity
  have hvol : ∑ i, x i = (e : ℝ) := by
    simp only [x,div_eq_mul_inv,← sum_mul]
    rw [← Nat.cast_sum,hsum]
    unfold H
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hbase (i) : baseArea m (h i)/2 = C * (x i)^α := by
    rw [baseArea_ratio m (by positivity : 0 ≤ (h i : ℝ)) hH]
    unfold C x α
    ring
  have hlocal (i : Fin e) : cost i + (if i ∈ bad then g*C else 0) ≤
      C*(1+α*(x i-1)) + err i := by
    have ht := tangent_nonneg hα₀.le hα₁.le (hx i)
    have h0 := hbnd i
    rw [hbase i] at h0
    by_cases hi : i ∈ bad
    · rw [ite_eq_left hi]
      by_cases hix : x i < 1-η
      · have ht' := tangent_left hα₀.le hα₁.le (hx i) hix.le (by linarith)
        have hg : g ≤ tangentDeficit α (1-η) :=
          (min_le_left _ _).trans (min_le_left _ _)
        have hc := mul_le_mul_of_nonneg_right (hg.trans ht') hC.le
        unfold tangentDeficit at hc
        nlinarith only [h0,hc]
      by_cases hiy : 1+η < x i
      · have ht' := tangent_right hα₀.le hα₁.le (by linarith) hiy.le
        have hg : g ≤ tangentDeficit α (1+η) :=
          (min_le_left _ _).trans (min_le_right _ _)
        have hc := mul_le_mul_of_nonneg_right (hg.trans ht') hC.le
        unfold tangentDeficit at hc
        nlinarith only [h0,hc]
      · have hloc := hbad i hi (le_of_not_gt hix) (le_of_not_gt hiy)
        rw [hbase i] at hloc
        have hg : g ≤ δ*(1-η)^α := min_le_right _ _
        have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ 1-η) (le_of_not_gt hix) hα₀.le
        have hg' := mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hpow hδ.le)) hC.le
        have hp := mul_le_mul_of_nonneg_right ht hC.le
        unfold tangentDeficit at hp
        nlinarith only [hloc,hg',hp]
    · rw [ite_eq_right hi,add_zero]
      have hp := mul_le_mul_of_nonneg_right ht hC.le
      unfold tangentDeficit at hp
      nlinarith only [h0,hp]
  have hall := sum_le_sum (s := univ) (fun i _ => hlocal i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter] at hall
  have ht : (∑ i : Fin e, C*(1+α*(x i-1))) = (e : ℝ)*C := by
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_sub_distrib,hvol]
    simp
    ring
  change (∑ i, cost i) + g*C*(bad.card : ℝ) ≤ (e : ℝ)*C + ∑ i, err i
  rw [ht] at hall
  simpa [mul_comm (g*C)] using hall

/-- A near-maximal dimension supported by the joint mass leaves at most
the indicated budget for bad positions. -/
theorem position_charge_of_dimension {m e n : ℕ} (hm : 0 < m) (he : 0 < e) (hn : 0 < n)
    (h : Fin e → ℕ) (hsum : ∑ i, h i = n) (cost err : Fin e → ℝ) (bad : Finset (Fin e))
    {η δ τ overhead dim : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hδ : 0 < δ)
    (hτ : τ ≤ 1)
    (hcost : ∀ i, 0 ≤ cost i)
    (hbnd : ∀ i, cost i ≤ baseArea m (h i)/2 + err i)
    (hbad : ∀ i ∈ bad, 1-η ≤ (h i : ℝ)/((n : ℝ)/e) →
      (h i : ℝ)/((n : ℝ)/e) ≤ 1+η → cost i ≤ (1-δ)*(baseArea m (h i)/2) + err i)
    (hdim : dim ≤ overhead + (∑ i, cost i)^2)
    (hnear : overhead + (1-τ)^2 * rankDimension m e n ≤ dim) :
    let C := baseArea m ((n : ℝ)/e)/2
    positionGap m η δ * C * (bad.card : ℝ) ≤ τ*(e : ℝ)*C + ∑ i, err i := by
  let C := baseArea m ((n : ℝ)/e)/2
  have hC : 0 ≤ C := div_nonneg (area_nonneg _ (by positivity)) (by norm_num)
  have hce : 0 ≤ (1-τ)*(e : ℝ)*C := by positivity
  have heq : (1-τ)^2 * rankDimension m e n = ((1-τ)*(e : ℝ)*C)^2 := by
    unfold rankDimension C
    ring
  have hs := sum_nonneg (s := univ) (fun i _ => hcost i)
  have hSq : ((1-τ)*(e : ℝ)*C)^2 ≤ (∑ i, cost i)^2 := by
    rw [heq] at hnear
    linarith only [hnear,hdim]
  have hsum' := (sq_le_sq₀ hce hs).mp hSq
  have hcharge := position_charge hm he hn h hsum cost err bad hη hη₁ hδ hbnd hbad
  change (∑ i, cost i) + positionGap m η δ * C * (bad.card : ℝ) ≤
    (e : ℝ)*C + ∑ i, err i at hcharge
  change positionGap m η δ * C * (bad.card : ℝ) ≤ τ*(e : ℝ)*C + ∑ i, err i
  nlinarith only [hcharge,hsum']

end HilbertQuarter.Mesh
