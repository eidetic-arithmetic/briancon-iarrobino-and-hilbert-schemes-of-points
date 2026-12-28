import MeshSupportNear

/-! # Numerical concentration for smooth geometric support -/
noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.MeshSupport
open Mesh Lower

/-- A near-leading sum of local parameter costs has a dominant length and
a near-leading contribution at that length. Only the exact length sum
and the uniform scalar cost are used. -/
theorem uniform_support_budget {m : ℕ} (hm : 2 ≤ m) {ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧
      ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K : Type) [Field K], ∃ D : ℕ → ℕ,
        (∀ v, topologicalKrullDim (QuotScheme.scheme K true m e v) ≤ ↑(D v)) ∧
        ∀ {l : ℕ} (v : Fin l → ℕ) (y : Fin l → ℕ),
          (∀ i, 0 < v i) → (∑ i, v i) = n → (∀ i, y i ≤ D (v i)) →
          (1-ζ)*rankDimension m e n ≤ (((m+1)*l + ∑ i, y i : ℕ):ℝ) →
          ∃ i, (1-ε)*(n:ℝ) < v i ∧ n ≤ 2*v i ∧
            (1-τ)*rankDimension m e (v i) ≤ (y i:ℝ) := by
  let w := min (min ε (τ/24)) (1/4)
  have hw : 0 < w := lt_min (lt_min hε (by positivity)) (by norm_num)
  have hwε : w ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hwτ : w ≤ τ/24 := (min_le_left _ _).trans (min_le_right _ _)
  have hw1 : w ≤ 1/4 := min_le_right _ _
  let α := 2*exponent m
  have hα : 1 < α := (by norm_num : (1:ℝ)<4/3).trans_le (exponent_lower hm)
  have hα₀ : 0 ≤ α := zero_le_one.trans hα.le
  let b := (1-w)^(α-1)
  have hb1 : b < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by linarith)
  let δ := min (min τ (1-b)) 1 / 16
  have hδ : 0 < δ := div_pos (lt_min (lt_min hτ (sub_pos.mpr hb1)) zero_lt_one) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have h : min (min τ (1-b)) (1:ℝ) ≤ 1 := min_le_right _ _
    unfold δ
    linarith
  have hδb : 16*δ ≤ 1-b := by
    have h := (min_le_left (min τ (1-b)) (1:ℝ)).trans (min_le_right τ (1-b))
    unfold δ
    linarith only [h]
  have hδτ : 16*δ ≤ τ := by
    have h := (min_le_left (min τ (1-b)) (1:ℝ)).trans (min_le_left τ (1-b))
    unfold δ
    linarith only [h]
  obtain ⟨B,hD⟩ := uniform_local_cost hm hδ
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 (((B:ℝ)+(m+1))*(4*(fac m:ℝ)^2)/δ))
  have hJ1 : 1 ≤ J := Nat.cast_le.mp ((le_max_left _ _).trans hJ.le)
  have hJbudget : ((B:ℝ)+(m+1))*(4*(fac m:ℝ)^2) ≤ δ*(J:ℝ) := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hJ.le)
    linarith only [h]
  refine ⟨δ,hδ,J^3,pow_pos (Nat.succ_le_iff.mp hJ1) _,?_⟩
  intro e n he hn K _
  obtain ⟨D,hpunct,hlocal⟩ := hD e he K
  refine ⟨D,hpunct,?_⟩
  intro l v y hv hvol hy hnear
  let E := rankDimension m e n
  let A := (1+δ)*rankPower m e
  let C := ((B*e : ℕ):ℝ)
  have hA : 0 ≤ A := mul_nonneg (by linarith) (rankPower_nonneg m e)
  have hn0 : 0 < n := (Nat.mul_pos (pow_pos (Nat.succ_le_iff.mp hJ1) _) he).trans_le hn
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr he
  have hE : 0 < E := by
    have hh : 0 < baseArea m ((n:ℝ)/e) := area_pos _ (div_pos (Nat.cast_pos.mpr hn0) he')
    unfold E rankDimension
    positivity
  have hlin : (C+((m+1:ℕ):ℝ))*n ≤ δ*E := by
    apply le_trans _ (linear_absorbs hm he hJ1 hn hδ hJbudget)
    have he1 : (1:ℝ) ≤ e := by exact_mod_cast he
    unfold C
    push_cast
    nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity)
      (sub_nonneg.mpr he1)) (Nat.cast_nonneg (α := ℝ) n)]
  have hpN : A*(n:ℝ)^α = (1+δ)*E := by rw [mul_assoc,← rankDimension_eq_power]

  have hlocal' (i : Fin l) : (y i:ℝ) ≤ A*(v i:ℝ)^α + C*v i :=
    (Nat.cast_le.mpr (hy i)).trans (hlocal (v i))
  have hl : l ≤ n := by
    calc
      l = ∑ _ : Fin l, (1:ℕ) := by simp
      _ ≤ ∑ i, v i := Finset.sum_le_sum fun i _ => hv i
      _ = n := hvol
  have hbase : (((m+1)*l:ℕ):ℝ) ≤ (((m+1)*n:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left (m+1) hl)
  have hnearSum : (1-δ)*E ≤ (((m+1)*l:ℕ):ℝ) + ∑ i, (y i:ℝ) := by
    exact_mod_cast hnear
  have hneg : (1+δ)*b+δ < 1-δ := by
    nlinarith only [hδb,hδ,mul_nonneg hδ.le (sub_nonneg.mpr hb1.le)]
  obtain ⟨p,hp⟩ : ∃ p : Fin l, (1-w)*(n:ℝ) < v p := by
    by_contra! h
    have hsum := sum_support_cost v (fun i => (y i:ℝ)) hα.le hA hvol h hlocal'
    have heq : A*(n:ℝ)*((1-w)*(n:ℝ))^(α-1) = ((1+δ)*E)*b := by
      rw [Real.mul_rpow (by linarith) (Nat.cast_nonneg _)]
      unfold b
      rw [show A*(n:ℝ)*((1-w)^(α-1)*(n:ℝ)^(α-1)) =
        (A*((n:ℝ)^(1:ℝ)*(n:ℝ)^(α-1)))*(1-w)^(α-1) by rw [Real.rpow_one]; ring]
      rw [← Real.rpow_add (Nat.cast_pos.mpr hn0),show 1+(α-1) = α by ring,hpN]
    rw [heq] at hsum
    have hh := mul_lt_mul_of_pos_right hneg hE
    push_cast at hbase
    push_cast at hnearSum hlin
    linarith only [hnearSum,hsum,hbase,hlin,hh]
  let z := v p
  have hvn : z ≤ n :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (v i)) (Finset.mem_univ p)).trans_eq hvol
  have htail : ((n-z:ℕ):ℝ) ≤ w*n := by
    rw [Nat.cast_sub hvn]
    linarith only [hp]
  have htailPow : A*((n-z:ℕ):ℝ)^α ≤ (1+δ)*E*w := by
    have hwα : w^α ≤ w := by
      have hd := Real.rpow_le_rpow_of_exponent_ge hw (hw1.trans (by norm_num)) hα.le
      simpa only [Real.rpow_one] using hd
    calc
      _ ≤ A*(w*n)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) htail hα₀) hA
      _ = ((1+δ)*E)*w^α := by
        rw [Real.mul_rpow hw.le (Nat.cast_nonneg _), ← hpN]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwα (by positivity)
  have hbill : (((m+1)*n:ℕ):ℝ) + C*((n-z:ℕ):ℝ) ≤ δ*E := by
    push_cast
    have hc : 0 ≤ C := by unfold C; positivity
    have h0 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n z)) hc
    push_cast at hlin
    linarith only [h0,hlin]

  have htailVol : (∑ i ∈ Finset.univ.erase p, v i) = n-z := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin l)) v (Finset.mem_univ p)
    rw [hvol] at h
    omega
  have htailBill := tail_support_cost p v (fun i => (y i:ℝ)) hα.le hA hlocal'
  dsimp only at htailBill
  rw [htailVol] at htailBill
  have hY := Finset.sum_erase_add (Finset.univ : Finset (Fin l)) (fun i => (y i:ℝ))
    (Finset.mem_univ p)
  have hBudget : (1-δ)*E ≤ (y p:ℝ) + A*((n-z:ℕ):ℝ)^α + C*((n-z:ℕ):ℝ) +
      (((m+1)*n:ℕ):ℝ) := by
    linarith only [hnearSum,hY,htailBill,hbase]
  have hfee : (1+δ)*w + 2*δ ≤ τ := by
    nlinarith only [hwτ,hδτ,mul_nonneg hw.le (sub_nonneg.mpr hδ1)]
  have hCount : (y p:ℝ) ≥ (1-τ)*E := by
    have h1 := mul_le_mul_of_nonneg_right hfee hE.le
    linarith only [hBudget,htailPow,hbill,h1]
  have hεv : (1-ε)*(n:ℝ) < (z:ℝ) := (mul_le_mul_of_nonneg_right
    (sub_le_sub_left hwε 1) (Nat.cast_nonneg _)).trans_lt hp
  have hv2 : n ≤ 2*z := by
    have hh := mul_le_mul_of_nonneg_right hw1 (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (show (n:ℝ) ≤ 2*z by linarith only [hp,hh,Nat.cast_nonneg (α := ℝ) n])
  have hV := rankDimension_monotone m e hvn
  refine ⟨p,hεv,hv2,?_⟩
  by_cases ht : τ ≤ 1
  · exact (mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr ht)).trans hCount
  · have hV0 : 0 ≤ rankDimension m e z := by unfold rankDimension; positivity
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hV0).trans (Nat.cast_nonneg _)

end HilbertQuarter.MeshSupport
