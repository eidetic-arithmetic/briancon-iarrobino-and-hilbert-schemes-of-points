import MeshSupportScale

/-!
# The dominant support of a near-maximal affine chart
-/
noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.MeshSupport
open Mesh Lower ChartRing ChartPoints MatrixChart Parameters Module Monomial Jets
attribute [local instance] varType

/-- Uniform concentration and retention of the parameter count on an
actual local summand, with the original generator and variable actions. -/
theorem uniform_support_near {m : ℕ} (hm : 2 ≤ m) {ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧
      ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K F : Type) [Field K] [Field F] [Algebra K F]
        (L : Frame m e) [Finite (Col L)] (_hL : Valid L n) (x : Cell L → F),
      ∀ _hx : Normal L n false (ops L x) (generators L x),
        (1-ζ)*rankDimension m e n ≤ ((count K x).toNat : ℝ) →
        ∃ (G : Type) (_ : Field G) (_ : IsAlgClosed G) (_ : Algebra K G)
          (_ : Algebra F G) (_ : IsScalarTower K F G) (_ : Algebra.IsAlgebraic F G)
          (z : Cell L → G) (p : Point (ops L z)),
          ∃ hz : Normal L n false (ops L z) (generators L z),
            z = algebraMap F G ∘ x ∧ count K z = count K x ∧
            let v := finrank G (block (ops L z) p)
            (1-ε)*(n:ℝ) < v ∧ 2*v ≥ n ∧
            ∃ (Q : Frame m e) (hQ : Valid Q v),
              let _ := colType Q hQ
              ∃ (y : Cell Q → G) (g : block (ops L z) p ≃ₗ[G] Space Q G),
                Normal Q v true (ops Q y) (generators Q y) ∧
                (∀ i a, g (restrictBlock (ops L z) hz.1 p i a) =
                  ops Q y i (g a) + p.val i • g a) ∧
                (∀ k, g (projected (ops L z) (generators L z) hz.1 p k) = generators Q y k) ∧
                (1-τ)*rankDimension m e v ≤ ((count K y).toNat : ℝ) := by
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
  intro e n he hn K F _ _ _ L _ hL x hx hnear
  obtain ⟨D,hpunct,hlocal⟩ := hD e he K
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
  have hnear' : A * (n:ℝ) * ((1-w)*(n:ℝ))^(α-1) +
      (C + ((m+1:ℕ):ℝ)) * (n:ℝ) < ((count K x).toNat : ℝ) := by
    have heq : A*(n:ℝ)*((1-w)*(n:ℝ))^(α-1) = ((1+δ)*E)*b := by
      rw [Real.mul_rpow (by linarith) (Nat.cast_nonneg _)]
      unfold b
      rw [show A*(n:ℝ)*((1-w)^(α-1)*(n:ℝ)^(α-1)) =
        (A*((n:ℝ)^(1:ℝ)*(n:ℝ)^(α-1)))*(1-w)^(α-1) by rw [Real.rpow_one]; ring]
      rw [← Real.rpow_add (Nat.cast_pos.mpr hn0),show 1+(α-1) = α by ring,hpN]
    have hneg : (1+δ)*b+δ < 1-δ := by
      nlinarith only [hδb,hδ,mul_nonneg hδ.le (sub_nonneg.mpr hb1.le)]
    rw [heq]
    have hB := mul_lt_mul_of_pos_right hneg hE
    linarith only [hnear,hlin,hB]
  obtain ⟨G,_,_,_,_,_,_,z,p,hzmap,hz,hcount,hp⟩ :=
    chart_concentration_map hL hx D hpunct hα.le hA hlocal hnear'
  let v := finrank G (block (ops L z) p)
  let _ := pointType (ops L z) hz.1

  have hvn : v ≤ n := by
    have h1 : v ≤ ∑ p : Point (ops L z), finrank G (block (ops L z) p) :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (finrank G (block (ops L z) i))) (Finset.mem_univ p)
    let _ := colType L hL
    exact h1.trans_eq ((lengths_sum (ops L z) hz.1).trans
      ((finrank_pi (R := G) (ι := Col L)).trans (col_card L hL)))
  have htail : ((n-v:ℕ):ℝ) ≤ w*n := by
    rw [Nat.cast_sub hvn]
    linarith only [hp]
  have htailPow : A*((n-v:ℕ):ℝ)^α ≤ (1+δ)*E*w := by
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
  have hbill : (((m+1)*n:ℕ):ℝ) + C*((n-v:ℕ):ℝ) ≤ δ*E := by
    push_cast
    have hc : 0 ≤ C := by unfold C; positivity
    have h0 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n v)) hc
    push_cast at hlin
    linarith only [h0,hlin]
  obtain ⟨Q,hQ,y,g,hy,hops,hgen,hBudget⟩ :=
    chart_count_at_support_equiv (K := K) hL hz p D hpunct hα.le hA hlocal
  have hεv : (1-ε)*(n:ℝ) < v := (mul_le_mul_of_nonneg_right
    (sub_le_sub_left hwε 1) (Nat.cast_nonneg _)).trans_lt hp
  have hv2 : n ≤ 2*v := by
    have hh := mul_le_mul_of_nonneg_right hw1 (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (show (n:ℝ) ≤ 2*v by linarith only [hp,hh,Nat.cast_nonneg (α := ℝ) n])
  let _ := colType Q hQ
  refine ⟨G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    z,p,hz,hzmap,hcount,hεv,hv2,Q,hQ,y,g,hy,hops,hgen,?_⟩
  rw [hcount] at hBudget
  have hV := rankDimension_monotone m e hvn
  have hfee : (1+δ)*w + 2*δ ≤ τ := by
    nlinarith only [hwτ,hδτ,mul_nonneg hw.le (sub_nonneg.mpr hδ1)]
  have hCount : ((count K y).toNat : ℝ) ≥ (1-τ)*E := by
    have h1 := mul_le_mul_of_nonneg_right hfee hE.le
    linarith only [hBudget,hnear,htailPow,hbill,h1]
  by_cases ht : τ ≤ 1
  · exact (mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr ht)).trans hCount
  · have hV0 : 0 ≤ rankDimension m e v := by unfold rankDimension; positivity
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hV0).trans (Nat.cast_nonneg _)

end HilbertQuarter.MeshSupport
