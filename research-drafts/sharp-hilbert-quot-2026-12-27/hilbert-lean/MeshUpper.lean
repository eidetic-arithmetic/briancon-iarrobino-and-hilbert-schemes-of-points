import MeshScale

/-!
# Uniform scheme bounds from the one-staircase estimate
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Box Branch Monomial ChartRing Lower
open scoped Classical
attribute [local instance] varType

def ScalarMesh (m : ℕ) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → ∃ H : ℕ,
    ∀ (E : Type) [Field E] [Infinite E] (e n : ℕ)
      (O : Finset (Idx (Var m) e n)), O.card ≤ n → Down O → Borel E (Box.order m) O →
      ∀ j : Fin e, H ≤ size O j →
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
        (P : Cells J (Fib (band O (grid ((m+1)*4) O)) j)) (D : P.Data),
        mass D.slopes D.side univ ≤ (1+δ)*baseArea m (size O j)/Real.sqrt 2

theorem coefficient_bound {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    {a A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hsmall : A*Real.sqrt 2 ≤ δ*a)
    (e : ℕ) :
    ((e : ℝ)*((1+δ)/Real.sqrt 2*a+A))^2/2 ≤ (1+8*δ)*((e : ℝ)*a)^2/4 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1+δ)/Real.sqrt 2*a+A ≤ (1+2*δ)*a/Real.sqrt 2 := by
    apply (le_div_iff₀ hs).mpr
    calc
      _ = (1+δ)*a + A*Real.sqrt 2 := by field_simp
      _ ≤ _ := by linarith
  have h2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg e)
    (add_nonneg (mul_nonneg (div_nonneg (by linarith) hs.le) ha) hA))
    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg e)) 2
  rw [show (e : ℝ)*((1+2*δ)*a/Real.sqrt 2) = ((1+2*δ)*((e : ℝ)*a))/Real.sqrt 2 by ring,
    div_pow,hsq,mul_pow] at h2
  have h3 : (1+2*δ)^2 ≤ 1+8*δ := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd')]
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((e : ℝ)*a))
  linarith only [h2,h4]


theorem uniform_upper {m : ℕ} (hm : 2 ≤ m) (hmsh : ScalarMesh m)
    {ε : ℝ} (heps : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (p : Bool),
        topologicalKrullDim (QuotScheme.scheme K p m e n) ≤ ↑⌊(1+ε)*rankDimension m e n⌋₊ := by
  let δ := min (ε/16) ((1:ℝ)/16)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hdε : 10*δ ≤ ε := by have h := min_le_left (ε/16) ((1:ℝ)/16); linarith
  obtain ⟨H,hH⟩ := hmsh hd
  let A := smallCost (Var m) ((m+1)*4) H
  have hA : 0 ≤ A := by unfold A smallCost; positivity
  let c := (1+δ) / Real.sqrt 2
  have hc : 0 ≤ c := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  let a := 4*(fac m : ℝ)^2
  have ha : 0 < a := by
    have hh : (0:ℝ)<fac m := Nat.cast_pos.mpr (fac_pos m)
    unfold a
    positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (a/δ)
  obtain ⟨Q,hQ⟩ := exists_nat_gt (max (max (A*Real.sqrt 2*fac m/δ) ((m+1:ℝ)*a/δ)) 1)
  let R := k^12*gridFactor ((m+1)*4) (m+1)^3
  refine ⟨R+Q^3+1,?_⟩
  intro e n he hn K _ p
  have hQ' : 1 ≤ Q := Nat.cast_le.mp ((le_max_right _ (1:ℝ)).trans hQ.le)
  have hQR : Q^3*e ≤ n := (Nat.mul_le_mul_right e (by omega : Q^3 ≤ R+Q^3+1)).trans hn
  have hn' : e ≤ n := (Nat.le_mul_of_pos_left e (by omega : 0 < R+Q^3+1)).trans hn
  have hgrid : R*e ≤ n := (Nat.mul_le_mul_right e (by omega : R ≤ R+Q^3+1)).trans hn
  let _ : NeZero n := ⟨(he.trans_le hn').ne'⟩
  have hkp : 0 < k := Nat.cast_pos.mp ((div_pos ha hd).trans hk)
  let Hn := (n:ℝ)/e
  let L := baseArea m Hn
  let E := rankDimension m e n
  let W := a*E/(k:ℝ) + ((e:ℝ)*(c*L+A))^2/2
  have hlocal : ∀ (F : Type) [Field F] [Infinite F] [Algebra K F]
      (O : Finset (Idx (Var m) e n)),
      Down O → Borel F (Box.order m) O → O.card = n →
      ∀ j : Fin e, ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
        (P : Cells J (Fib (band O (grid ((m+1)*4) O)) j)) (T : P.Data),
        mass T.slopes T.side univ ≤ c * baseArea m (size O j) + A := by
    intro F _ _ _ O hO hB hcard j
    by_cases ht : H ≤ size O j
    · obtain ⟨J,_,_,P,D,hD⟩ := hH F e n O hcard.le hO hB j ht
      refine ⟨J,inferInstance,inferInstance,P,D,hD.trans ?_⟩
      unfold c
      rw [div_mul_eq_mul_div]
      exact le_add_of_nonneg_right hA
    · obtain ⟨P,T,hT⟩ := small_plan (D := (m+1)*4)
        (by rw [var_card]; omega : 2 ≤ Fintype.card (Var m)) hO (show size O j ≤ H from by omega)
      exact ⟨Unit,inferInstance,inferInstance,P,T,hT.trans
        (le_add_of_nonneg_left (mul_nonneg hc (area_nonneg _ (Nat.cast_nonneg _))))⟩
  have hU := QuotScheme.charged_upper K m e n he hm hkp hn' hgrid hc hlocal
  change topologicalKrullDim (QuotScheme.scheme K true m e n) ≤ ↑⌊W⌋₊ ∧
    topologicalKrullDim (QuotScheme.scheme K false m e n) ≤ ↑((m+1)*n + ⌊W⌋₊) at hU
  have hsmall : A*Real.sqrt 2 ≤ δ*L := by
    have hp := (div_le_iff₀ hd).mp
      ((le_max_left _ _).trans ((le_max_left _ _).trans hQ.le) :
        A*Real.sqrt 2*(fac m : ℝ)/δ ≤ (Q:ℝ))
    have hQb := area_absorbs hm he hQ' hQR
    have hh := hp.trans (mul_le_mul_of_nonneg_right hQb hd.le)
    apply le_of_mul_le_mul_right _
      (show (0:ℝ)<fac m from Nat.cast_pos.mpr (fac_pos m))
    linarith only [hh]
  have hL : 0 ≤ L := area_nonneg _ (by unfold Hn; positivity)
  have hE : 0 ≤ E := by unfold E rankDimension; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have hW : W ≤ (1+9*δ)*E := by
    have hh : a/(k:ℝ) ≤ δ := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hkp)).mpr
      have ht := (div_le_iff₀ hd).mp hk.le
      linarith only [ht]
    have hs := coefficient_bound hd hd' hL hA hsmall e
    have h1 : a*E/(k:ℝ) ≤ δ*E := by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hh hE
    unfold W c
    have h2 : ((e:ℝ)*((1+δ)/Real.sqrt 2*L+A))^2/2 ≤ (1+8*δ)*E := by
      calc
        _ ≤ (1+8*δ)*((e:ℝ)*L)^2/4 := hs
        _ = _ := by unfold E rankDimension L Hn; ring
    linarith only [h1,h2]
  have hmove : (m+1:ℝ)*n ≤ δ*E :=
    moving_absorbs hm he hQ' hQR hd (by
      rw [mul_comm δ (Q:ℝ)]
      exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans ((le_max_left _ _).trans hQ.le)))
  have hcast : (((m+1)*n + ⌊W⌋₊ : ℕ) : ℝ) ≤ (1+ε)*E := by
    push_cast
    refine (add_le_add hmove ((Nat.floor_le hw).trans hW)).trans ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdε) hE]
  have hf := Nat.le_floor hcast
  cases p
  · exact hU.2.trans (by exact_mod_cast hf)
  · exact hU.1.trans (by exact_mod_cast (Nat.le_add_left ⌊W⌋₊ ((m+1)*n)).trans hf)

end HilbertQuarter.Mesh
