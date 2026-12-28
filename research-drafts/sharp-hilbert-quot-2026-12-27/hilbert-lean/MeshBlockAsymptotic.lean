import MeshJetEnumeration

/-! # The leading dimension of one-block examples -/

noncomputable section
namespace HilbertQuarter.Mesh
open Lower

/-- The homogeneous degree where the Grassmann parameters are placed. -/
def exampleDegree (d : ℕ) := d*d+d

def exampleLength (m d : ℕ) := (d+1)*layer (m+1) (exampleDegree d)

def exampleTop (m d : ℕ) := d*layer m (exampleDegree d)-layer m (d*d)

def exampleParameters (m d : ℕ) :=
  (exampleTop m d/2)*(exampleTop m d-exampleTop m d/2)

theorem layer_monotone (m : ℕ) : Monotone (layer m) := by
  apply monotone_nat_of_le_succ
  intro j
  cases m with
  | zero => simp [layer]
  | succ m => rw [layer.eq_3]; exact Nat.le_add_left _ _

/-- The mean length grows and the obstructed depth is negligible relative
to the natural radius along this sequence. -/
theorem example_scales (m d : ℕ) (hd : 0 < d) :
    d*d+1 ≤ exampleLength m d/(d+1) ∧
      (d:ℝ)/baseRadius m ((exampleLength m d:ℝ)/(d+1:ℕ)) ≤ (d:ℝ)⁻¹ := by
  let j := exampleDegree d
  have hj : d*d+1 ≤ j+1 := by dsimp [j,exampleDegree]; omega
  constructor
  · unfold exampleLength
    rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    exact hj.trans (Lower.grows m j).1
  · have he : ((exampleLength m d:ℝ)/(d+1:ℕ)) = layer (m+1) j := by
      unfold exampleLength
      rw [Nat.cast_mul]
      exact mul_div_cancel_left₀ _ (by positivity)
    rw [he]
    let R := baseRadius m (layer (m+1) j)
    have hR : ((j+1:ℕ):ℝ) ≤ R := by
      apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (baseRadius_nonneg _ (Nat.cast_nonneg _))
      rw [baseRadius_pow _ (Nat.cast_nonneg _)]
      exact_mod_cast ((Lower.bounds (j+1) (m+1)).1.trans (Lower.count (m+1) j).ge)
    have hR' : (d:ℝ)^2 ≤ R := by
      exact (by exact_mod_cast (show d^2 ≤ j+1 by rw [pow_two]; omega) : (d:ℝ)^2 ≤ ((j+1:ℕ):ℝ)).trans hR
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hRpos : 0 < R := (sq_pos_of_pos hd').trans_le hR'
    change (d:ℝ)/R ≤ (d:ℝ)⁻¹
    apply (div_le_iff₀ hRpos).mpr
    have h := mul_le_mul_of_nonneg_left hR' (inv_nonneg.mpr hd'.le)
    calc
      _ = (d:ℝ)⁻¹*(d:ℝ)^2 := by field_simp
      _ ≤ _ := h

private theorem layer_area_upper (m j : ℕ) :
    baseArea m (layer (m+1) j) ≤ (j+m+2:ℝ)^m/(fac m:ℝ) := by
  let y : ℝ := j+m+2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hb : (fac (m+1):ℝ)*(layer (m+1) j:ℝ) ≤ y^(m+1) := by
    have h := (Lower.count (m+1) j).le.trans (Lower.bounds (j+1) (m+1)).2
    dsimp [y]
    exact_mod_cast (show fac (m+1)*layer (m+1) j ≤ (j+m+2)^(m+1) from by
      simpa only [show j+1+(m+1) = j+m+2 by omega] using h)
  unfold baseArea
  change _ ≤ y^m/(fac m:ℝ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Real.rpow_le_rpow (by positivity) hb (exponent_nonneg m)).trans_eq
  rw [← Real.rpow_natCast y (m+1),← Real.rpow_mul hy]
  have h : ((m+1:ℕ):ℝ)*exponent m = m := by
    unfold exponent
    have hm : (m:ℝ)+1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [h,Real.rpow_natCast]

/-- The count of graph parameters in the one-block examples approaches
`rankDimension`. The rank `d+1` and the degree of the first obstruction
both tend to infinity. -/
theorem exampleParameters_eventually (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ D : ℕ, ∀ d ≥ D, (1-ε)*rankDimension m (d+1) (exampleLength m d) ≤ (exampleParameters m d : ℝ) := by
  let α := ε/8
  let β := α/(m+1:ℝ)
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hα₁ : α ≤ 1/16 := by dsimp [α]; linarith
  have hβ₁ : β ≤ α := div_le_self hα.le (by linarith [show (0:ℝ) ≤ m from Nat.cast_nonneg m])
  let Q := max 2 (max (2*(fac m:ℝ)/α) ((m+1:ℝ)/β))
  obtain ⟨D,hD⟩ := exists_nat_ge Q
  refine ⟨D,fun d hd => ?_⟩
  have hD' : Q ≤ d := hD.trans (by exact_mod_cast hd)
  have hd₂ : 2 ≤ d := by exact_mod_cast (le_max_left _ _).trans hD'
  let j := exampleDegree d
  let x : ℝ := (j:ℝ)+1
  let y : ℝ := (j:ℝ)+m+2
  let e : ℝ := (d:ℝ)+1
  let F : ℝ := fac m
  let X := e*y^m/F
  have hF : 0 < F := Nat.cast_pos.mpr (fac_pos m)
  have hF₁ : 1 ≤ F := by
    change 1 ≤ (fac m : ℝ)
    exact_mod_cast (show 1 ≤ fac m from fac_pos m)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 1 ≤ y := by
    dsimp [y]
    linarith [show (0:ℝ) ≤ j from Nat.cast_nonneg j, show (0:ℝ) ≤ m from Nat.cast_nonneg m]
  have he : 0 < e := by dsimp [e]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hjd : (d:ℝ) ≤ y := by
    dsimp [y,j,exampleDegree]
    push_cast
    nlinarith only [sq_nonneg (d:ℝ),show (0:ℝ) ≤ m from Nat.cast_nonneg m]
  have hβy : (m+1:ℝ) ≤ β*y := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hD')
    have h' := (div_le_iff₀ hβ).mp h
    nlinarith only [h', mul_le_mul_of_nonneg_right hjd hβ.le]
  have hxy : (1-β)*y ≤ x := by dsimp [x,y] at *; nlinarith only [hβy]
  have hαe : 2*F ≤ α*e := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hD')
    have h' := (div_le_iff₀ hα).mp h
    dsimp [e]
    nlinarith only [h',hα]
  have h2X : 2 ≤ α*X := by
    have hh : 1 ≤ y^m := one_le_pow₀ hy
    have h := mul_le_mul_of_nonneg_left hh (mul_nonneg hα.le he.le)
    have hl : 2*F ≤ (α*e)*y^m := by nlinarith only [h,hαe]
    change 2 ≤ α*(e*y^m/F)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hF).mpr
    simpa only [mul_assoc] using hl
  have hed : (1-α)*e ≤ (d:ℝ)-1 := by
    dsimp [e] at *
    nlinarith only [hαe,hF₁]
  have hpow : (1-α)*y^m ≤ x^m := by
    have hn : 0 ≤ (1-β)*y := mul_nonneg (by linarith) (zero_le_one.trans hy)
    have h := pow_le_pow_left₀ hn hxy m
    rw [mul_pow] at h
    have hb := one_add_mul_le_pow (a := -β) (by linarith) m
    have hβα : (m:ℝ)*β ≤ α := by
      dsimp [β]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < (m+1:ℝ))).mpr
      nlinarith only [hα]
    have ht : 1-α ≤ (1-β)^m := by
      rw [sub_eq_add_neg]
      exact (by linarith only [hβα] : 1-α ≤ 1+(m:ℝ)*(-β)).trans hb
    calc
      _ ≤ (1-β)^m*y^m := mul_le_mul_of_nonneg_right ht (pow_nonneg (zero_le_one.trans hy) _)
      _ ≤ _ := h
  let b := exampleTop m d
  have hsub : layer m (d*d) ≤ d*layer m j :=
    (layer_monotone m (show d*d ≤ j by dsimp [j,exampleDegree]; omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hb₀ : ((d:ℝ)-1)*(layer m j:ℝ) ≤ b := by
    have h := layer_monotone m (show d*d ≤ j by dsimp [j,exampleDegree]; omega)
    have hc : (layer m (d*d):ℝ) ≤ layer m j := by exact_mod_cast h
    dsimp [b,exampleTop]
    change _ ≤ ((d*layer m j-layer m (d*d) : ℕ):ℝ)
    rw [Nat.cast_sub hsub,Nat.cast_mul]
    nlinarith only [hc]
  have hxl : x^m/F ≤ (layer m j:ℝ) := by
    apply (div_le_iff₀ hF).mpr
    have h := (Lower.bounds (j+1) m).1.trans (Lower.count m j).ge
    simpa only [x,F,mul_comm,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul] using
      (show (((j+1)^m : ℕ):ℝ) ≤ ((fac m*layer m j : ℕ):ℝ) by exact_mod_cast h)
  have hbX : (1-α)^2*X ≤ b := by
    have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have h1 := mul_le_mul hed hpow (mul_nonneg (by linarith) (pow_nonneg (zero_le_one.trans hy) _))
      (sub_nonneg.mpr hd₁)
    have h2 := mul_le_mul_of_nonneg_left hxl (sub_nonneg.mpr hd₁)
    calc
      _ = (((1-α)*e)*((1-α)*y^m))/F := by dsimp [X]; ring
      _ ≤ (((d:ℝ)-1)*x^m)/F := div_le_div_of_nonneg_right h1 hF.le
      _ = ((d:ℝ)-1)*(x^m/F) := by ring
      _ ≤ _ := h2.trans hb₀
  have hbLower : (1-3*α)*X ≤ (b:ℝ)-2 := by
    nlinarith only [hbX,h2X,mul_nonneg (sq_nonneg α) hX.le]
  have hb₂ : 2 ≤ b := by
    exact_mod_cast (show (2:ℝ) ≤ b by nlinarith only [hbLower,mul_nonneg (show 0 ≤ 1-3*α by linarith) hX.le])
  have hbase : e*baseArea m (layer (m+1) j) ≤ X := by
    unfold X
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (layer_area_upper m j) he.le
  have hN : ((exampleLength m d:ℝ)/(d+1:ℕ)) = layer (m+1) j := by
    unfold exampleLength
    rw [Nat.cast_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  have hscale : rankDimension m (d+1) (exampleLength m d) ≤ X^2/4 := by
    rw [rankDimension,hN]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    push_cast
    change (e*baseArea m (layer (m+1) j))^2 ≤ X^2
    exact pow_le_pow_left₀ (mul_nonneg he.le (area_nonneg _ (Nat.cast_nonneg _))) hbase 2
  have hGrass : grass b ≤ exampleParameters m d := by
    unfold grass exampleParameters
    exact Nat.mul_le_mul_left _ (by change b-1-b/2 ≤ b-b/2; omega)
  have hsoil : ((b:ℝ)-2)^2 ≤ 4*(exampleParameters m d:ℝ) := by
    have h := (floor_bound b).1.trans (Nat.mul_le_mul_left 4 hGrass)
    have hc : (((b-2)^2 : ℕ):ℝ) ≤ ((4*exampleParameters m d : ℕ):ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hb₂] at hc
    exact hc
  have hsquare : ((1-3*α)*X)^2 ≤ ((b:ℝ)-2)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hX.le) hbLower 2
  have hfactor : 1-ε ≤ (1-3*α)^2 := by dsimp [α]; nlinarith only [hε,sq_nonneg ε]
  calc
    _ ≤ (1-ε)*(X^2/4) := mul_le_mul_of_nonneg_left hscale (by linarith)
    _ ≤ (1-3*α)^2*(X^2/4) := mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = ((1-3*α)*X)^2/4 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (hsquare.trans (by simpa [mul_comm] using hsoil))

end HilbertQuarter.Mesh
