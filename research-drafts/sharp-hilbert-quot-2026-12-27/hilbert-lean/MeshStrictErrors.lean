import MeshSelected

/-!
# Uniform scales and error absorption for a positive dimension gap
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Lower MeshOptimize

theorem radius_zero_le {m h : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/3) :
    meshRadius m h 0 ≤ meshRadius m h γ := by
  unfold meshRadius
  have hc : chargeRatio 0 = 1 := by norm_num [chargeRatio]
  rw [hc]
  exact Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (chargeRatio_bounds hγ hγ').1 (Nat.cast_nonneg h)) (Nat.cast_nonneg _)) (by positivity)

theorem radius_side {m h : ℕ} {γ : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/3) :
    (scaleSide m h : ℝ) ≤ meshRadius m h γ := by
  have hs : (scaleSide m h:ℝ)^(m+1) ≤ h := by
    exact_mod_cast (scaleSide_pow (m := m) hh).1
  have hr := (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m+1)))).mp
    (radius_power (m := m) (h := h) hγ hγ')
  have hc : (h:ℝ) ≤ chargeRatio γ*h := le_mul_of_one_le_left (Nat.cast_nonneg _)
    (chargeRatio_bounds hγ hγ').1
  have hf : (1:ℝ) ≤ (m+1).factorial := by exact_mod_cast Nat.factorial_pos (m+1)
  have hc0 := (chargeRatio_bounds hγ hγ').1
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m)
    (by unfold meshRadius; positivity)
  rw [hr]
  exact hs.trans (hc.trans (le_mul_of_one_le_right (hc.trans' (Nat.cast_nonneg _)) hf))

theorem radius_le_length {m h n : ℕ} {γ : ℝ} (hh : 0 < h) (hm : 1 ≤ m) (hhn : h ≤ n)
    (hlarge : 4*fac (m+1) ≤ scaleSide m h) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/3) :
    meshRadius m h γ ≤ n := by
  let N := scaleSide m h
  have hN : 0 < (N:ℝ) := by unfold N scaleSide; positivity
  have hc : chargeRatio γ ≤ 2 := (chargeRatio_bounds hγ hγ').2.trans (by linarith)
  have hr := (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m+1)))).mp
    (radius_power (m := m) (h := h) hγ hγ')
  rw [← fac_factorial] at hr
  have hn : (N:ℝ)^(m+1) ≤ n := by exact_mod_cast (scaleSide_pow (m := m) hh).1.trans hhn
  have hbound : (4:ℝ)*(fac (m+1):ℝ) ≤ N := by exact_mod_cast hlarge
  have h1 : (1:ℝ) ≤ fac (m+1) := by exact_mod_cast fac_pos (m+1)
  have hf : (1:ℝ) ≤ (2:ℝ)*fac (m+1) := by linarith
  have hNm : (N:ℝ) ≤ (N:ℝ)^m := le_self_pow₀ (by linarith) (by omega)
  have hNpow : (2*(N:ℝ))*(2*fac (m+1)) ≤ n := by
    have hh' := mul_le_mul_of_nonneg_left (hbound.trans hNm) hN.le
    rw [pow_succ] at hn
    linarith only [hn,hh']
  have hU : (h:ℝ) ≤ (2*(N:ℝ))^(m+1) := by
    exact_mod_cast (scaleSide_pow (m := m) hh).2.le
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (Nat.cast_nonneg _)
  rw [hr]
  calc
    _ ≤ ((2:ℝ)*(N:ℝ))^(m+1) * (2*fac (m+1)) := by
      have hch := mul_le_mul hc hU (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      nlinarith only [mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg (α := ℝ) (fac (m+1)))]
    _ ≤ ((2*(N:ℝ))*(2*fac (m+1)))^(m+1) := by
      rw [mul_pow (2*(N:ℝ)) (2*(fac (m+1):ℝ))]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hf (Nat.succ_ne_zero m)) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hNpow _

theorem origin_fraction {b T : ℕ} (hb : T+1 ≤ b) :
    (rootOrigin b T : ℝ) + 1 = (2:ℝ)^b/(2:ℝ)^(T+1) := by
  have hs : 0 < (2:ℕ)^(b-(T+1)) := by positivity
  rw [← Nat.cast_one,← Nat.cast_add,rootOrigin,Nat.sub_add_cancel hs]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  rw [← pow_add,Nat.sub_add_cancel hb]

theorem radius_trim_tolerance {a : ℝ} (ha : 0 < a) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ {T b : ℕ}, T₀ ≤ T → T+1 ≤ b →
      (rootOrigin b T : ℝ) + 1 ≤ a*(2:ℝ)^b := by
  obtain ⟨T,hT⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/2:ℝ) < 1)
  refine ⟨T+1,Nat.succ_pos _,fun {t b} ht hb => ?_⟩
  rw [origin_fraction hb,div_eq_mul_inv,mul_comm]
  have hp : (1/2:ℝ)^(t+1) ≤ a :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : T ≤ t+1)).trans hT.le
  rw [one_div,inv_pow] at hp
  exact mul_le_mul_of_nonneg_right hp (by positivity)

theorem sqrt_strict {H z a γ : ℝ} (hH : 0 ≤ H) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hγ : γ ≤ a/128) (hz : z ≤ γ*H^2) :
    Real.sqrt (2*((1-a)^2*H^2/4+z)) ≤ (1-a/2)*H/Real.sqrt 2 := by
  refine Real.sqrt_le_iff.mpr ⟨div_nonneg
    (mul_nonneg (by linarith only [ha₁]) hH) (Real.sqrt_nonneg _),?_⟩
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_pow]
  have he : (1-a)^2+4*γ ≤ (1-a/2)^2 := by
    nlinarith only [hγ,ha,mul_nonneg ha (sub_nonneg.mpr ha₁)]
  nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg H),hz]

theorem total_strict_factor {γ a A : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (ha : 0 ≤ a) (hsmall : γ ≤ a/128) (hA : 0 ≤ A) :
    (1-a/2)*((1+3*γ)*A)/Real.sqrt 2 + 2*γ*((1+3*γ)*A) + γ*A + γ*A ≤
      (1-a/4)*A/Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have ht : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have he : (1-a/2)*(1+3*γ)+4*γ*(1+3*γ)+4*γ ≤ 1-a/4 := by
    nlinarith only [hsmall,mul_nonneg ha hγ,mul_nonneg hγ (sub_nonneg.mpr hγ')]
  apply (le_div_iff₀ hs).mpr
  have hmul := mul_le_mul_of_nonneg_right he hA
  have htail := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2*γ*((1+3*γ)*A)+γ*A+γ*A by positivity)
  rw [show ((1-a/2)*((1+3*γ)*A)/Real.sqrt 2 + 2*γ*((1+3*γ)*A) + γ*A + γ*A)*
    Real.sqrt 2 = (1-a/2)*((1+3*γ)*A) +
    (2*γ*((1+3*γ)*A)+γ*A+γ*A)*Real.sqrt 2 by field_simp; ring]
  linarith only [hmul,htail]

end HilbertQuarter.Mesh
