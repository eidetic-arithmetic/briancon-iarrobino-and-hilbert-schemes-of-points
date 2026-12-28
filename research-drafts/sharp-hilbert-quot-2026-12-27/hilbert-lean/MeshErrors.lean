import MeshRootSetup
import MeshGoodBudget
import MeshCentralBudget

/-!
# Uniformly absorbing the normalized budget errors
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Lower MeshOptimize

theorem fac_factorial (m : ℕ) : fac m = m.factorial := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.factorial_succ,show fac (m+1) = (m+1)*fac m from rfl,ih]

def chargeRatio (δ : ℝ) := (1+δ)/(1-δ)
def meshRadius (m h : ℕ) (δ : ℝ) : ℝ :=
  ((fac (m+1) : ℝ)*(chargeRatio δ*h))^((m+1:ℝ)⁻¹)

theorem chargeRatio_bounds {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/3) :
    1 ≤ chargeRatio δ ∧ chargeRatio δ ≤ 1+3*δ := by
  unfold chargeRatio
  have hp : 0 < 1-δ := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),
    (div_le_iff₀ hp).mpr (by nlinarith only [mul_nonneg hδ (show 0 ≤ 1-3*δ by linarith)])⟩

theorem radius_power {m h : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/3) :
    meshRadius m h δ ^ (m+1) / ((m+1).factorial : ℝ) = chargeRatio δ * h := by
  have hc := (chargeRatio_bounds hδ hδ').1
  unfold meshRadius
  have hn : m+1 ≠ 0 := Nat.succ_ne_zero _
  have hh : 0 ≤ (fac (m+1):ℝ)*(chargeRatio δ*h) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hpow := Real.rpow_inv_natCast_pow hh hn
  have he : (((fac (m+1) : ℝ)*(chargeRatio δ*h))^((m+1:ℝ)⁻¹)) ^ (m+1) =
      (fac (m+1) : ℝ)*(chargeRatio δ*h) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hpow
  rw [he]
  have hfac : ((m+1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [fac_factorial,mul_comm ((m+1).factorial : ℝ),mul_div_cancel_right₀ _ hfac]

theorem radius_area {m h : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/3) :
    simplexArea m (meshRadius m h δ) =
      (chargeRatio δ)^exponent m * baseArea m h := by
  have hc := (chargeRatio_bounds hδ hδ').1
  unfold simplexArea meshRadius
  rw [← Real.rpow_natCast ((_:ℝ)^((m+1:ℝ)⁻¹)) m,
    ← Real.rpow_mul (by positivity),show (m+1:ℝ)⁻¹*m = exponent m by unfold exponent; ring]
  rw [show (fac (m+1):ℝ)*(chargeRatio δ*h) = chargeRatio δ*((fac (m+1):ℝ)*h) by ring,
    Real.mul_rpow (by linarith) (by positivity)]
  unfold baseArea
  simp only [fac_factorial,mul_div_assoc]


theorem radius_area_le {m h : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/3) :
    baseArea m h ≤ simplexArea m (meshRadius m h δ) ∧
      simplexArea m (meshRadius m h δ) ≤ (1+3*δ)*baseArea m h := by
  obtain ⟨hl,hu⟩ := chargeRatio_bounds hδ hδ'
  rw [radius_area hδ hδ']
  have ha := area_nonneg m (Nat.cast_nonneg h)
  refine ⟨le_mul_of_one_le_left ha (Real.one_le_rpow hl (exponent_nonneg m)),?_⟩
  apply mul_le_mul_of_nonneg_right _ ha
  refine (Real.rpow_le_rpow_of_exponent_le hl (exponent_le_one m)).trans ?_
  simpa only [Real.rpow_one] using hu


theorem sqrt_main {H z γ : ℝ} (hH : 0 ≤ H) (hγ : 0 ≤ γ) (hz : z ≤ γ*H^2) :
    Real.sqrt (2*(H^2/4+z)) ≤ (1+2*γ)*H/Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_pow]
  nlinarith only [hz,mul_nonneg (sq_nonneg γ) (sq_nonneg H)]

theorem sqrt_spill {H C d F M M₀ ρ γ : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hd : 0 < d) (hF : 0 ≤ F) (hM : 0 ≤ M) (hM₀ : 1 ≤ M₀)
    (hMd : M ≤ d*M₀) (hcore : d*C ≤ H)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hsmall : ρ ≤ γ/(M₀+1))
    (hfee : F/d ≤ γ^2*H/2) (hρone : ρ ≤ 1) :
    Real.sqrt (d*M*(ρ*C)^2+2*F*(ρ*C)) ≤ 2*γ*H := by
  have hD : C ≤ H/d := (le_div_iff₀ hd).mpr (by linarith only [hcore])
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hα : d*M*(ρ*C)^2 ≤ M₀*(ρ*H)^2 := by
    calc
      _ ≤ d*M*(ρ*(H/d))^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hD hρ) _) (by positivity)
      _ = (M/d)*(ρ*H)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hd).mpr (by linarith only [hMd])) (sq_nonneg _)
  have hβ : M₀*(ρ*H)^2 ≤ (γ*H)^2 := by
    have hx : ρ*(M₀+1) ≤ γ := (le_div_iff₀ (by linarith)).mp hsmall
    have h1 : ρ ≤ γ := by nlinarith only [hx,hρ,hM₀,mul_nonneg hρ (sub_nonneg.mpr hM₀)]
    have h2 : ρ*M₀ ≤ γ := by linarith only [hx,hρ]
    have hy := (mul_le_mul h1 h2 (by positivity : 0 ≤ ρ*M₀) hγ.le)
    rw [mul_pow,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg H)]
  have hh : 2*F*(ρ*C) ≤ (γ*H)^2 := by
    calc
      _ ≤ 2*F*(ρ*(H/d)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hD hρ) (by positivity)
      _ = (F/d)*(2*(ρ*H)) := by ring
      _ ≤ (γ^2*H/2)*(2*(1*H)) := mul_le_mul hfee
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρone hH) (by norm_num))
          (by positivity) (by positivity)
      _ = _ := by ring
  nlinarith only [hα,hβ,hh,sq_nonneg (γ*H)]


theorem root_area {m h : ℕ} (T : ℕ) (hh : 0 < h) :
    (rootSpan (scaleIndex m h) T : ℝ)^m ≤
      (2:ℝ)^(T*m)*(fac m : ℝ)*baseArea m h := by
  unfold rootSpan
  push_cast
  rw [mul_pow,← pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [scaleSide,Nat.cast_pow,Nat.cast_ofNat] using side_power_area (m := m) hh) (by positivity)

theorem bad_normalized {m : ℕ} {W w ρ H β : ℝ}
    (hw : 1 ≤ w) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ w) (hW : 0 < W)
    (_hβ : 0 ≤ β) (hβ1 : β ≤ 1) {C : ℝ} (_hC : 0 ≤ C) (hH : H ≤ C*W) :
    Real.sqrt β * Real.sqrt (β*(1+(2*ρ+1)/w)+m*(3*H/W)) ≤
      Real.sqrt β * Real.sqrt (4+3*m*C) := by
  have hw0 : 0 < w := by linarith
  have h1 : 1+(2*ρ+1)/w ≤ 4 := by
    have he := (div_le_iff₀ hw0).mpr (show 2*ρ+1 ≤ 3*w by linarith only [hw,hρ'])
    linarith
  have h2 : 0 ≤ 1+(2*ρ+1)/w := by positivity
  have h3 : 3*H/W ≤ 3*C := (div_le_iff₀ hW).mpr (by linarith only [hH])
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
  have hb := mul_le_mul hβ1 h1 h2 (by norm_num : (0:ℝ)≤1)
  have hh := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) m)
  linarith only [hb,hh]


theorem surplus_tolerance {m : ℕ} (hm : 0 < m) {β : ℝ} (hp : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ (1+κ)^m-1 ≤ β := by
  let t := (1+β)^((m:ℝ)⁻¹)
  have ht : 1 < t :=
    Real.one_lt_rpow (by linarith) (inv_pos.mpr (Nat.cast_pos.mpr hm))
  refine ⟨t-1,by linarith,?_⟩
  have he : 1+(t-1) = t := by ring
  rw [he,Real.rpow_inv_natCast_pow (by linarith) hm.ne']
  linarith

theorem discard_tolerance (m T : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      centralFactor m * Real.sqrt β *
        Real.sqrt (4+3*m*(rootHeightFactor m (T+1) : ℝ)) *
        ((2 : ℝ)^(T*m)*fac m) ≤ γ := by
  let B := centralFactor m * Real.sqrt (4+3*m*(rootHeightFactor m (T+1) : ℝ)) *
    ((2:ℝ)^(T*m)*fac m)
  have hB : 0 ≤ B := by unfold B centralFactor rectangleFactor; positivity
  let t := min 1 (γ/(B+1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hγ (by linarith))
  refine ⟨t^2,pow_pos ht _,pow_le_one₀ ht.le (min_le_left _ _),?_⟩
  rw [Real.sqrt_sq_eq_abs,abs_of_pos ht]
  have hl : t * (B+1) ≤ γ := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  calc
    _ = t*B := by unfold B; ring
    _ ≤ _ := by linarith only [hl,ht]


theorem total_central_factor {γ A : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hA : 0 ≤ A) :
    ((1+2*γ)*((1+3*γ)*A)/Real.sqrt 2 + 2*γ*((1+3*γ)*A)) + γ*A + γ*A ≤
      (1+31*γ)*A/Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have ht : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  apply (le_div_iff₀ hs).mpr
  have he : (1+6*γ)*(1+3*γ) ≤ 1+27*γ :=
    by nlinarith only [mul_nonneg hγ (sub_nonneg.mpr hγ')]
  have h1 := mul_le_mul_of_nonneg_right he hA
  have h2 := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2*γ*((1+3*γ)*A)+γ*A+γ*A by positivity)
  have h3 : ((1+2*γ)*((1+3*γ)*A)/Real.sqrt 2)*Real.sqrt 2 =
      (1+2*γ)*((1+3*γ)*A) := div_mul_cancel₀ _ hs.ne'
  linarith only [h1,h2,h3]

end HilbertQuarter.Mesh
