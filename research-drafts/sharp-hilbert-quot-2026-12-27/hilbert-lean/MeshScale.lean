import MeshOuterData
import MeshRank

/-!
# Dyadic normalization and a uniform exterior tolerance
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Box Lower Finset
open scoped Classical
variable {U : Type} [Fintype U] [DecidableEq U]

def scaleIndex (m h : ℕ) := Nat.log 2 h / (m+1)
def scaleSide (m h : ℕ) := 2^scaleIndex m h

theorem scaleSide_pow {m h : ℕ} (hpos : 0 < h) :
    scaleSide m h ^ (m+1) ≤ h ∧ h < (2*scaleSide m h)^(m+1) := by
  have hl := Nat.pow_log_le_self 2 hpos.ne'
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
  have ha := Nat.div_mul_le_self (Nat.log 2 h) (m+1)
  have hb := Nat.lt_mul_of_div_lt (a := Nat.log 2 h) (Nat.lt_succ_self (Nat.log 2 h/(m+1)))
    (Nat.succ_pos m)
  unfold scaleSide scaleIndex
  rw [← pow_mul,← pow_succ',← pow_mul]
  exact ⟨(Nat.pow_le_pow_right (by decide) ha).trans hl,
    hu.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hb))⟩

theorem scaleIndex_large {m h B : ℕ} (hh : 2^((m+1)*B) ≤ h) :
    B ≤ scaleIndex m h := by
  unfold scaleIndex
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr
  rw [Nat.mul_comm]
  by_contra! he
  have h0 : 0 < 2^((m+1)*B) := by positivity
  have hp := h0.trans_le hh
  change Nat.log 2 h < (m+1)*B at he
  exact ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hp.ne').mp he).not_ge hh

theorem side_power_area {m h : ℕ} (hp : 0 < h) :
    (scaleSide m h : ℝ)^m ≤ (fac m : ℝ)*baseArea m h := by
  have h1 : (scaleSide m h : ℝ)^(m+1) ≤ (fac (m+1) : ℝ)*h := by
    have hl : (scaleSide m h : ℝ)^(m+1) ≤ h := by exact_mod_cast (scaleSide_pow (m := m) hp).1
    exact hl.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast fac_pos (m+1)))
  have ha := Real.rpow_le_rpow (by positivity) h1 (exponent_nonneg m)
  rw [← Real.rpow_natCast_mul (by positivity),
    show (((m+1 : ℕ):ℝ)*exponent m) = (m:ℝ) by
      unfold exponent
      push_cast
      have hh : (m:ℝ)+1 ≠ 0 := by positivity
      field_simp,
    Real.rpow_natCast] at ha
  have hf : (fac m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fac_pos m)).ne'
  unfold baseArea
  rw [mul_div_cancel₀ _ hf]
  exact ha


theorem outer_scale_volume {m h D : ℕ} (hp : 0 < h) :
    h*(2^D)^(m+1) ≤ 2^((m+1)*scaleIndex m h+(m+1)*(D+1)) := by
  have he := (scaleSide_pow (m := m) hp).2.le
  refine (Nat.mul_le_mul_right _ he).trans_eq ?_
  unfold scaleSide
  rw [← mul_pow,← pow_succ',← pow_add,← pow_mul]
  congr 1
  ring

omit [DecidableEq U] in
theorem exterior_tolerance {m : ℕ} (hr : Fintype.card U = m+1) (hm : 2 ≤ m)
    (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, 0 < T ∧ ∀ {h : ℕ}, 0 < h →
      ((rectangleFactor (Fintype.card U) * Real.sqrt 2) *
        (2:ℝ)^(((Fintype.card U : ℝ)-1)*scaleIndex m h+
          2*(((m+1)*(D+1) : ℕ):ℝ))) *
        ((tailRatio U)^T*(2*(1-tailRatio U)⁻¹)^(Fintype.card U)) ≤
        ε*baseArea m h := by
  let t := tailRatio U
  let c := rectangleFactor (Fintype.card U)*Real.sqrt 2 *
    (2:ℝ)^(2*(((m+1)*(D+1) : ℕ):ℝ)) *
    (2*(1-t)⁻¹)^(Fintype.card U)
  have ht : 0 < t := tailRatio_pos
  have htl : t < 1 := tailRatio_lt_one (by omega)
  have hc : 0 < c := by unfold c rectangleFactor; positivity
  have hf : 0 < (fac m : ℝ) := Nat.cast_pos.mpr (fac_pos m)
  obtain ⟨T,hT⟩ := exists_pow_lt_of_lt_one (div_pos he (mul_pos hc hf)) htl
  refine ⟨T+1,Nat.succ_pos _,fun {h} hh => ?_⟩
  have hT' : t^(T+1) ≤ ε/(c*fac m) :=
    (pow_le_pow_of_le_one ht.le htl.le (Nat.le_succ T)).trans hT.le
  have hcoef := (le_div_iff₀ (mul_pos hc hf)).mp hT'
  have ha := side_power_area (m := m) hh
  have hbase : 0 ≤ baseArea m h := area_nonneg _ (Nat.cast_nonneg _)
  have heq : (2:ℝ)^(((Fintype.card U:ℝ)-1)*scaleIndex m h) = (scaleSide m h : ℝ)^m := by
    rw [hr,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_comm,Real.rpow_natCast_mul (by norm_num),
      Real.rpow_natCast]
    simp [scaleSide]
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),heq]
  change _ * (t^(T+1)*_) ≤ ε*baseArea m h
  calc
    _ = c*t^(T+1)*(scaleSide m h : ℝ)^m := by unfold c; ring
    _ ≤ c*t^(T+1)*((fac m : ℝ)*baseArea m h) :=
      mul_le_mul_of_nonneg_left ha (mul_nonneg hc.le (pow_nonneg ht.le _))
    _ ≤ ε*baseArea m h := by
      rw [← mul_assoc,mul_comm c (t^(T+1)),mul_assoc (t^(T+1))]
      exact mul_le_mul_of_nonneg_right hcoef hbase


theorem area_eventually {m : ℕ} (hm : 1 ≤ m) (Q : ℝ) :
    ∃ H : ℕ, ∀ h ≥ H, Q ≤ baseArea m h := by
  obtain ⟨b,hb⟩ := exists_nat_ge (Q*fac m)
  refine ⟨2^((m+1)*b),fun h hh => ?_⟩
  have hp : 0 < h := (by positivity : 0 < (2:ℕ)^((m+1)*b)).trans_le hh
  have hs := scaleIndex_large hh
  have hN : b ≤ scaleSide m h := by
    unfold scaleSide
    exact hs.trans Nat.lt_two_pow_self.le
  have hN' : (b:ℝ) ≤ (scaleSide m h : ℝ)^m := by
    refine (Nat.cast_le.mpr hN).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1:ℝ) ≤ scaleSide m h from Nat.cast_le.mpr (by unfold scaleSide; exact Nat.succ_le_of_lt (by positivity))) hm
  have he := (hb.trans hN').trans (side_power_area (m := m) hp)
  exact le_of_mul_le_mul_right (by linarith only [he])
    (show (0:ℝ)<fac m from Nat.cast_pos.mpr (fac_pos m))

theorem scale_eventually (m B : ℕ) :
    ∃ H : ℕ, ∀ h ≥ H, B ≤ scaleIndex m h ∧ B ≤ scaleSide m h := by
  refine ⟨2^((m+1)*B),fun h hh => ?_⟩
  have hb := scaleIndex_large hh
  exact ⟨hb, hb.trans Nat.lt_two_pow_self.le⟩

end HilbertQuarter.Mesh
