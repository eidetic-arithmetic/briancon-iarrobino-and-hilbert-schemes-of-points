import MeshCentralSharp
import MeshErrors

/-! # The sharp affine Hilbert–Quot dimension scale -/

noncomputable section
namespace HilbertQuarter.Mesh
open Lower

/-- The leading affine dimension in ambient dimension r, including the
rank factor and the half-layer coefficient. -/
def affineLeadingDimension (r e n : ℕ) : ℝ :=
  (e : ℝ)^((2 : ℝ)/r) * ((r.factorial : ℝ)*n)^((2 : ℝ)*((r-1 : ℕ) : ℝ)/r) /
    (4*(↑(r-1).factorial : ℝ)^2)

private theorem rankDimension_expand (m e n : ℕ) :
    rankDimension m e n =
      (e : ℝ)^2 * ((fac (m+1) : ℝ)*n/e)^(2*exponent m) / (4*(fac m : ℝ)^2) := by
  let y := (fac (m+1) : ℝ)*n/e
  have hy : 0 ≤ y := by positivity
  unfold rankDimension baseArea
  rw [show (fac (m+1) : ℝ)*((n : ℝ)/e) = y by unfold y; ring]
  rw [mul_pow,div_pow,show (y^exponent m)^2 = y^(2*exponent m) by
    rw [mul_comm 2,Real.rpow_mul hy,Real.rpow_two]]
  change _ = (e : ℝ)^2 * y^(2*exponent m)/(4*(fac m : ℝ)^2)
  ring

theorem affineLeadingDimension_eq {r e n : ℕ} (hr : 0 < r) (he : 0 < e) :
    affineLeadingDimension r e n = rankDimension (r-1) e n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [rankDimension_expand]
  unfold affineLeadingDimension
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,← fac_factorial]
  rw [Real.div_rpow (by positivity) he'.le]
  have hp : 2*exponent m = (2 : ℝ)*m/((m+1 : ℕ) : ℝ) := by
    unfold exponent
    push_cast
    ring
  have hq : (e : ℝ)^2/(e : ℝ)^(2*exponent m) = (e : ℝ)^((2 : ℝ)/((m+1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_two,← Real.rpow_sub he',hp]
    congr 1
    have hne : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp
    ring
  rw [← hp,← hq]
  ring

/-- At rank one the coefficient multiplies the usual power of the
length. -/
theorem affineLeadingDimension_rank_one {r n : ℕ} (hr : 0 < r) :
    affineLeadingDimension r 1 n =
      ((r.factorial : ℝ)^((2 : ℝ)-2/r)/(4*(↑(r-1).factorial : ℝ)^2)) *
        (n : ℝ)^((2 : ℝ)-2/r) := by
  unfold affineLeadingDimension
  have hre : (r : ℝ) ≠ 0 := by positivity
  have hrw : ((2 : ℝ)*((r-1 : ℕ) : ℝ)/r) = 2-2/r := by
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    field_simp
  rw [Nat.cast_one,Real.one_rpow,one_mul,hrw,Real.mul_rpow (by positivity) (by positivity)]
  ring


/-- Raising the normalized coefficient to the ambient dimension gives
the integral expression used by the sharp lower witness. -/
theorem rankDimension_power (m e n : ℕ) (he : 0 < e) :
    (4*(fac m : ℝ)^2*rankDimension m e n)^(m+1) =
      (e : ℝ)^2*((fac (m+1) : ℝ)*n)^(2*m) := by
  let y := (fac (m+1) : ℝ)*n/e
  have hy : 0 ≤ y := by positivity
  have he' : (e : ℝ) ≠ 0 := by positivity
  have hf : (fac m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fac_pos m)).ne'
  rw [rankDimension_expand]
  change (4*(fac m : ℝ)^2*((e : ℝ)^2*y^(2*exponent m)/(4*(fac m : ℝ)^2)))^(m+1) = _
  rw [show 4*(fac m : ℝ)^2*((e : ℝ)^2*y^(2*exponent m)/(4*(fac m : ℝ)^2)) =
      (e : ℝ)^2*y^(2*exponent m) by field_simp]
  rw [mul_pow,← pow_mul,← Real.rpow_natCast (y^(2*exponent m)) (m+1),← Real.rpow_mul hy]
  have hep : 2*exponent m*((m+1 : ℕ) : ℝ) = ((2*m : ℕ) : ℝ) := by
    unfold exponent
    push_cast
    have hne : (m : ℝ)+1 ≠ 0 := by positivity
    field_simp
  rw [hep,Real.rpow_natCast,show 2*(m+1) = 2+2*m by omega,pow_add]
  unfold y
  rw [div_pow]
  field_simp

end HilbertQuarter.Mesh

namespace HilbertQuarter.QuotScheme
open Lower Mesh

private theorem scale_of_lower_witness {m e n k d : ℕ} (he : 0 < e)
    (h : e^2*(fac (m+1)*n)^(2*m)*k^(2*m*(m+1)) ≤
      (4*(fac m)^2*d)^(m+1)*(k+1)^(2*m*(m+1))) :
    rankDimension m e n * ((k : ℝ)/(k+1))^(2*m) ≤ d := by
  let a := 4*(fac m : ℝ)^2
  let B := rankDimension m e n
  let x := (k : ℝ)/(k+1)
  have ha : 0 < a := mul_pos (by norm_num) (pow_pos (by exact_mod_cast fac_pos m) _)
  have hb : 0 ≤ B := by unfold B rankDimension; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have h' : (e : ℝ)^2*((fac (m+1) : ℝ)*n)^(2*m)*(k : ℝ)^(2*m*(m+1)) ≤
      (a*(d : ℝ))^(m+1)*((k : ℝ)+1)^(2*m*(m+1)) := by
    unfold a
    exact_mod_cast h
  have hPow : (a*(B*x^(2*m)))^(m+1) ≤ (a*(d : ℝ))^(m+1) := by
    rw [← mul_assoc,mul_pow,rankDimension_power m e n he,← pow_mul]
    unfold x
    rw [div_pow,← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr h'
  exact le_of_mul_le_mul_left
    ((pow_le_pow_iff_left₀ (mul_nonneg ha.le (mul_nonneg hb (pow_nonneg hx _)))
      (mul_nonneg ha.le (Nat.cast_nonneg _)) (by omega : m+1 ≠ 0)).mp hPow) ha

private theorem lower_tolerance (m : ℕ) (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1-ε ≤ ((k : ℝ)/(k+1))^(2*m) := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((2*(m : ℝ))/ε)
  refine ⟨k,?_⟩
  have hpos : 0 < (k : ℝ)+1 := by positivity
  have hd : 0 < 1/(k+1 : ℝ) := div_pos (by norm_num) hpos
  have hd₁ : 1/(k+1 : ℝ) ≤ 1 := (div_le_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ht : 2*(m : ℝ)/(k+1) ≤ ε := by
    apply (div_le_iff₀ hpos).mpr
    have hk' := (div_le_iff₀ hε).mp hk
    nlinarith only [hk',hε]
  have hp : (1 : ℝ) ≤ (↑(2*m) : ℝ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  have h := one_add_mul_self_le_rpow_one_add
    (s := -(1/(k+1 : ℝ))) (by linarith) hp
  rw [Real.rpow_natCast,show 1+-(1/(k+1 : ℝ)) = (k : ℝ)/(k+1) by field_simp; ring] at h
  push_cast at h
  have hq : (1 : ℝ) - ε ≤ 1 + (2*(m : ℝ)) * -(1/(k+1 : ℝ)) := by
    rw [mul_neg,mul_one_div]
    linarith only [ht]
  exact hq.trans h

/-- The lower estimate in its direct dimension form, with no
restriction on the rank or the field. -/
theorem affine_lower {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n → ∀ (K : Type) [Field K] (p : Bool),
      (↑⌈(1-ε)*rankDimension m e n⌉₊ : WithBot ℕ∞) ≤
        topologicalKrullDim (scheme K p m e n) := by
  obtain ⟨k,hk⟩ := lower_tolerance m hm hε
  obtain ⟨C,hC⟩ := QuotScheme.all_fields_lower m hm k
  refine ⟨C,fun e n he hn K _ p => ?_⟩
  obtain ⟨d,hd,hdim⟩ := hC e n he hn
  have hD : 0 ≤ rankDimension m e n := by unfold rankDimension; positivity
  have hlow : (1-ε)*rankDimension m e n ≤ (d : ℝ) := by
    exact ((mul_le_mul_of_nonneg_right hk hD).trans_eq (mul_comm _ _)).trans
      (scale_of_lower_witness he hd)
  exact (Nat.cast_le.mpr (Nat.ceil_le.mpr hlow)).trans (hdim K p)

/-- Finite two-sided affine dimension bounds at a rank-independent
length-to-rank threshold. The flag selects the punctual locus when true. -/
theorem affine_dimension_bounds {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (p : Bool),
        (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤
          topologicalKrullDim (scheme K p (r-1) e n) ∧
        topologicalKrullDim (scheme K p (r-1) e n) ≤
          ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  have hm : 2 ≤ r-1 := by omega
  obtain ⟨C₁,h₁⟩ := affine_lower hm hε
  obtain ⟨C₂,h₂⟩ := Mesh.uniform_upper hm (Mesh.central_to_scalar hm (Mesh.central_estimate hm)) hε
  refine ⟨max C₁ C₂,fun e n he hn K _ p => ?_⟩
  rw [Mesh.affineLeadingDimension_eq (by omega) he]
  exact ⟨h₁ e n he ((Nat.mul_le_mul_right e (le_max_left _ _)).trans hn) K p,
    h₂ e n he ((Nat.mul_le_mul_right e (le_max_right _ _)).trans hn) K p⟩

end HilbertQuarter.QuotScheme

namespace HilbertQuarter.HilbertScheme
open Mesh

/-- At rank one the same uniform bounds apply to the affine Hilbert
scheme and its punctual locus. -/
theorem affine_dimension_bounds {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → ∀ (K : Type) [Field K] (p : Bool),
      (↑⌈(1-ε)*affineLeadingDimension r 1 n⌉₊ : WithBot ℕ∞) ≤
        topologicalKrullDim (scheme K p (r-1) n) ∧
      topologicalKrullDim (scheme K p (r-1) n) ≤
        ↑⌊(1+ε)*affineLeadingDimension r 1 n⌋₊ := by
  obtain ⟨C,hC⟩ := QuotScheme.affine_dimension_bounds hr hε
  refine ⟨C,fun n hn K _ p => ?_⟩
  exact hC 1 n Nat.one_pos (by simpa using hn) K p

end HilbertQuarter.HilbertScheme
