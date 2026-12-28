import MeshRigidityGrid
import MeshRigidityMargin

/-! # Uniform area deficit for a missing low-degree term -/

noncomputable section
namespace HilbertQuarter.MeshRigidity
open scoped Classical BigOperators
open Mesh MeshOptimize Finset

theorem rigidityLoss_pos (m : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < rigidityLoss m ε := by
  unfold rigidityLoss
  positivity

theorem rigidityLoss_le_half (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    rigidityLoss m ε ≤ 1 / 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hden : (0 : ℝ) < 8 * ((m : ℝ) + 1) := by positivity
  have h : ε / (8 * ((m : ℝ) + 1)) ≤ 1 :=
    (div_le_one hden).2 (by linarith only [hε₁, hm])
  unfold rigidityLoss
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by positivity) h) (by norm_num)

namespace AlignedCubes
variable {ι I : Type*} [Fintype ι] [Fintype I] {P N : ℕ} (A : AlignedCubes ι I P N)

theorem area_deficit (i : ι) (a : Point ι) (h : ℕ) {R ε τ : ℝ}
    (hP : 0 < P) (hR : 0 < R) (hN : R ≤ N) (hε : 0 < ε)
    (hroot : ∀ i, (A.root i : ℝ) ≤ rigidityMargin (Fintype.card ι) ε * R)
    (hsmall : (P : ℝ) ≤ rigidityMargin (Fintype.card ι) ε * R)
    (hmissing : ((∑ j, a j) : ℕ) + (h : ℝ) ≤ (1 - ε) * R)
    (g : Point ι → ℝ) (hg : Antitone g) (hg₀ : ∀ x, 0 ≤ g x)
    (hcap : ∀ x, a ≤ x → g x ≤ h)
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ rigidityMargin (Fintype.card ι) ε)
    (hslope : ∀ b, 1 - τ ≤ slope g P (A.origin b) i)
    (hMoment : ∑ x ∈ A.sites, degree x ≤
      (Fintype.card ι : ℝ) * (R ^ (Fintype.card ι + 1) / (↑(Fintype.card ι + 1).factorial : ℝ))) :
    (A.sites.card : ℝ) ≤
      (1 - rigidityLoss (Fintype.card ι) ε) * simplexArea (Fintype.card ι) R := by
  obtain ⟨Q⟩ := exists_missing_rectangle A.root a hP hR hε hroot hsmall hmissing
  let m := Fintype.card ι
  let W := Q.width
  let H := Q.height
  let b (l : ι) := A.root l + Q.offset l * P
  let fit : ∀ l, b l + (if l = i then H + W else W) ≤ N := Q.fits hN i
  let D := A.sites
  let S := rectangle b i W H fit
  have hsum : (1 - τ) * ((S ∩ D).card : ℝ) ≤ ∑ x ∈ S, drop g i x :=
    A.rectangle_drop_lower hP Q.offset i W H Q.alignedWidth Q.alignedHeight fit g hg hslope
  have hwidth : (ε / (8 * ((m : ℝ) + 1))) * R ≤ (W : ℝ) := Q.widthLower
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨i⟩
  have hshape : (H : ℝ) + W ≤ R := by
    have h := Q.margin
    have hs : (0 : ℝ) ≤ (∑ j, b j : ℕ) := Nat.cast_nonneg _
    have hw := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg W)
    change ((∑ j, b j) : ℕ) + (H : ℝ) + ((m : ℝ) + 1) * W ≤ R at h
    linarith only [h,hs,hw]
  have hτR : τ * R ≤ (W : ℝ) / 2 := by
    have ht := mul_le_mul_of_nonneg_right hτsmall hR.le
    have he : rigidityMargin m ε * R = ((ε / (8 * ((m : ℝ) + 1))) * R) / 2 := by
      unfold rigidityMargin
      field_simp
      norm_num
    change τ * R ≤ rigidityMargin m ε * R at ht
    rw [he] at ht
    linarith only [hwidth,ht]
  have hcard : ((S ∩ D).card : ℝ) ≤ (W : ℝ) ^ (m - 1) * ((H : ℝ) + W) := by
    have hc := inter_subset_left (s₁ := S) (s₂ := D)
    have h := (card_le_card hc).trans (rectangle_card_le b i W H fit)
    exact_mod_cast h
  have herr : τ * ((S ∩ D).card : ℝ) ≤ (W : ℝ) ^ m / 2 := calc
    _ ≤ τ * ((W : ℝ) ^ (m - 1) * ((H : ℝ) + W)) := mul_le_mul_of_nonneg_left hcard hτ
    _ ≤ (W : ℝ) ^ (m - 1) * (τ * R) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshape hτ) (by positivity)
    _ ≤ (W : ℝ) ^ (m - 1) * ((W : ℝ) / 2) := mul_le_mul_of_nonneg_left hτR (by positivity)
    _ = _ := by
      rw [← pow_sub_one_mul (show m ≠ 0 by omega)]
      ring
  have hlocal : ((S ∩ D).card : ℝ) ≤ (∑ x ∈ S, drop g i x) + (W : ℝ) ^ m / 2 := by
    linarith only [hsum,herr]
  have hcap' (x : Point ι) (hx : b ≤ x) : g x ≤ H := (hcap x fun l => (Q.covers l).trans (hx l)).trans
    (by exact_mod_cast Q.cap)
  have hdeg : ((∑ l, b l) : ℕ) + H + (↑(Fintype.card ι + 1) : ℝ)*W ≤ R := by
    simp only [Nat.cast_add, Nat.cast_one]
    exact Q.margin
  have hmain := rectangle_gap D b i W H fit g hg₀ hcap' hR.le hdeg hlocal
  have hmain' : R * (D.card : ℝ) + (W : ℝ) ^ (m + 1) / 2 ≤
      ((m : ℝ) + 1) * (R ^ (m + 1) / (↑(m + 1).factorial : ℝ)) := by
    have he : (W : ℝ) * ((W : ℝ) ^ m - (W : ℝ) ^ m / 2) = (W : ℝ) ^ (m + 1) / 2 := by
      rw [pow_succ]
      ring
    change R * (D.card : ℝ) + (W : ℝ) * ((W : ℝ) ^ m - (W : ℝ) ^ m / 2) ≤
      (∑ x ∈ D, degree x) + R ^ (m+1) / (↑(m+1).factorial : ℝ) at hmain
    rw [he] at hmain
    linarith only [hmain,hMoment]
  have hfact : ((m : ℝ) + 1) * (R ^ (m + 1) / (↑(m + 1).factorial : ℝ)) =
      R * simplexArea m R := by
    rw [simplexArea, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    field_simp
  let α := ε / (8 * ((m : ℝ) + 1))
  have hα : 0 ≤ α := by unfold α; positivity
  have hpow : (α * R) ^ (m + 1) ≤ (W : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ (mul_nonneg hα hR.le) hwidth _
  have hfact₁ : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hdef : R * (rigidityLoss m ε * simplexArea m R) ≤ (W : ℝ) ^ (m + 1) / 2 := calc
    _ = (α * R) ^ (m + 1) / 2 / (m.factorial : ℝ) := by
      unfold rigidityLoss simplexArea α
      rw [mul_pow, pow_succ R]
      ring
    _ ≤ (α * R) ^ (m + 1) / 2 := div_le_self (by positivity) hfact₁
    _ ≤ _ := div_le_div_of_nonneg_right hpow (by norm_num)
  rw [hfact] at hmain'
  apply le_of_mul_le_mul_left _ hR
  change R * (D.card : ℝ) ≤ R * ((1 - rigidityLoss m ε) * simplexArea m R)
  linarith only [hmain',hdef]

end AlignedCubes
end HilbertQuarter.MeshRigidity
