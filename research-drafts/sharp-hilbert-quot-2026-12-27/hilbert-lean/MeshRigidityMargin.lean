import MeshRigidity

/-! # Aligning the missing rectangle and retaining a uniform margin -/

noncomputable section
namespace HilbertQuarter.MeshRigidity
open scoped Classical BigOperators
open Finset Mesh

variable {ι : Type*} [Fintype ι]

private def cellsUp (P t : ℕ) : ℕ := ⌈(t : ℝ) / P⌉₊

private theorem cellsUp_bounds {P : ℕ} (hP : 0 < P) (t : ℕ) :
    t ≤ cellsUp P t * P ∧ cellsUp P t * P ≤ t + P := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h₁ : (t : ℝ) ≤ (cellsUp P t : ℝ) * P :=
    (div_le_iff₀ hP').mp (Nat.le_ceil ((t : ℝ) / P))
  have h₂ : (cellsUp P t : ℝ) < (t : ℝ) / P + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ := mul_lt_mul_of_pos_right h₂ hP'
  rw [add_mul, div_mul_cancel₀ _ hP'.ne', one_mul] at h₃
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₃.le⟩

/-- The gap is measured relative to the comparison simplex radius, in
lattice units. Subdivision side and root offset are paid from the
missing exponent's total-degree margin. -/
def rigidityMargin (m : ℕ) (ε : ℝ) : ℝ := ε / (16 * ((m : ℝ) + 1))
def rigidityLoss (m : ℕ) (ε : ℝ) : ℝ := (ε / (8 * ((m : ℝ) + 1))) ^ (m + 1) / 2

structure MissingRectangle (root a : Point ι) (P h : ℕ) (R ε : ℝ) where
  offset : Point ι
  width : ℕ
  height : ℕ
  covers : ∀ i, a i ≤ root i + offset i * P
  cap : h ≤ height
  alignedWidth : P ∣ width
  alignedHeight : P ∣ height
  margin : ((∑ i, (root i + offset i * P)) : ℕ) + (height : ℝ) +
    ((Fintype.card ι : ℝ) + 1) * width ≤ R
  widthLower : (ε / (8 * ((Fintype.card ι : ℝ) + 1))) * R ≤ (width : ℝ)

theorem exists_missing_rectangle (root a : Point ι) {P h : ℕ}
    {R ε : ℝ} (hP : 0 < P) (hR : 0 < R) (hε : 0 < ε)
    (hroot : ∀ i, (root i : ℝ) ≤ rigidityMargin (Fintype.card ι) ε * R)
    (hsmall : (P : ℝ) ≤ rigidityMargin (Fintype.card ι) ε * R)
    (hmissing : ((∑ i, a i) : ℕ) + (h : ℝ) ≤ (1 - ε) * R) :
    Nonempty (MissingRectangle root a P h R ε) := by
  let m : ℝ := Fintype.card ι
  let S := rigidityMargin (Fintype.card ι) ε * R
  let Z := ε * R / (4 * (m + 1))
  let b (i : ι) := cellsUp P (a i - root i)
  let H := cellsUp P h * P
  let W := ⌊Z / (P : ℝ)⌋₊ * P
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hS : 0 < S := by dsimp [S, rigidityMargin]; positivity
  have hZ : Z = 4 * S := by
    change ε * R / (4 * (m + 1)) = 4 * (ε / (16 * (m + 1)) * R)
    field_simp
    norm_num
  have hSbudget : (m + 1) * S = ε * R / 16 := by
    dsimp [S, m, rigidityMargin]
    field_simp
  have hWupper : (W : ℝ) ≤ Z := by
    simpa only [W, Nat.cast_mul] using (le_div_iff₀ hP').mp (Nat.floor_le (by rw [hZ]; positivity) :
      (⌊Z / (P : ℝ)⌋₊ : ℝ) ≤ Z / P)
  have hWlower : Z < (W : ℝ) + P := by
    have h₁ := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (Z / (P : ℝ))) hP'
    rw [div_mul_cancel₀ _ hP'.ne', add_mul, one_mul] at h₁
    simpa only [W, Nat.cast_mul] using h₁
  have hb₀ (i : ι) : a i ≤ root i + b i * P := by
    have h := (cellsUp_bounds hP (a i - root i)).1
    change a i - root i ≤ b i * P at h
    omega
  have hb₁ (i : ι) : ((root i + b i * P : ℕ) : ℝ) ≤ (a i : ℝ) + 2 * S := by
    have h : b i * P ≤ a i - root i + P := (cellsUp_bounds hP (a i - root i)).2
    have h' : root i + b i * P ≤ a i + root i + P := by omega
    have hc : ((root i + b i * P : ℕ) : ℝ) ≤ (a i : ℝ) + root i + P := by exact_mod_cast h'
    linarith only [hc, hroot i, hsmall]
  have hbsum : ((∑ i, (root i + b i * P) : ℕ) : ℝ) ≤ ((∑ i, a i) : ℕ) + m * (2 * S) := by
    rw [Nat.cast_sum, Nat.cast_sum, ← show (∑ _ : ι, 2 * S) = m * (2 * S) by simp [m],
      ← sum_add_distrib]
    exact sum_le_sum fun i _ => hb₁ i
  have hH₀ : h ≤ H := (cellsUp_bounds hP h).1
  have hH₁ : (H : ℝ) ≤ (h : ℝ) + S := by
    have he : H ≤ h + P := (cellsUp_bounds hP h).2
    have hc : (H : ℝ) ≤ (h : ℝ) + P := by exact_mod_cast he
    linarith only [hc, hsmall]
  have hbudget : m * (2 * S) + S + (m + 1) * Z ≤ ε * R := by
    have hmZ : (m + 1) * Z = ε * R / 4 := by rw [hZ, ← mul_assoc]; nlinarith only [hSbudget]
    have hmS : m * (2 * S) + S ≤ 2 * ((m + 1) * S) := by linarith only [hS.le]
    linarith only [hmZ, hmS, hSbudget, mul_pos hε hR]
  refine ⟨⟨b, W, H, hb₀, hH₀, ⟨_, Nat.mul_comm _ _⟩, ⟨_, Nat.mul_comm _ _⟩, ?_, ?_⟩⟩
  · have hW := mul_le_mul_of_nonneg_left hWupper (show 0 ≤ m + 1 by positivity)
    change ((∑ i, (root i + b i * P) : ℕ) : ℝ) + (H : ℝ) + (m + 1) * W ≤ R
    linarith only [hbsum, hH₁, hW, hbudget, hmissing]
  · have he : (ε / (8 * (m + 1))) * R = Z / 2 := by dsimp only [Z]; field_simp; norm_num
    change (ε / (8 * (m + 1))) * R ≤ (W : ℝ)
    rw [he]
    linarith only [hZ, hWlower, hsmall, hS.le]

namespace MissingRectangle
variable {root a : Point ι} {P h : ℕ} {R ε : ℝ} (Q : MissingRectangle root a P h R ε)

theorem fits {N : ℕ} (hN : R ≤ N) (i l : ι) :
    root l + Q.offset l * P + (if l = i then Q.height + Q.width else Q.width) ≤ N := by
  have hb : ((root l + Q.offset l * P : ℕ) : ℝ) ≤ ((∑ j, (root j + Q.offset j * P)) : ℕ) := by
    exact_mod_cast single_le_sum (fun j _ => Nat.zero_le (root j + Q.offset j * P)) (mem_univ l)
  have hw : (Q.width : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * Q.width :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hh := Q.margin
  split
  · have hg : (((root l + Q.offset l * P + (Q.height + Q.width) : ℕ) : ℝ)) ≤ N := by
      push_cast
      push_cast at hh hb
      linarith only [hh,hb,hw,hN]
    exact_mod_cast hg
  · have hg : (((root l + Q.offset l * P + Q.width : ℕ) : ℝ)) ≤ N := by
      push_cast
      push_cast at hh hb
      linarith only [hh,hb,hw,hN,Nat.cast_nonneg (α := ℝ) Q.height]
    exact_mod_cast hg

end MissingRectangle
end HilbertQuarter.MeshRigidity
