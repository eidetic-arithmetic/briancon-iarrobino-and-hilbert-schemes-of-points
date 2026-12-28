import MeshPositiveParent
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Uniform scales for the positive-parent Borel comparison

The perturbation radius and transfer length are fixed fractions of the
parent side. Taking floors loses at most one unit in either choice.
-/

noncomputable section
namespace HilbertQuarter.Mesh.Staircase

theorem positive_parent_parameters {μ M τ : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hM : 1 ≤ M) (hτ : 0 < τ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ K₀ P₀ : ℕ, 0 < K₀ ∧ 0 < P₀ ∧
      ∀ (P w : ℕ) (err : ℝ), P₀ ≤ P → (w : ℝ) ≤ (P : ℝ) / K₀ →
        err ≤ κ * (P : ℝ) →
        ∃ W B : ℕ, 0 < W ∧ 0 < B ∧ 8 * (W + 2 * B + w) ≤ P ∧
          2 * err + 1 + M * (B : ℝ) ≤ μ * (W : ℝ) ∧
          (((W + 2 * B : ℕ) : ℝ)) + 2 * err ≤ (((P / 4 : ℕ) : ℝ)) * μ ∧
          4 * (2 * (err + 1) + M) / (B : ℝ) ≤ τ := by
  let α := μ / 64
  let β := μ ^ 2 / (1024 * M)
  let κ := min (μ ^ 2 / 4096) (τ * β / 64)
  have hMpos : 0 < M := by linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hμsq : μ ^ 2 ≤ μ := by nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hμ₁)]
  have hβM : M * β = μ ^ 2 / 1024 := by dsimp [β]; field_simp
  have hβμ : β ≤ μ / 1024 := by
    have hm := mul_le_mul_of_nonneg_right hM hβ.le
    rw [one_mul, hβM] at hm
    linarith
  let bound := max 8 (max (2 / α) (max (2 / β) (max (1024 / μ ^ 2)
    (8 * (8 + 4 * M) / (τ * β)))))
  obtain ⟨P₀, hP₀⟩ := exists_nat_ge bound
  have hbound₀ : (8 : ℝ) ≤ (P₀ : ℝ) := (le_max_left _ _).trans hP₀
  have hP₀pos : 0 < P₀ := by exact_mod_cast (show (0 : ℝ) < P₀ by linarith)
  refine ⟨κ, hκ, 32, P₀, by decide, hP₀pos, ?_⟩
  intro P w err hP hw herr
  have hP' : (P₀ : ℝ) ≤ P := by exact_mod_cast hP
  have hpbound : bound ≤ (P : ℝ) := hP₀.trans hP'
  have hp₀ : (8 : ℝ) ≤ P := (le_max_left _ _).trans hpbound
  have hpα : (2 / α : ℝ) ≤ P := (le_max_left _ _).trans ((le_max_right _ _).trans hpbound)
  have hpβ : (2 / β : ℝ) ≤ P := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hpbound))
  have hpμ : (1024 / μ ^ 2 : ℝ) ≤ P := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpbound)))
  have hpτ : (8 * (8 + 4 * M) / (τ * β) : ℝ) ≤ P := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpbound)))
  have hPa : 2 ≤ α * (P : ℝ) := by simpa [mul_comm] using (div_le_iff₀ hα).mp hpα
  have hPb : 2 ≤ β * (P : ℝ) := by simpa [mul_comm] using (div_le_iff₀ hβ).mp hpβ
  have hPμ : (1024 : ℝ) ≤ μ ^ 2 * P := by
    simpa [mul_comm] using (div_le_iff₀ (pow_pos hμ 2)).mp hpμ
  have hPτ : 8 * (8 + 4 * M) ≤ τ * β * (P : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ (mul_pos hτ hβ)).mp hpτ
  let W := ⌊α * (P : ℝ)⌋₊
  let B := ⌊β * (P : ℝ)⌋₊
  have hWup : (W : ℝ) ≤ α * (P : ℝ) := Nat.floor_le (by positivity)
  have hBup : (B : ℝ) ≤ β * (P : ℝ) := Nat.floor_le (by positivity)
  have hWlo : α * (P : ℝ) / 2 ≤ (W : ℝ) := by
    have he := Nat.lt_floor_add_one (α * (P : ℝ))
    change α * (P : ℝ) < (W : ℝ) + 1 at he
    linarith
  have hBlo : β * (P : ℝ) / 2 ≤ (B : ℝ) := by
    have he := Nat.lt_floor_add_one (β * (P : ℝ))
    change β * (P : ℝ) < (B : ℝ) + 1 at he
    linarith
  have hWR : (0 : ℝ) < W := by linarith
  have hBR : (0 : ℝ) < B := by linarith
  have hWμP : (W : ℝ) ≤ μ * (P : ℝ) / 64 := by
    convert hWup using 1
    dsimp [α]
    ring
  have hBμP : (B : ℝ) ≤ μ * (P : ℝ) / 1024 := by
    calc
      _ ≤ β * (P : ℝ) := hBup
      _ ≤ (μ / 1024) * (P : ℝ) := mul_le_mul_of_nonneg_right hβμ (Nat.cast_nonneg _)
      _ = _ := by ring
  have hμP : μ * (P : ℝ) ≤ P := by simpa using mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg P)
  have herrμsq : err ≤ μ ^ 2 * (P : ℝ) / 4096 := by
    calc
      _ ≤ κ * (P : ℝ) := herr
      _ ≤ (μ ^ 2 / 4096) * (P : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ = _ := by ring
  have herrμ : err ≤ μ * (P : ℝ) / 4096 := by
    have hm := mul_le_mul_of_nonneg_right hμsq (Nat.cast_nonneg P)
    linarith
  have herrτ : err ≤ τ * β * (P : ℝ) / 64 := by
    calc
      _ ≤ κ * (P : ℝ) := herr
      _ ≤ (τ * β / 64) * (P : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ = _ := by ring
  refine ⟨W, B, by exact_mod_cast hWR, by exact_mod_cast hBR, ?_, ?_, ?_, ?_⟩
  · have hfrac : (8 : ℝ) * ((W : ℝ) + 2 * (B : ℝ) + (w : ℝ)) ≤ P := by
      norm_num at hw
      linarith
    exact_mod_cast hfrac
  · have hWroom := mul_le_mul_of_nonneg_left hWlo hμ.le
    rw [show μ * (α * (P : ℝ) / 2) = μ ^ 2 * P / 128 by dsimp [α]; ring] at hWroom
    have hBroom := mul_le_mul_of_nonneg_left hBup hMpos.le
    rw [← mul_assoc, hβM] at hBroom
    linarith
  · have hPdiv : P ≤ 4 * (P / 4) + 3 := by
      have h := Nat.mod_add_div P 4
      have hm := Nat.mod_lt P (by decide : 0 < 4)
      omega
    have hPdivR : (P : ℝ) ≤ 4 * (((P / 4 : ℕ) : ℝ)) + 3 := by exact_mod_cast hPdiv
    have hs : (P : ℝ) / 8 ≤ (((P / 4 : ℕ) : ℝ)) := by linarith
    have hs' := mul_le_mul_of_nonneg_right hs hμ.le
    rw [show ((P : ℝ) / 8) * μ = μ * P / 8 by ring] at hs'
    push_cast
    linarith
  · apply (div_le_iff₀ hBR).mpr
    have ht := mul_le_mul_of_nonneg_left hBlo hτ.le
    rw [show τ * (β * (P : ℝ) / 2) = τ * β * P / 2 by ring] at ht
    linarith

end HilbertQuarter.Mesh.Staircase
