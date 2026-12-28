import MeshRoot
import MeshRigidityMargin

/-! # Scale-independent geometric margins for the rigidity estimate -/

noncomputable section
namespace HilbertQuarter.MeshRigidity
open Mesh

/-- The central translation is small for all sufficiently large retained
boxes. The threshold is independent of the lattice scale and the field. -/
theorem rigidity_scale_threshold (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ {T b : ℕ}, T₀ ≤ T → T + 1 ≤ b →
      (rootOrigin b T : ℝ) ≤ rigidityMargin m ε * (2 : ℝ) ^ b := by
  let α := rigidityMargin m ε
  have hα : 0 < α := by unfold α rigidityMargin; positivity
  obtain ⟨j, hj⟩ := exists_nat_ge (1 / α)
  refine ⟨j+1, Nat.succ_pos _, fun {T b} hT hb => ?_⟩
  have hbase : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hjT : j ≤ T + 1 := by omega
  have hpow := hj.trans (hbase.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjT))
  have hμ : 1 ≤ α * (2 : ℝ) ^ (T + 1) :=
    ((div_le_iff₀ hα).mp hpow).trans_eq (mul_comm _ _)
  have he : (2 : ℝ) ^ b = (2 : ℝ) ^ (b - (T + 1)) * (2 : ℝ) ^ (T + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  calc
    (rootOrigin b T : ℝ) ≤ (2 : ℝ) ^ (b - (T + 1)) := by
      unfold rootOrigin
      exact_mod_cast Nat.sub_le (2 ^ (b - (T + 1))) 1
    _ ≤ (α * (2 : ℝ) ^ (T + 1)) * (2 : ℝ) ^ (b - (T + 1)) :=
      le_mul_of_one_le_left (by positivity) hμ
    _ = _ := by rw [he]; ring

/-- The offset and parent width may both be tested against the dyadic
scale, provided the comparison simplex radius is at least that scale. -/
theorem rigidity_root_width (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ {T b P : ℕ} {R : ℝ}, T₀ ≤ T → T + 1 ≤ b →
      (2 : ℝ) ^ b ≤ R → (P : ℝ) ≤ rigidityMargin m ε * (2 : ℝ) ^ b →
      (rootOrigin b T : ℝ) ≤ rigidityMargin m ε * R ∧ (P : ℝ) ≤ rigidityMargin m ε * R := by
  obtain ⟨T₀, hT₀, hroot⟩ := rigidity_scale_threshold m hε
  refine ⟨T₀, hT₀, fun {_ _ _ _} hT hb hR hP => ?_⟩
  have hmargin : 0 ≤ rigidityMargin m ε := by unfold rigidityMargin; positivity
  have hbound := mul_le_mul_of_nonneg_left hR hmargin
  exact ⟨(hroot hT hb).trans hbound, hP.trans hbound⟩

end HilbertQuarter.MeshRigidity
