import MeshPositiveCapacity
import MeshStaircaseFit

/-!
# A common denominator for the positive branches

Rounding to odd numerators at a power-of-two denominator keeps the
branch orders coprime and makes the successor congruence available.
-/

noncomputable section
open scoped BigOperators
namespace HilbertQuarter.Mesh
open Branch

def oddNumerator {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]
    (d : ℕ) (s : R) : ℕ :=
  2 * ⌊(d : R) * s / 2⌋₊ + 1

section Rounded

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]

theorem oddNumerator_odd (d : ℕ) (s : R) : Odd (oddNumerator d s) :=
  ⟨_, rfl⟩

theorem oddNumerator_error (d : ℕ) {s : R} (hs : 0 ≤ s) :
    |(oddNumerator d s : R) - (d : R) * s| ≤ 1 := by
  let t := (d : R) * s / 2
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hs) (by norm_num)
  have hlo := Nat.floor_le ht
  have hhi := Nat.lt_floor_add_one t
  rw [abs_le]
  constructor <;> simp only [oddNumerator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, ← show t = (d : R) * s / 2 from rfl] <;> dsimp only [t] at * <;> linarith

theorem oddNumerator_mono (d : ℕ) : Monotone (oddNumerator (R := R) d) := by
  intro s t hst
  have hle : (d : R) * s / 2 ≤ (d : R) * t / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)) (by norm_num)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.floor_mono hle)) _

theorem oddNumerator_gt {d : ℕ} (hd : Even d) {s : R} (hs : 1 ≤ s) :
    d < oddNumerator d s := by
  obtain ⟨q, hq⟩ := hd
  have hqR : (d : R) = (q : R) + (q : R) := by exact_mod_cast hq
  have hprod := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d : (0 : R) ≤ d)
  have ht : (q : R) ≤ (d : R) * s / 2 := by
    apply (le_div_iff₀ (show (0 : R) < 2 by norm_num)).2
    linarith
  have hf := Nat.le_floor ht
  unfold oddNumerator
  omega

variable {U : Type} {m : ℕ} (u : U ≃ Fin (m+1))

/-- The vertical weight is exact. Horizontal weights round slopes after
enforcing the lower bound one. -/
def integralWeights (d : ℕ) (fit : Fin m → R) (l : U) : ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun i => oddNumerator d (max 1 (fit i))) d (u l)

@[simp] theorem integralWeights_last (d : ℕ) (fit : Fin m → R) :
    integralWeights u d fit (u.symm (Fin.last m)) = d := by simp [integralWeights]

@[simp] theorem integralWeights_base (d : ℕ) (fit : Fin m → R) (i : Fin m) :
    integralWeights u d fit (u.symm i.castSucc) = oddNumerator d (max 1 (fit i)) := by
  simp [integralWeights]

theorem integralWeights_error (d : ℕ) (fit : Fin m → R) {η : R}
    (hη : 0 ≤ η) (hfit : ∀ i, 1 - η ≤ fit i) (l : U) :
    |(integralWeights u d fit l : R) - (d : R) * Staircase.chartWeights u fit l| ≤
      1 + (d : R) * η := by
  rw [← u.symm_apply_apply l]
  refine Fin.lastCases ?_ (fun i => ?_) (u l)
  · simp only [integralWeights_last, Staircase.chartWeights_last, mul_one, sub_self, abs_zero]
    positivity
  · rw [integralWeights_base, Staircase.chartWeights_base]
    have he := oddNumerator_error d (show 0 ≤ max 1 (fit i) by positivity)
    have hlo : 0 ≤ max 1 (fit i) - fit i := sub_nonneg.mpr (le_max_right _ _)
    have hhi : max 1 (fit i) - fit i ≤ η := by
      rcases le_total 1 (fit i) with h | h
      · simpa [max_eq_right h] using hη
      · rw [max_eq_left h]
        linarith [hfit i]
    have hdist : |(d : R) * (max 1 (fit i) - fit i)| ≤ (d : R) * η := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlo)]
      exact mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)
    have hid : (integralWeights u d fit (u.symm i.castSucc) : R) - (d : R) * fit i =
      ((oddNumerator d (max 1 (fit i)) : R) - (d : R) * max 1 (fit i)) +
        (d : R) * (max 1 (fit i) - fit i) := by
      rw [integralWeights_base]
      ring
    rw [integralWeights_base] at hid
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add he hdist)

end Rounded

/-- Supply either branch plane using an odd numerator and the common
power of two as denominator. -/
def positiveSlope (s a : ℕ) (ha : Odd a) : Slope where
  a := a
  d := 2 ^ (s+1)
  ha := by obtain ⟨k, hk⟩ := ha; omega
  hd := by positivity
  cop := (coprime_odd_numerator _ _ ha).symm

variable {U : Type} (w : U → ℕ) {j k₁ k₂ : U} {s : ℕ}

theorem positiveSlope_allowed (hjk₁ : j ≠ k₁) (hjk₂ : j ≠ k₂) (hk₁k₂ : k₁ ≠ k₂)
    (hd : w j = 2 ^ (s+1)) (hw₁ : w j ≤ w k₁) (hw₂ : w k₁ ≤ w k₂)
    (hodd₁ : Odd (w k₁)) (hodd₂ : Odd (w k₂)) (side : Bool) :
    Allowed w (positiveSlope s (if side then w k₂ else w k₁)
      (by cases side <;> assumption)) side := by
  cases side
  · exact ⟨j, k₁, hjk₁, hd.le, hw₁, le_rfl, by simp⟩
  · exact ⟨j, k₁, hjk₁, hd.le, hw₁.trans hw₂, hw₂, fun _ => ⟨k₂, hjk₂, hk₁k₂, le_rfl⟩⟩

end HilbertQuarter.Mesh
