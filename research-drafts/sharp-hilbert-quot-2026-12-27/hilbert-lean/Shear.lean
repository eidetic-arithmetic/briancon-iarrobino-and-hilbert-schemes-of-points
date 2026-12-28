import BorelMinor
import ShiftPower

/-!
# Binomial shear in every characteristic

Keep the powers and the binomial coefficients separate. A nonzero
coefficient at a transferred monomial never requires division by an
integer, including in the case of a large inseparable power.
-/
noncomputable section
namespace HilbertQuarter.Box
open Echelon Matrix
variable {U K F : Type} [Fintype U] [DecidableEq U] [Field K] [Field F] [Algebra K F]
  {n e : ℕ} [NeZero n] {i j : U} {a b : Idx U e n} {k : ℕ}

def mixed (i j : U) (t : F) : Module.End F (Idx U e n → F) :=
  t • action F U e n i + action F U e n j

def shear (e n : ℕ) [NeZero n] (i j : U) (t : F) : Matrix (Idx U e n) (Idx U e n) F :=
  Matrix.of fun a b => (mixed i j t ^ (b.2 j).val) (Pi.single (set b j 0) 1) a

theorem shear_axis (i j : U) (t : F) (b : Idx U e n) :
    (shear e n i j t).mulVecLin (Pi.single b 1) =
      (mixed i j t ^ (b.2 j).val) (Pi.single (set b j 0) 1) := by
  rw [mulVecLin_apply,mulVec_single_one]
  rfl

theorem expand_shear (i j : U) (t : F) (a b : Idx U e n) :
    shear e n i j t a b = ∑ k ∈ Finset.range ((b.2 j).val+1),
      ((b.2 j).val.choose k : F) * (t^k * turn i j b k a) := by
  rw [shear,Matrix.of_apply,mixed,((commute i j).smul_left t).add_pow,
    LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Nat.cast_comm,← nsmul_eq_mul,LinearMap.smul_apply,Pi.smul_apply,
    nsmul_eq_mul,smul_pow,mul_apply_eq_comp,LinearMap.smul_apply,Pi.smul_apply]
  rfl

theorem shear_support (h : i ≠ j) {t : F} (ha : shear e n i j t a b ≠ 0) :
    ∃ (k : ℕ) (hj : k ≤ (b.2 j).val) (hi : (b.2 i).val + k < n),
      a = trade b i j k hj hi := by
  rw [expand_shear] at ha
  obtain ⟨k,hk,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [turn_eq h hj] at hx
  split at hx
  · rename_i hi
    exact ⟨k,hj,hi,by by_contra hn; simp [hn] at hx⟩
  · simp at hx

theorem shear_at (h : i ≠ j) (t : F) (hj : k ≤ (b.2 j).val) (hi : (b.2 i).val + k < n) :
    shear e n i j t (trade b i j k hj hi) b = ((b.2 j).val.choose k : F) * t^k := by
  rw [expand_shear,Finset.sum_eq_single k]
  · simp [turn_eq h hj,hi]
  · intro l hl ne
    have hl' := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    rw [turn_eq h hl']
    split
    · rename_i hi'
      have hn : trade b i j k hj hi ≠ trade b i j l hl' hi' := by
        intro he
        have he' := congrArg (fun x => (x.2 i).val) he
        rw [trade_read,trade_read] at he'
        omega
      simp [hn]
    · simp
  · simp [hj]

theorem shear_diag (h : i ≠ j) (t : F) (b : Idx U e n) :
    shear e n i j t b b = 1 := by
  simpa [trade_zero] using
    shear_at h t (k := 0) (b := b) (Nat.zero_le _) (by omega)

theorem shear_degree (h : i ≠ j) {t : F} (ha : shear e n i j t a b ≠ 0) :
    degree a = degree b := by
  obtain ⟨_,hj,hi,rfl⟩ := shear_support h ha
  exact trade_degree h hj hi

variable {w : U → ℕ} {c : Fin e → ℕ}

theorem shear_prior (h : w i < w j) {t : F} (ha : shear e n i j t a b ≠ 0) :
    weight w c a ≤ weight w c b := by
  have ne : i ≠ j := fun he => h.ne (congrArg w he)
  obtain ⟨_,hj,hi,rfl⟩ := shear_support ne ha
  exact Nat.le.intro (trade_weight h hj hi)

theorem shear_injective (ha : Function.Injective (weight (n := n) w c)) (h : w i < w j) (t : F) :
    Function.Injective (shear e n i j t).mulVecLin :=
  triangular ha (fun b => (shear_diag (fun he => h.ne (congrArg w he)) t b).symm ▸ one_ne_zero)
    fun _ _ => shear_prior h

theorem shear_contracts (K F : Type) [Field K] [Field F] [Algebra K F] (h : w i < w j) :
    Contracts (weight (n := n) w c)
      (fun t : K => shear e n i j (algebraMap K F t ^ (w j - w i))) := by
  intro t a b
  simp only [map_one,one_pow]
  have ne : i ≠ j := fun he => h.ne (congrArg w he)
  by_cases he : ∃ (k : ℕ) (hj : k ≤ (b.2 j).val) (hi : (b.2 i).val + k < n),
      a = trade b i j k hj hi
  · obtain ⟨k,hj,hi,rfl⟩ := he
    rw [shear_at ne,shear_at ne,one_pow,mul_one,← pow_mul,← trade_weight (c := c) h hj hi,
      pow_add]
    ac_rfl
  · have hz (x : F) : shear e n i j x a b = 0 := by
      by_contra hn
      exact he (shear_support ne hn)
    rw [hz,hz,mul_zero,zero_mul]

end HilbertQuarter.Box
