import MeshOptimize
import MeshMass

/-!
# Identifying the two-plane energy with the branch cost

For a common denominator the two tail energies account for every
ordered pair of branches. The remaining branch fees are the individual
conductor corrections.
-/
noncomputable section
namespace HilbertQuarter.MeshAssignment
open Finset
open scoped BigOperators

variable {I : Type*} [DecidableEq I]

private theorem dot_sum (T : ℕ) (f g : Dual.Trace) :
    Dual.dot T f g = ∑ t ∈ range T, f t * g t := by
  induction T with
  | zero => simp [Dual.dot]
  | succ T ih => rw [Dual.dot,ih,sum_range_succ]

private theorem pair_cut (T a b : ℕ) :
    ∑ t ∈ range T, Dual.cut a t * Dual.cut b t = min T (min a b) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ,ih]
    by_cases h : T < min a b
    · have ha : T < a := h.trans_le (min_le_left _ _)
      have hb : T < b := h.trans_le (min_le_right _ _)
      rw [min_eq_left h.le,min_eq_left (by omega : T+1 ≤ min a b)]
      simp [Dual.cut,ha,hb]
    · rw [min_eq_right (by omega : min a b ≤ T),min_eq_right (by omega : min a b ≤ T+1)]
      rcases le_total a b with hab | hab
      · have ha : ¬ T < a := by rw [min_eq_left hab] at h; exact h
        simp [Dual.cut,ha]
      · have hb : ¬ T < b := by rw [min_eq_right hab] at h; exact h
        simp [Dual.cut,hb]

omit [DecidableEq I] in
private theorem tail_pairs (T : ℕ) (s : Finset I) (A : I → ℕ) (side : I → Bool) (b : Bool) :
    Dual.dot T (tail s A side b) (tail s A side b) =
      ∑ i ∈ s, ∑ j ∈ s, if side i = b ∧ side j = b then min T (min (A i) (A j)) else 0 := by
  simp only [dot_sum,tail,sum_mul,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := range T)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : side i = b <;> by_cases hj : side j = b <;> simp [hi,hj,pair_cut,min_comm (A i) (A j)]

theorem value_pairs (T : ℕ) (s : Finset I) (A B : I → ℕ) (side : I → Bool) :
    value T s A B side =
      ∑ i ∈ s, ∑ j ∈ s, if side i = side j then
        min T (min (if side i then A i else B i) (if side j then A j else B j)) else 0 := by
  simp only [value,Dual.energy,Dual.pair,left_plan,right_plan,tail_pairs,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases hi : side i <;> cases hj : side j <;> simp

/-- The budget of the chosen slopes is the common-denominator tail
energy plus twice the sum of the individual fees. -/
theorem branch_cost {I : Type} [DecidableEq I] (T d : ℕ) (s : Finset I) (A B : I → ℕ) (side : I → Bool)
    (σ : I → Branch.Slope)
    (hT : ∀ i ∈ s, A i ≤ T ∧ B i ≤ T)
    (hσ : ∀ i ∈ s, (σ i).d = d ∧ (σ i).a = if side i then A i else B i) :
    Mesh.sqMass σ side s = d * value T s A B side + 2 * ∑ i ∈ s, (σ i).fee := by
  rw [value_pairs,Mesh.sqMass,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,add_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  by_cases hs : side i = side j
  · have hai : (σ i).a ≤ T := by
      rw [(hσ i hi).2]
      cases side i
      · exact (hT i hi).2
      · exact (hT i hi).1
    rw [ite_eq_left hs,ite_eq_left hs,Branch.Slope.hit,(hσ i hi).1,(hσ j hj).1,← (hσ i hi).2,← (hσ j hj).2]
    rw [min_eq_right ((min_le_left _ _).trans hai),Nat.mul_comm (σ i).a,← mul_min_of_nonneg _ _ (Nat.zero_le d)]
  · simp [hs]

end HilbertQuarter.MeshAssignment
