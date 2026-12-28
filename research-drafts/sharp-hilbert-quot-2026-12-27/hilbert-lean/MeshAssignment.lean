import LocalCharge
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Integral assignments to the two planes

An energy minimizer over integral assignments has a supporting price
up to the self-intersection error of a single change of plane.
-/
noncomputable section
namespace HilbertQuarter.MeshAssignment
open Dual Finset
open scoped BigOperators

variable {I : Type*} [DecidableEq I]

def tail (s : Finset I) (A : I → ℕ) (side : I → Bool) (b : Bool) (t : ℕ) : ℕ :=
  ∑ i ∈ s, if side i = b then cut (A i) t else 0

def plan (s : Finset I) (A B : I → ℕ) (side : I → Bool) : Plan :=
  s.toList.map fun i => ⟨A i,B i,if side i then 1 else 0,if side i then 0 else 1⟩

theorem left_plan (s : Finset I) (A B : I → ℕ) (side : I → Bool) :
    left (plan s A B side) = tail s A side true := by
  funext t
  unfold plan tail
  conv => rhs; rw [← s.toList_toFinset, List.sum_toFinset _ s.nodup_toList]
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, left, ih]
    cases side i <;> simp

theorem right_plan (s : Finset I) (A B : I → ℕ) (side : I → Bool) :
    right (plan s A B side) = tail s B side false := by
  funext t
  unfold plan tail
  conv => rhs; rw [← s.toList_toFinset, List.sum_toFinset _ s.nodup_toList]
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, right, ih]
    cases side i <;> simp

def value (T : ℕ) (s : Finset I) (A B : I → ℕ) (side : I → Bool) :=
  energy T (plan s A B side)

private theorem dot_add_left (T : ℕ) (x y z : Trace) :
    dot T (fun t => x t + y t) z = dot T x z + dot T y z := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [dot,ih]; ring

private theorem dot_add_right (T : ℕ) (x y z : Trace) :
    dot T x (fun t => y t + z t) = dot T x y + dot T x z := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [dot,ih]; ring

private theorem dot_comm (T : ℕ) (x y : Trace) : dot T x y = dot T y x := by
  induction T with
  | zero => rfl
  | succ T ih => simp [dot,ih,Nat.mul_comm]

private theorem dot_shift (T : ℕ) (x y : Trace) :
    dot T (fun t => x t + y t) (fun t => x t + y t) =
      dot T x x + 2 * dot T x y + dot T y y := by
  rw [dot_add_left,dot_add_right,dot_add_right,dot_comm T y x]
  omega

private theorem dot_cut (T a : ℕ) : dot T (cut a) (cut a) = min T a := by
  induction T with
  | zero => simp [dot]
  | succ T ih =>
    rw [dot,ih]
    by_cases h : T < a
    · rw [min_eq_left h.le,min_eq_left (by omega : T + 1 ≤ a)]
      simp [cut,h]
    · rw [min_eq_right (by omega : a ≤ T),min_eq_right (by omega : a ≤ T + 1)]
      simp [cut,h]

private theorem tail_insert (s : Finset I) (A : I → ℕ) (side : I → Bool) (b : Bool)
    {i : I} (hi : i ∉ s) :
    tail (insert i s) A side b = fun t =>
      tail s A side b t + if side i = b then cut (A i) t else 0 := by
  funext t
  simp [tail,sum_insert hi,Nat.add_comm]

private theorem tail_update (s : Finset I) (A : I → ℕ) (side : I → Bool)
    (b c : Bool) {i : I} (hi : i ∉ s) :
    tail s A (Function.update side i c) b = tail s A side b := by
  funext t
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

private theorem value_true (T : ℕ) (s : Finset I) (A B : I → ℕ) (side : I → Bool)
    {i : I} (hi : i ∉ s) (hs : side i = true) :
    value T (insert i s) A B side = value T s A B side +
      2 * dot T (tail s A side true) (cut (A i)) + min T (A i) := by
  simp only [value,energy,pair,left_plan,right_plan,tail_insert s A side true hi,
    tail_insert s B side false hi,hs,ite_true,Bool.true_eq_false,ite_false,Nat.add_zero,
    dot_shift,dot_cut]
  exact (show
    dot T (tail s A side true) (tail s A side true) + 2 * dot T (tail s A side true) (cut (A i)) +
      min T (A i) + dot T (tail s B side false) (tail s B side false) =
      dot T (tail s A side true) (tail s A side true) + dot T (tail s B side false) (tail s B side false) +
        2 * dot T (tail s A side true) (cut (A i)) + min T (A i) by omega)

private theorem value_false (T : ℕ) (s : Finset I) (A B : I → ℕ) (side : I → Bool)
    {i : I} (hi : i ∉ s) (hs : side i = false) :
    value T (insert i s) A B side = value T s A B side +
      2 * dot T (tail s B side false) (cut (B i)) + min T (B i) := by
  simp only [value,energy,pair,left_plan,right_plan,tail_insert s A side true hi,
    tail_insert s B side false hi,hs,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero,
    dot_shift,dot_cut]
  exact (show
    dot T (tail s A side true) (tail s A side true) +
      (dot T (tail s B side false) (tail s B side false) + 2 * dot T (tail s B side false) (cut (B i)) +
        min T (B i)) =
      dot T (tail s A side true) (tail s A side true) + dot T (tail s B side false) (tail s B side false) +
        2 * dot T (tail s B side false) (cut (B i)) + min T (B i) by omega)

private theorem price_true (T : ℕ) (s : Finset I) (A B : I → ℕ) (side : I → Bool)
    {i : I} (hi : i ∉ s) (hs : side i = true) :
    F T (plan (insert i s) A B side) (A i) =
      dot T (tail s A side true) (cut (A i)) + min T (A i) ∧
    G T (plan (insert i s) A B side) (B i) = dot T (tail s B side false) (cut (B i)) := by
  simp [F,G,left_plan,right_plan,tail_insert s A side true hi,
    tail_insert s B side false hi,hs,dot_add_left,dot_cut]

private theorem price_false (T : ℕ) (s : Finset I) (A B : I → ℕ) (side : I → Bool)
    {i : I} (hi : i ∉ s) (hs : side i = false) :
    F T (plan (insert i s) A B side) (A i) = dot T (tail s A side true) (cut (A i)) ∧
    G T (plan (insert i s) A B side) (B i) =
      dot T (tail s B side false) (cut (B i)) + min T (B i) := by
  simp [F,G,left_plan,right_plan,tail_insert s A side true hi,
    tail_insert s B side false hi,hs,dot_add_left,dot_cut]

private theorem actual_price (T : ℕ) (s : Finset I) (A B : I → ℕ) (side : I → Bool) :
    value T s A B side = ∑ i ∈ s, if side i then F T (plan s A B side) (A i)
      else G T (plan s A B side) (B i) := by
  unfold value energy
  conv => rhs; rw [← s.toList_toFinset, List.sum_toFinset _ s.nodup_toList]
  rw [Finset.toList_toFinset]
  let atom := fun i => (⟨A i,B i,if side i then 1 else 0,if side i then 0 else 1⟩ : Atom)
  have eq (z : Plan) (l : List I) : pair T z (l.map atom) =
      (l.map fun i => if side i then F T z (A i) else G T z (B i)).sum := by
    induction l with
    | nil => simp [pair_nil]
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,pair_cons,ih,atom]
      cases side i <;> simp
  exact eq _ _

/-- Any integral minimizer pairs against the cellwise minimum price up
to the self terms. The same estimate holds at any fixed cutoff. -/
theorem support (T : ℕ) (s : Finset I) (A B : I → ℕ) (side : I → Bool)
    (h : ∀ side' : I → Bool, value T s A B side ≤ value T s A B side') :
    2 * value T s A B side ≤
      2 * (∑ i ∈ s, min (F T (plan s A B side) (A i)) (G T (plan s A B side) (B i))) +
        ∑ i ∈ s, (min T (A i) + min T (B i)) := by
  rw [actual_price,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i hi
  let s' := s.erase i
  have hn : i ∉ s' := notMem_erase i s
  have he : insert i s' = s := insert_erase hi
  have hm (c : Bool) := h (Function.update side i c)
  rw [← he] at hm ⊢
  cases hb : side i with
  | false =>
    have ha := hm true
    rw [value_false T s' A B side hn hb,
      value_true T s' A B _ hn (Function.update_self ..)] at ha
    simp only [value,energy,pair,left_plan,right_plan,tail_update _ _ _ _ _ hn] at ha
    rcases price_false T s' A B side hn hb with ⟨hF,hG⟩
    simp only [Bool.false_eq_true,ite_false,hF,hG]
    omega
  | true =>
    have ha := hm false
    rw [value_true T s' A B side hn hb,
      value_false T s' A B _ hn (Function.update_self ..)] at ha
    simp only [value,energy,pair,left_plan,right_plan,tail_update _ _ _ _ _ hn] at ha
    rcases price_true T s' A B side hn hb with ⟨hF,hG⟩
    simp only [ite_true,hF,hG]
    omega

variable [Fintype I]

theorem minimize (T : ℕ) (s : Finset I) (A B : I → ℕ) :
    ∃ side : I → Bool, ∀ side' : I → Bool, value T s A B side ≤ value T s A B side' := by
  classical
  obtain ⟨side,_,h⟩ := (univ : Finset (I → Bool)).exists_min_image
    (value T s A B) ⟨fun _ => true,mem_univ _⟩
  exact ⟨side,fun side' => h side' (mem_univ _)⟩

end HilbertQuarter.MeshAssignment
