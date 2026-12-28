import TermOrder

/-!
# Powers of shifts and transfer of exponents
-/
noncomputable section
namespace HilbertQuarter.Box
open Matrix Module
variable {U F : Type} [Fintype U] [DecidableEq U] [Field F] {n e : ℕ} [NeZero n]
  {i j : U} {b : Idx U e n} {k : ℕ}

omit [Fintype U] [DecidableEq U] [NeZero n] in
theorem shift_ok (h : k ≤ (b.2 j).val) : (b.2 j).val - k < n := by omega

def trade (b : Idx U e n) (i j : U) (k : ℕ)
    (hj : k ≤ (b.2 j).val) (hi : (b.2 i).val + k < n) : Idx U e n :=
  set (set b j ⟨_,shift_ok hj⟩) i ⟨_,hi⟩

omit [NeZero n] [Fintype U] in
theorem trade_zero (b : Idx U e n) (i j : U) :
    trade b i j 0 (Nat.zero_le _) (by omega) = b := by
  simp [trade,set]

omit [NeZero n] [Fintype U] in
theorem trade_read (hj : k ≤ (b.2 j).val) (hi : (b.2 i).val + k < n) :
    ((trade b i j k hj hi).2 i).val = (b.2 i).val + k := by simp [trade,set]

omit [NeZero n] in
theorem trade_degree (h : i ≠ j) (hj : k ≤ (b.2 j).val) (hi : (b.2 i).val + k < n) :
    degree (trade b i j k hj hi) = degree b := by
  have ha := degree_set b j ⟨_,shift_ok hj⟩
  have hb := degree_set (set b j ⟨_,shift_ok hj⟩) i ⟨_,hi⟩
  have he : (set b j ⟨_,shift_ok hj⟩).2 i = b.2 i := by simp [set,h]
  rw [he] at hb
  unfold trade
  dsimp only at ha hb
  omega

omit [NeZero n] in
theorem trade_weight {w : U → ℕ} {c : Fin e → ℕ} (h : w i < w j)
    (hj : k ≤ (b.2 j).val) (hi : (b.2 i).val + k < n) :
    weight w c (trade b i j k hj hi) + (w j - w i) * k = weight w c b := by
  have ha := weight_set (w := w) (c := c) b j ⟨_,shift_ok hj⟩
  have hb := weight_set (w := w) (c := c) (set b j ⟨_,shift_ok hj⟩) i ⟨_,hi⟩
  have he : (set b j ⟨_,shift_ok hj⟩).2 i = b.2 i := by
    have hn : i ≠ j := fun e => h.ne (congrArg w e)
    simp [set,hn]
  rw [he] at hb
  dsimp only at ha hb
  rw [Nat.mul_add] at hb
  have ha' := Nat.mul_le_mul_left (w j) hj
  rw [Nat.mul_sub] at ha
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right k h.le
  unfold trade
  omega

omit [NeZero n] in
theorem shift_pow (b : Idx U e n) (i : U) (k : ℕ) :
    (action F U e n i ^ k) (Pi.single b 1) =
      if h : (b.2 i).val + k < n then Pi.single (set b i ⟨_,h⟩) 1 else 0 := by
  induction k with
  | zero =>
    rw [pow_zero,dite_eq_left (by omega),one_apply_eq_self]
    simp [set]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih]
    by_cases h : (b.2 i).val + k < n
    · rw [dite_eq_left h,move]
      simp [set,Nat.add_assoc]
    · rw [dite_eq_right h,map_zero,dite_eq_right (by omega)]

def turn (i j : U) (b : Idx U e n) (k : ℕ) : Idx U e n → F :=
  (action F U e n i ^ k)
    ((action F U e n j ^ ((b.2 j).val - k)) (Pi.single (set b j 0) 1))

theorem turn_eq (h : i ≠ j) (hj : k ≤ (b.2 j).val) :
    turn (F := F) i j b k =
      if hi : (b.2 i).val + k < n then Pi.single (trade b i j k hj hi) 1 else 0 := by
  have hp : ((set b j 0).2 j).val + ((b.2 j).val - k) < n := by
    simp [set,shift_ok hj]
  rw [turn,shift_pow,dite_eq_left hp,shift_pow]
  simp [trade,set,h]

end HilbertQuarter.Box
