import BoxOrder

/-!
# A weighted local term order with fixed variable priorities

Ordinary degree has first priority. A base n+2 expansion breaks ties and
the generator position has last priority.
-/
noncomputable section
namespace HilbertQuarter.Box
variable {U : Type} [Fintype U] {e n r : ℕ}

private def digits (f : Fin r → Fin n) : ℕ := ∑ i, (n+2)^i.val * (f i).val

private theorem peel (f : Fin (r+1) → Fin n) :
    digits f = (f 0).val + (n+2) * digits (fun i : Fin r => f i.succ) := by
  unfold digits
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

private theorem digit_bound (f : Fin r → Fin n) :
    digits f < (n+2)^r := by
  induction r with
  | zero => simp [digits]
  | succ r ih =>
    rw [peel,pow_succ']
    have H := Nat.mul_le_mul_left (n+2) (ih (fun i => f i.succ))
    rw [Nat.succ_eq_add_one,Nat.mul_add,mul_one] at H
    omega

private theorem digit_inj : Function.Injective (digits (r := r) (n := n)) := by
  induction r with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ r ih =>
    intro f g h
    rw [peel,peel] at h
    have he := congrArg (· % (n+2)) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show (f 0).val < n+2 by omega),
      Nat.mod_eq_of_lt (show (g 0).val < n+2 by omega)] at he
    rw [he] at h
    have ht := ih ((Nat.mul_right_inj (by omega : n+2 ≠ 0)).mp (Nat.add_left_cancel h))
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext he
    | succ j => exact congrFun ht j

variable (e n) (u : U ≃ Fin r)

def priority (i : U) : ℕ := e * ((n+2)^r + (n+2)^(u i).val)

omit [Fintype U] in
theorem priority_lt (he : 0 < e) {i j} (h : u i < u j) :
    priority e n u i < priority e n u j :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by omega) h) _) he

variable {e n}

theorem weight_code (b : Idx U e n) :
    weight (priority e n u) Fin.val b =
      b.1.val + e * (digits (b.2 ∘ u.symm) + (n+2)^r * degree b) := by
  have hu := u.sum_comp (fun i => (n+2)^i.val * (b.2 (u.symm i)).val)
  simp only [Equiv.symm_apply_apply] at hu
  unfold weight priority degree digits
  simp only [Function.comp_apply,← hu,mul_assoc,add_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem priority_inj : Function.Injective (weight (n := n) (e := e) (priority e n u) Fin.val) := by
  intro b c he
  rw [weight_code,weight_code] at he
  have hj := congrArg (· % e) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.1.isLt,Nat.mod_eq_of_lt c.1.isLt] at hj
  rw [hj] at he
  have hd := congrArg (· % (n+2)^r)
    ((Nat.mul_right_inj (by omega : e ≠ 0)).mp (Nat.add_left_cancel he))
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit_bound _)] at hd
  refine Prod.ext (Fin.ext hj) ?_
  funext i
  simpa using congrFun (digit_inj hd) (u i)

theorem degree_lt_weight {b c : Idx U e n} (h : degree b < degree c) :
    weight (priority e n u) Fin.val b < weight (priority e n u) Fin.val c := by
  rw [weight_code,weight_code]
  have hd : digits (b.2 ∘ u.symm) + (n+2)^r * degree b <
      digits (c.2 ∘ u.symm) + (n+2)^r * degree c := by
    have hv := Nat.mul_le_mul_left ((n+2)^r) h
    rw [Nat.succ_eq_add_one,Nat.mul_add,mul_one] at hv
    have := digit_bound (b.2 ∘ u.symm)
    omega
  have hv := Nat.mul_le_mul_left e hd
  rw [Nat.succ_eq_add_one,Nat.mul_add,mul_one] at hv
  omega

end HilbertQuarter.Box
