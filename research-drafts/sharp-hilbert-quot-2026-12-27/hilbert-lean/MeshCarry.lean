import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-!
# A uniform interval for carry-free Borel moves

A single displacement works at a point in every interval of its own length.
The displacement is within a factor of four of the requested scale in every
characteristic.
-/

namespace HilbertQuarter.Mesh

private theorem choose_div_pow {p : ℕ} [Fact p.Prime] (k a t : ℕ) :
    a.choose (p ^ k * t) ≡ (a / p ^ k).choose t [MOD p] := by
  induction k generalizing a with
  | zero => simp [Nat.ModEq.refl]
  | succ k ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    rw [pow_succ', mul_assoc, ← Nat.div_div_eq_div_mul]
    apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
    simpa [Nat.mul_div_cancel_left _ hp] using ih (a / p)

private theorem choose_digit_ne_zero {K : Type*} [Field K] {p a t : ℕ}
    [CharP K p] (hp : p.Prime) (ht : t ≤ a) (ha : a < p) :
    (a.choose t : K) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff K p]
  intro h
  have hfac : a.choose t ∣ a.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial ht]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ha.not_ge (hp.dvd_factorial.mp (h.trans hfac))

private theorem choose_at_block {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (k t r b : ℕ) (hr : r + p ^ k * t < p * p ^ k) :
    (((r + p * p ^ k * b + p ^ k * t).choose (p ^ k * t) : ℕ) : K) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let q := p ^ k
  have hq : 0 < q := pow_pos hp.pos _
  have htop : (r + q * t) / q < p := (Nat.div_lt_iff_lt_mul hq).2 hr
  have ht : t ≤ (r + q * t) / q := by
    apply (Nat.le_div_iff_mul_le hq).2
    rw [Nat.mul_comm t q]
    exact Nat.le_add_left _ _
  have ha : (r + p * q * b + q * t) / q = (r + q * t) / q + p * b := by
    rw [show r + p * q * b + q * t = r + q * t + q * (p * b) by ring]
    rw [Nat.add_mul_div_left _ _ hq]
  have hdigit : ((r + p * q * b + q * t) / q) % p = (r + q * t) / q := by
    rw [ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htop]
  have hfirst := choose_div_pow (p := p) k (r + p * q * b + q * t) t
  have hsecond := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := (r + p * q * b + q * t) / q) (k := t)
  rw [hdigit, Nat.mod_eq_of_lt (ht.trans_lt htop), Nat.div_eq_of_lt (ht.trans_lt htop),
    Nat.choose_zero_right, mul_one] at hsecond
  have he := CharP.natCast_eq_natCast' K p (hfirst.trans hsecond)
  exact he ▸ choose_digit_ne_zero (K := K) hp ht htop

private theorem exists_carry_step_prime (K : Type*) [Field K] {p B : ℕ}
    [CharP K p] (hp : p.Prime) (hB : 0 < B) :
    ∃ d : ℕ, B ≤ 4 * d ∧ d ≤ B ∧
      ∀ A : ℕ, ∃ a, A ≤ a ∧ a ≤ A + d ∧ ((a + d).choose d : K) ≠ 0 := by
  let k := Nat.log p B
  let q := p ^ k
  let m := B / q
  let t := max 1 (m / 2)
  let d := q * t
  let P := p * q
  have hq : 0 < q := pow_pos hp.pos _
  have hP : 0 < P := Nat.mul_pos hp.pos hq
  have hqB : q ≤ B := Nat.pow_log_le_self p hB.ne'
  have hBP : B < P := by
    simpa [P, q, k, pow_succ'] using Nat.lt_pow_succ_log_self hp.one_lt B
  have hm : 1 ≤ m := Nat.div_pos hqB hq
  have ht : t ≤ m := max_le hm (Nat.div_le_self _ _)
  have hmt : m + 1 ≤ 4 * t := by
    have hn : 1 ≤ t := le_max_left _ _
    have hm' : m / 2 ≤ t := le_max_right _ _
    omega
  have hdB : d ≤ B := by
    calc
      q * t ≤ q * m := Nat.mul_le_mul_left _ ht
      _ ≤ B := by simpa [m, Nat.mul_comm] using Nat.div_mul_le_self B q
  have hBd : B ≤ 4 * d := by
    have hlt : B < (m + 1) * q := (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_self m)
    calc
      B ≤ (m + 1) * q := hlt.le
      _ ≤ (4 * t) * q := Nat.mul_le_mul_right _ hmt
      _ = 4 * d := by dsimp [d]; ring
  refine ⟨d, hBd, hdB, fun A => ?_⟩
  have hA : A % P + P * (A / P) = A := Nat.mod_add_div A P
  by_cases h : A % P + d < P
  · refine ⟨A, le_rfl, Nat.le_add_right _ _, ?_⟩
    have he := choose_at_block (K := K) hp k t (A % P) (A / P) h
    change ((A % P + P * (A / P) + d).choose d : K) ≠ 0 at he
    rwa [hA] at he
  · let a := P * (A / P + 1)
    have hmA := Nat.mod_lt A hP
    have ha : a = P * (A / P) + P := by simp [a, Nat.mul_add]
    refine ⟨a, by omega, by omega, ?_⟩
    simpa [a, P, q, d] using
      choose_at_block (K := K) hp k t 0 (A / P + 1) (by simpa using hdB.trans_lt hBP)

/-- The interval length and the displacement bounds are independent of the field. -/
theorem exists_carry_step (K : Type*) [Field K] {B : ℕ} (hB : 0 < B) :
    ∃ d : ℕ, B ≤ 4 * d ∧ d ≤ B ∧
      ∀ A : ℕ, ∃ a, A ≤ a ∧ a ≤ A + d ∧ ((a + d).choose d : K) ≠ 0 := by
  let p := ringChar K
  rcases CharP.char_is_prime_or_zero K p with hp | hp
  · exact exists_carry_step_prime K hp hB
  · let : CharP K 0 := hp ▸ (inferInstance : CharP K p)
    let : CharZero K := CharP.charP_to_charZero K
    refine ⟨B, by omega, le_rfl, fun A => ⟨A, le_rfl, Nat.le_add_right _ _, ?_⟩⟩
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left B A)).ne'

end HilbertQuarter.Mesh
