import Std
namespace HilbertQuarter.Assignment

/-- The sharp scalar inequality after squaring and clearing denominators.
The group with p entries is either the same size as the other or one larger. -/
def lhs (x y p q : Nat) :=
  2^(p+q+1) * (x^p * y^q * min x y)^2

theorem twice (x y : Nat) : 2*x*y ≤ x^2+y^2 := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind

theorem base (x y : Nat) : 2*(min x y)^2 ≤ x^2+y^2 := by
  have a := Nat.pow_le_pow_left (Nat.min_le_left x y) 2
  have b := Nat.pow_le_pow_left (Nat.min_le_right x y) 2
  omega

theorem assign (x y p q : Nat) (hp : q ≤ p) (hq : p ≤ q+1) :
    lhs x y p q ≤ (x^2+y^2)^(p+q+1) := by
  have h := Nat.pow_le_pow_left (twice x y) q
  rw [Nat.mul_pow, Nat.mul_pow] at h
  have t := Nat.pow_le_pow_left h 2
  rcases (show p=q ∨ p=q+1 by omega) with he | he
  · subst p
    have a := Nat.mul_le_mul t (base x y)
    unfold lhs
    rw [Nat.pow_succ, Nat.pow_add, Nat.pow_succ (x^2+y^2), Nat.pow_add (x^2+y^2)]
    grind
  · subst p
    have a := Nat.mul_le_mul h (twice x y)
    have b := Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^q * x^q * y^q * (2*x)) (Nat.min_le_right x y)) 2
    have c := Nat.pow_le_pow_left a 2
    unfold lhs
    rw [Nat.pow_succ, Nat.pow_add, Nat.pow_succ 2, Nat.pow_succ x,
        Nat.pow_succ (x^2+y^2), Nat.pow_add (x^2+y^2), Nat.pow_succ (x^2+y^2)]
    grind

theorem rigidity (x y p q : Nat) (hp : q ≤ p) (hq : p ≤ q+1) (pos : 0 < q)
    (eq : lhs x y p q = (x^2+y^2)^(p+q+1)) : x = y := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le pos
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
  have h := assign x y b a (by omega) (by omega)
  have step : lhs x y (1+b) (1+a) = lhs x y b a * (2*x*y)^2 := by
    unfold lhs
    rw [show 1+b+(1+a)+1 = b+a+1+2 by omega, Nat.pow_add, Nat.pow_add x, Nat.pow_add y]
    grind
  rw [step,show 1+b+(1+a)+1 = b+a+1+2 by omega, Nat.pow_add] at eq
  have z : 2*x*y = x^2+y^2 := by
    by_cases hxy : x^2+y^2 = 0
    · have := twice x y
      omega
    have ha : 0 < (x^2+y^2)^(b+a+1) := Nat.pow_pos (by omega)
    have hu := Nat.mul_le_mul_right ((2*x*y)^2) h
    rw [eq] at hu
    have hi := (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
      (Nat.le_of_mul_le_mul_left hu ha)
    have := twice x y
    omega
  rcases Nat.le_total x y with h'|h'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    have : d*d = 0 := by grind
    have hd : d = 0 := (Nat.mul_eq_zero.mp this).elim id id
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    have : d*d = 0 := by grind
    have hd : d = 0 := (Nat.mul_eq_zero.mp this).elim id id
    omega
end HilbertQuarter.Assignment
