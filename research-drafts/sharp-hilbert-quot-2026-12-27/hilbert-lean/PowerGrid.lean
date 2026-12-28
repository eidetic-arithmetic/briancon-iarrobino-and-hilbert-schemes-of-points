import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A power grid for sparse elimination

For fixed D the positive test points are D-th powers, together with the
clipped endpoint. The ratio of adjacent powers tends to one. Choosing
D = 4r makes the number of records per position O_r((1+h)^(1/4)).
-/
namespace HilbertQuarter.PowerGrid
variable (D : ℕ) [NeZero D]

private theorem exists_larger (h : ℕ) : ∃ i : ℕ, h < i ^ D :=
  ⟨h+1,(Nat.lt_succ_self h).trans_le (Nat.le_self_pow (NeZero.ne D) _)⟩

def root (h : ℕ) := Nat.find (exists_larger D h) - 1

theorem upper (h : ℕ) : h < (root D h + 1) ^ D := by
  have hp : Nat.find (exists_larger D h) ≠ 0 := by
    intro he
    have hh := Nat.find_spec (exists_larger D h)
    rw [he,zero_pow (NeZero.ne D)] at hh
    omega
  rw [root,Nat.sub_add_cancel (by omega)]
  exact Nat.find_spec (exists_larger D h)

theorem le_root {k h : ℕ} : k ≤ root D h ↔ k ^ D ≤ h := by
  constructor
  · intro he
    by_contra! hn
    have hmin := Nat.find_min' (exists_larger D h) hn
    by_cases hk : k = 0
    · rw [hk,zero_pow (NeZero.ne D)] at hn
      omega
    unfold root at he
    omega
  · intro he
    by_contra! hn
    exact (upper D h).not_ge ((Nat.pow_le_pow_left hn D).trans he)

theorem lower (h : ℕ) : root D h ^ D ≤ h := (le_root D).mp le_rfl

theorem root_mono {a b : ℕ} (h : a ≤ b) : root D a ≤ root D b :=
  (le_root D).mpr ((lower D _).trans h)

theorem coarse (x : ℕ) : x / 2 ^ D ≤ root D x ^ D := by
  by_cases h : root D x = 0
  · have hh := upper D x
    rw [h,zero_add,one_pow] at hh
    simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh)]
  apply Nat.div_le_of_le_mul
  rw [← mul_pow]
  exact (upper D x).le.trans (Nat.pow_le_pow_left (by omega) _)

def Test (h x : ℕ) : Prop := x ≤ h ∧ (x = h ∨ ∃ k, x = k ^ D)

omit [NeZero D] in
theorem endpoint (h : ℕ) : Test D h h := ⟨le_rfl,Or.inl rfl⟩

theorem zero (h : ℕ) : Test D h 0 := ⟨Nat.zero_le _,Or.inr ⟨0,(zero_pow (NeZero.ne D)).symm⟩⟩

theorem down {h x : ℕ} (hx : x ≤ h) : Test D h (root D x ^ D) :=
  ⟨(lower D x).trans hx,Or.inr ⟨_,rfl⟩⟩

def ceil (h x : ℕ) := min h ((root D x+1)^D)

theorem up (h x : ℕ) : Test D h (ceil D h x) :=
  ⟨min_le_left _ _,(min_choice _ _).imp_right fun e => ⟨_,e⟩⟩

theorem ceil_ge {x h : ℕ} (hx : x ≤ h) : x ≤ ceil D h x :=
  le_min hx (upper D x).le

theorem gap (h x : ℕ) : ceil D h x - root D x ^ D ≤ (root D x + 1)^D - root D x ^ D :=
  Nat.sub_le_sub_right (min_le_right _ _) _

def lookup (h : ℕ) (k : Fin (root D h + 2)) := if k.val ≤ root D h then k.val ^ D else h

theorem lookup_surj (h : ℕ) {x : ℕ} (hx : Test D h x) :
    ∃ k, lookup D h k = x := by
  rcases hx with ⟨hle,rfl | ⟨k,rfl⟩⟩
  · exact ⟨⟨root D x+1,by omega⟩,by simp [lookup]⟩
  · have hk := (le_root D).mpr hle
    exact ⟨⟨k,by omega⟩,by simp [lookup,hk]⟩

theorem cost (h : ℕ) : (root D h + 2)^D ≤ 3^D * (1+h) := by
  by_cases he : root D h = 0
  · rw [he,zero_add]
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) D).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp := Nat.pow_le_pow_left (show root D h + 2 ≤ 3 * root D h by omega) D
  rw [mul_pow] at hp
  exact hp.trans (Nat.mul_le_mul_left _ ((lower D h).trans (by omega)))

end HilbertQuarter.PowerGrid
