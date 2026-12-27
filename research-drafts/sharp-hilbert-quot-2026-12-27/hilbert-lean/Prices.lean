import Assignment
import Dual

namespace HilbertQuarter.Prices

open Dual

/-- Each unit of primitive price records the height of its original step.
Equal price units can then be matched even when the time steps differ. -/
def tickets (f : Trace) : Nat → List Nat
  | 0 => []
  | m+1 => tickets f m ++ List.replicate (f m) (f m)

/-- The primitive at a cutoff counts exactly the tickets already issued. -/
theorem length_tickets_cut (f : Trace) (m a : Nat) :
    (tickets f (min m a)).length = dot m f (cut a) := by
  induction m with
  | zero => simp [tickets, dot]
  | succ m ih =>
    by_cases h : m < a
    · rw [Nat.min_eq_left (show m+1 ≤ a by omega), tickets, List.length_append,
        List.length_replicate, dot, cut, ite_eq_left h, Nat.mul_one]
      rw [Nat.min_eq_left (Nat.le_of_lt h)] at ih
      rw [ih]
    · rw [Nat.min_eq_right (show a ≤ m+1 by omega), dot, cut, ite_eq_right h,
        Nat.mul_zero, Nat.add_zero]
      rw [Nat.min_eq_right (show a ≤ m by omega)] at ih
      exact ih

theorem length_tickets_mono (f : Trace) (k m : Nat) (h : k ≤ m) :
    (tickets f k).length ≤ (tickets f m).length := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    simp [hk]
  | succ m ih =>
    by_cases hk : k ≤ m
    · rw [tickets, List.length_append]
      exact Nat.le_trans (ih hk) (Nat.le_add_right _ _)
    · have he : k = m+1 := by omega
      simp [he]

/-- Cutting a trace in time amounts to taking a prefix in primitive price. -/
theorem take_tickets_cut (f : Trace) (m a : Nat) :
    (tickets f m).take (dot m f (cut a)) = tickets f (min m a) := by
  rw [← length_tickets_cut]
  induction m with
  | zero => simp [tickets]
  | succ m ih =>
    by_cases h : m < a
    · rw [Nat.min_eq_left (show m+1 ≤ a by omega)]
      simp
    · have ha : a ≤ m := by omega
      rw [Nat.min_eq_right (Nat.le_trans ha (Nat.le_succ m)), tickets,
        List.take_append_of_le_length (length_tickets_mono f a m ha)]
      simpa only [Nat.min_eq_right ha] using ih

def score (p q : Nat) : List Nat → List Nat → Nat
  | a::as, b::bs => a^p * b^q + score p q as bs
  | _, _ => 0

theorem sum_tickets (f : Trace) (m : Nat) :
    (tickets f m).sum = dot m f f := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tickets, dot, ih]

theorem tickets_le (f : Trace) (m c : Nat) (h : ∀ t < m, f t ≤ c) :
    ∀ a ∈ tickets f m, a ≤ c := by
  induction m with
  | zero => simp [tickets]
  | succ m ih =>
    intro a ha
    simp only [tickets, List.mem_append, List.mem_replicate] at ha
    rcases ha with ha | ⟨_, rfl⟩
    · exact ih (fun t ht => h t (by omega)) a ha
    · exact h m (by omega)

theorem score_left (p q x y : Nat) (as bs : List Nat)
    (hx : ∀ a ∈ as, a ≤ x) (hy : ∀ b ∈ bs, b ≤ y) :
    score (p+1) q as bs ≤ x^p*y^q*as.sum := by
  induction as generalizing bs with
  | nil => simp [score]
  | cons a as ih =>
    cases bs with
    | nil => simp [score]
    | cons b bs =>
      have ha := Nat.pow_le_pow_left (hx a (by simp)) p
      have hb := Nat.pow_le_pow_left (hy b (by simp)) q
      have ht := Nat.mul_le_mul_right a (Nat.mul_le_mul ha hb)
      have hs := ih bs (fun t ht => hx t (by simp [ht]))
        (fun t ht => hy t (by simp [ht]))
      simp only [score, List.sum_cons, Nat.pow_succ]
      rw [Nat.mul_add]
      grind

theorem score_swap (p q : Nat) (as bs : List Nat) :
    score p q as bs = score q p bs as := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp [score, ih, Nat.mul_comm]

theorem score_right (p q x y : Nat) (as bs : List Nat)
    (hx : ∀ a ∈ as, a ≤ x) (hy : ∀ b ∈ bs, b ≤ y) :
    score p (q+1) as bs ≤ x^p*y^q*bs.sum := by
  rw [score_swap]
  simpa [Nat.mul_comm (y^q) (x^p)] using score_left q p y x bs as hy hx

/-- The sum over the common price units satisfies the sharp squared norm
bound for groups of equal size. The inputs need only have a height bound
whose square is at most the corresponding energy. -/
theorem score_even (q x y L R : Nat) (as bs : List Nat)
    (hx : ∀ a ∈ as, a ≤ x) (hy : ∀ b ∈ bs, b ≤ y)
    (hL : as.sum = L) (hR : bs.sum = R)
    (hxL : x^2 ≤ L) (hyR : y^2 ≤ R) :
    2^(q+1+(q+1)+1) * score (q+1) (q+1) as bs ^ 2 ≤
      (L+R)^(q+1+(q+1)+1) := by
  have ha := score_left q (q+1) x y as bs hx hy
  have hb := score_right (q+1) q x y as bs hx hy
  rw [hL, Nat.pow_succ y] at ha
  rw [hR, Nat.pow_succ x] at hb
  have hh : ((x*y)^q)^2 ≤ (L*R)^q := by
    rw [← Nat.pow_mul, Nat.mul_comm q 2, Nat.pow_mul, Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hxL hyR) q
  have ha2 := Nat.pow_le_pow_left ha 2
  have hb2 := Nat.pow_le_pow_left hb 2
  simp only [Nat.mul_pow] at hh ha2 hb2
  have ha3 := Nat.mul_le_mul hh (Nat.mul_le_mul_right (L^2) hyR)
  have hb3 := Nat.mul_le_mul hh (Nat.mul_le_mul_right (R^2) hxL)
  have ha4 : score (q+1) (q+1) as bs ^ 2 ≤ (L*R)^(q+1)*L := by
    calc
      _ ≤ ((x^q)^2*(y^q)^2)*(y^2*L^2) := by simpa [Nat.mul_assoc] using ha2
      _ ≤ (L*R)^q*(R*L^2) := by simpa only [Nat.mul_pow] using ha3
      _ = _ := by rw [Nat.pow_succ (L*R), Nat.pow_succ L, Nat.pow_one]; ac_rfl
  have hb4 : score (q+1) (q+1) as bs ^ 2 ≤ (L*R)^(q+1)*R := by
    calc
      _ ≤ ((x^q)^2*(y^q)^2)*(x^2*R^2) := by
        apply Nat.le_trans hb2
        exact Nat.le_of_eq (by ac_rfl)
      _ ≤ (L*R)^q*(L*R^2) := by simpa only [Nat.mul_pow] using hb3
      _ = _ := by rw [Nat.pow_succ (L*R), Nat.pow_succ R, Nat.pow_one]; ac_rfl
  have hc : 4*(L*R) ≤ (L+R)^2 := by
    have h := Assignment.twice L R
    grind
  have hd := Nat.pow_le_pow_left hc (q+1)
  rw [Nat.mul_pow, show 4 = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_mul] at hd
  have hk := Nat.mul_le_mul_left (2^(2*(q+1))) (Nat.add_le_add ha4 hb4)
  have hl := Nat.mul_le_mul_right (L+R) hd
  rw [show q+1+(q+1)+1 = 2*(q+1)+1 by omega, Nat.pow_succ, Nat.pow_succ (L+R)]
  grind

/-- The extra coordinate is charged to the first group. The bound uses
the energy of the second group to supply its missing factor. -/
theorem score_odd (q x y L R : Nat) (as bs : List Nat)
    (hx : ∀ a ∈ as, a ≤ x) (hy : ∀ b ∈ bs, b ≤ y)
    (hR : bs.sum = R) (hxL : x^2 ≤ L) (hyR : y^2 ≤ R) :
    2^(q+2+(q+1)+1) * score (q+2) (q+1) as bs ^ 2 ≤
      (L+R)^(q+2+(q+1)+1) := by
  have ha := score_right (q+2) q x y as bs hx hy
  rw [hR] at ha
  have ha2 := Nat.pow_le_pow_left ha 2
  have hLpow := Nat.pow_le_pow_left hxL (q+2)
  have hRpow := Nat.pow_le_pow_left hyR q
  rw [← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul] at hLpow hRpow
  simp only [Nat.mul_pow] at ha2
  have hc : score (q+2) (q+1) as bs ^ 2 ≤ (L*R)^(q+2) := by
    have hd := Nat.mul_le_mul_right (R^2) (Nat.mul_le_mul hLpow hRpow)
    rw [Nat.mul_pow, Nat.pow_add R]
    exact Nat.le_trans ha2 (Nat.le_trans hd (Nat.le_of_eq (by ac_rfl)))
  have hd : 4*(L*R) ≤ (L+R)^2 := by
    have h := Assignment.twice L R
    grind
  have he := Nat.pow_le_pow_left hd (q+2)
  rw [Nat.mul_pow, show 4 = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_mul] at he
  rw [show q+2+(q+1)+1 = 2*(q+2) by omega]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hc) he

theorem dot_first (f : Trace) (m : Nat) :
    f 0 ^ 2 ≤ dot (m+1) f f := by
  induction m with
  | zero => simp [dot, Nat.pow_two]
  | succ m ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem cut_anti (a s t : Nat) (hst : s ≤ t) : cut a t ≤ cut a s := by
  by_cases h : t < a
  · have hs : s < a := by omega
    simp [cut, h, hs]
  · simp [cut, h]

theorem left_anti (p : Plan) (s t : Nat) (hst : s ≤ t) :
    left p t ≤ left p s := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons z p ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (cut_anti z.a s t hst)) ih

theorem right_anti (p : Plan) (s t : Nat) (hst : s ≤ t) :
    right p t ≤ right p s := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons z p ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (cut_anti z.b s t hst)) ih

/-- The discrete inverse-price integral of the two tails of any plan
obeys the sharp bound with their joint energy. -/
theorem plan_score (q p m : Nat) (z : Plan) (h : q+1 ≤ p) (hp : p ≤ q+2) :
    2^(p+(q+1)+1) *
      score p (q+1) (tickets (left z) (m+1)) (tickets (right z) (m+1)) ^ 2 ≤
      energy (m+1) z ^ (p+(q+1)+1) := by
  have hx := tickets_le (left z) (m+1) (left z 0)
    (fun t _ => left_anti z 0 t (Nat.zero_le t))
  have hy := tickets_le (right z) (m+1) (right z 0)
    (fun t _ => right_anti z 0 t (Nat.zero_le t))
  have hxL := dot_first (left z) m
  have hyR := dot_first (right z) m
  have hL := sum_tickets (left z) (m+1)
  have hR := sum_tickets (right z) (m+1)
  rcases (show p = q+1 ∨ p = q+2 by omega) with rfl | rfl
  · exact score_even q _ _ _ _ _ _ hx hy hL hR hxL hyR
  · exact score_odd q _ _ _ _ _ _ hx hy hR hxL hyR

end HilbertQuarter.Prices
