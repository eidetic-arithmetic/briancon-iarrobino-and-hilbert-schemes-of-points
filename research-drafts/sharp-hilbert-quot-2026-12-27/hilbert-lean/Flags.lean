import Std

/-!
Finite identities for the two-plane bound. All counts use natural numbers.
A Jordan type is an arbitrary list of block sizes. A column indexed by j
counts the blocks of length strictly greater than j, starting at j = 0.
No geometric dimension theorem is assumed by the identities below.
-/
namespace HilbertQuarter.Flags

/-- Finite sum at the first n column indices. -/
def total (n : Nat) (f : Nat → Nat) : Nat :=
  ((List.range n).map f).sum

@[simp] theorem total_zero (f : Nat → Nat) : total 0 f = 0 := by
  simp [total]

@[simp] theorem total_succ (n : Nat) (f : Nat → Nat) :
    total (n+1) f = total n f + f n := by
  simp [total, List.range_succ]

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp
  | succ n ih => simp only [total_succ, ih]; omega

@[simp] theorem total_nil (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n <;> simp_all

def hit (a j : Nat) := if j < a then 1 else 0

def col (P : List Nat) (j : Nat) := (P.map (fun a => hit a j)).sum

@[simp] theorem col_nil (j : Nat) : col [] j = 0 := rfl

@[simp] theorem col_cons (a j : Nat) (P : List Nat) :
    col (a :: P) j = hit a j + col P j := rfl

theorem hit_sum (n a : Nat) : total n (hit a) = min n a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_succ, ih]
    unfold hit
    split <;> omega

theorem col_sum (n : Nat) (P : List Nat) (h : P.sum ≤ n) :
    total n (col P) = P.sum := by
  induction P with
  | nil => exact total_nil n
  | cons a P ih =>
    rw [List.sum_cons] at h ⊢
    change total n (fun j => hit a j + col P j) = _
    rw [total_add, hit_sum, ih (by omega)]
    omega

/-- The number of coefficients in a homomorphism between cyclic blocks,
summed over all target blocks. -/
def row (a : Nat) (Q : List Nat) := (Q.map (fun b => min a b)).sum

/-- All ordered source and target block pairs. -/
def hom (P Q : List Nat) := (P.map (fun a => row a Q)).sum

theorem hit_product (a b n : Nat) (ha : a ≤ n) :
    total n (fun j => hit a j * hit b j) = min a b := by
  have he : (fun j => hit a j * hit b j) = hit (min a b) := by
    funext j
    unfold hit
    split <;> split <;> split <;> omega
  rw [he, hit_sum]
  omega

theorem row_eq (a n : Nat) (Q : List Nat) (ha : a ≤ n) :
    total n (fun j => hit a j * col Q j) = row a Q := by
  induction Q with
  | nil => simp [row]
  | cons b Q ih =>
    simp only [col_cons, Nat.mul_add, total_add, hit_product a b n ha, ih]
    rfl

theorem hom_eq (n : Nat) (P Q : List Nat) (h : P.sum ≤ n) :
    total n (fun j => col P j * col Q j) = hom P Q := by
  induction P with
  | nil => simp [hom]
  | cons a P ih =>
    rw [List.sum_cons] at h
    simp only [col_cons, Nat.add_mul, total_add, row_eq a n Q (by omega),
      ih (by omega)]
    rfl

/-- The binomial coefficient in the stable flag fiber. -/
def pairs (p : Nat) : Nat := p * (p - 1) / 2

theorem pairs_succ (p : Nat) : pairs (p+1) = pairs p + p := by
  unfold pairs
  cases p with
  | zero => decide
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by grind
    omega

theorem pairs_sq (p : Nat) : 2 * pairs p + p = p * p := by
  induction p with
  | zero => decide
  | succ n ih =>
    rw [pairs_succ]
    have h : (n+1)*(n+1) = n*n+2*n+1 := by grind
    omega

def flag (n : Nat) (P : List Nat) := total n (fun j => pairs (col P j))

/-- Contribution of each unordered pair of distinct blocks. -/
def intra : List Nat → Nat
  | [] => 0
  | a :: P => row a P + intra P

theorem pairs_hit (a j p : Nat) :
    pairs (hit a j + p) = hit a j * p + pairs p := by
  unfold hit
  split
  · rw [Nat.add_comm 1 p, pairs_succ]; simp [Nat.add_comm]
  · simp

theorem flag_eq (n : Nat) (P : List Nat) (h : P.sum ≤ n) :
    flag n P = intra P := by
  unfold flag
  induction P with
  | nil => simp [pairs, intra]
  | cons a P ih =>
    rw [List.sum_cons] at h
    simp only [col_cons, pairs_hit, total_add, row_eq a n P (by omega), ih (by omega)]
    rfl

def gap (p q : Nat) := (p-q)*(p-q) + (q-p)*(q-p)

theorem gap_eq_zero (p q : Nat) : gap p q = 0 ↔ p = q := by
  simp [gap, Nat.mul_eq_zero]
  omega

theorem local_balance (p q : Nat) :
    2 * (p*q) + gap p q = 2 * (pairs p + pairs q) + p + q := by
  have hg : 2 * (p*q) + gap p q = p*p + q*q := by
    unfold gap
    rcases Nat.le_total p q with h|h
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (by omega : p ≤ p + c)]
      grind
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (by omega : q ≤ q + c)]
      grind
  have hp := pairs_sq p
  have hq := pairs_sq q
  omega

def defect (n : Nat) (P Q : List Nat) :=
  total n (fun j => gap (col P j) (col Q j))

theorem sum_balance (n : Nat) (P Q : List Nat) :
    2 * total n (fun j => col P j * col Q j) + defect n P Q =
    2 * (flag n P + flag n Q) + total n (col P) + total n (col Q) := by
  unfold defect flag
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [total_succ]
    have h := local_balance (col P n) (col Q n)
    omega

/-- Double the gluing count, with the exact nonnegative imbalance remainder. -/
theorem gluing (n : Nat) (P Q : List Nat) (hp : P.sum ≤ n) (hq : Q.sum ≤ n) :
    2 * hom P Q + defect n P Q =
    2 * (intra P + intra Q) + P.sum + Q.sum := by
  have h := sum_balance n P Q
  rwa [hom_eq n P Q hp, flag_eq n P hp, flag_eq n Q hq, col_sum n P hp,
    col_sum n Q hq] at h


/-- A summand with orders (a,d), corresponding to height d on [0,a/d]. -/
structure Branch where
  a : Nat
  d : Nat
  pos : 0 < d

/-- Integral of the product of two branch tails. -/
def overlap (u v : Branch) := min (u.a * v.d) (v.a * u.d)

theorem overlap_comm (u v : Branch) : overlap u v = overlap v u := by
  unfold overlap
  omega

def rank (A : List Branch) := (A.map Branch.a).sum

def diagonal (A : List Branch) := (A.map (fun u => u.a * u.d)).sum

def crossing (u : Branch) (A : List Branch) := (A.map (overlap u)).sum

/-- Off-diagonal intersection contribution, counting each unordered pair once. -/
def delta : List Branch → Nat
  | [] => 0
  | u :: A => crossing u A + delta A

/-- The squared tail norm expanded as an ordered double sum. -/
def energy (A : List Branch) := (A.map (fun u => crossing u A)).sum

theorem diagonal_ge (A : List Branch) : rank A ≤ diagonal A := by
  unfold rank diagonal
  induction A with
  | nil => exact Nat.le_refl _
  | cons u A ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ u.pos) ih

theorem exchange (u : Branch) (A B : List Branch) :
    (A.map (fun v => crossing v (u :: B))).sum =
    crossing u A + (A.map (fun v => crossing v B)).sum := by
  induction A with
  | nil => simp [crossing]
  | cons v A ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have h : crossing v (u :: B) = overlap u v + crossing v B := by
      rw [overlap_comm u v]
      rfl
    have h' : crossing u (v :: A) = overlap u v + crossing u A := rfl
    rw [h, h']
    omega

theorem energy_eq (A : List Branch) :
    energy A = 2 * delta A + diagonal A := by
  induction A with
  | nil => rfl
  | cons u A ih =>
    have h : crossing u (u :: A) = u.a * u.d + crossing u A := by
      simp [crossing, overlap]
    have h' : energy (u :: A) = crossing u (u :: A) + crossing u A + energy A := by
      unfold energy
      rw [List.map_cons, List.sum_cons, exchange]
      omega
    have h'' : diagonal (u :: A) = u.a * u.d + diagonal A := rfl
    rw [h', h, h'', delta]
    omega

/-- The actual one-branch error budget from the lattice argument. -/
def error (A : List Branch) :=
  (A.map (fun u => if u.d = 1 then 0 else (u.a * u.d)^2 + u.a^2)).sum

/-- From one-plane dimension bounds with flags, the gluing dimension bound
and the ranks of the two Jordan types, deduce the two-plane bound. The
nonnegative remainder is retained. The input dimensions x,y,z are respectively
the two unflagged strata and their glued stratum. -/
theorem two_plane (A B : List Branch) (P Q : List Nat) (x y z : Nat)
    (hp : P.sum = rank A) (hq : Q.sum = rank B)
    (hx : x + intra P ≤ delta A + error A)
    (hy : y + intra Q ≤ delta B + error B)
    (hz : z ≤ x + y + hom P Q) :
    2 * z + defect (P.sum + Q.sum) P Q +
      (diagonal A - rank A) + (diagonal B - rank B) ≤
      energy A + energy B + 2 * (error A + error B) := by
  have g := gluing (P.sum + Q.sum) P Q (by omega) (by omega)
  have ha := diagonal_ge A
  have hb := diagonal_ge B
  rw [energy_eq, energy_eq]
  omega

theorem two_plane_bound (A B : List Branch) (P Q : List Nat) (x y z : Nat)
    (hp : P.sum = rank A) (hq : Q.sum = rank B)
    (hx : x + intra P ≤ delta A + error A)
    (hy : y + intra Q ≤ delta B + error B)
    (hz : z ≤ x + y + hom P Q) :
    2 * z ≤ energy A + energy B + 2 * (error A + error B) := by
  have h := two_plane A B P Q x y z hp hq hx hy hz
  omega


/-- Unit weights model transverse lines. -/
def unitBranch : Branch := ⟨1, 1, by decide⟩

theorem unit_energy (n : Nat) :
    energy (List.replicate n unitBranch) = n * n := by
  simp [energy, crossing, overlap, unitBranch, List.map_replicate, List.sum_replicate_nat]

theorem unit_error (n : Nat) :
    error (List.replicate n unitBranch) = 0 := by
  simp [error, unitBranch, List.map_replicate, List.sum_replicate_nat]

/-- Balanced line families give the exact integral floor at every size.
The upper bound is z ≤ floor((l+r)^2/4), including odd l+r. -/
theorem quarter (l r : Nat) (P Q : List Nat) (x y z : Nat)
    (hp : P.sum = l) (hq : Q.sum = r)
    (hlr : l ≤ r + 1) (hrl : r ≤ l + 1)
    (hx : x + intra P ≤ delta (List.replicate l unitBranch))
    (hy : y + intra Q ≤ delta (List.replicate r unitBranch))
    (hz : z ≤ x + y + hom P Q) :
    z ≤ (l + r) * (l + r) / 4 := by
  have hrank (n : Nat) : rank (List.replicate n unitBranch) = n := by
    simp [rank, unitBranch, List.map_replicate, List.sum_replicate_nat]
  have h := two_plane_bound (List.replicate l unitBranch) (List.replicate r unitBranch)
    P Q x y z (by rwa [hrank]) (by rwa [hrank]) (by simpa [unit_error] using hx)
    (by simpa [unit_error] using hy) hz
  simp only [unit_energy, unit_error] at h
  have hlow : 4 * (l * r) ≤ (l+r)*(l+r) := by
    rcases (show l = r ∨ l = r + 1 ∨ r = l + 1 by omega) with he|he|he
    · rw [he]; grind
    · rw [he]; grind
    · rw [he]; grind
  have hhigh : l*l + r*r ≤ 2*(l*r) + 1 := by
    rcases (show l = r ∨ l = r + 1 ∨ r = l + 1 by omega) with he|he|he
    · rw [he]; grind
    · rw [he]; grind
    · rw [he]; grind
  omega

end HilbertQuarter.Flags
