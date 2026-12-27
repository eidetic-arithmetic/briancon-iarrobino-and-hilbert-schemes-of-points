import Std
namespace HilbertQuarter.Dual
structure Atom where
  a : Nat
  b : Nat
  x : Nat
  y : Nat
abbrev Plan := List Atom
abbrev Trace := Nat → Nat
def cut (a t : Nat) := if t < a then 1 else 0
def left : Plan → Trace
  | [], _ => 0
  | z::l, t => z.x * cut z.a t + left l t
def right : Plan → Trace
  | [], _ => 0
  | z::l, t => z.y * cut z.b t + right l t
def dot : Nat → Trace → Trace → Nat
  | 0, _, _ => 0
  | m+1, f, g => dot m f g + f m * g m
def pair (m : Nat) (p q : Plan) := dot m (left p) (left q) + dot m (right p) (right q)
def energy (m : Nat) (p : Plan) := pair m p p
def F (m : Nat) (p : Plan) (a : Nat) := dot m (left p) (cut a)
def G (m : Nat) (p : Plan) (b : Nat) := dot m (right p) (cut b)
def price (m : Nat) (p : Plan) : Plan → Nat
  | [] => 0
  | z::l => (z.x + z.y) * min (F m p z.a) (G m p z.b) + price m p l
def pick (m : Nat) (p : Plan) (z : Atom) : Atom :=
  if F m p z.a ≤ G m p z.b then ⟨z.a,z.b,z.x+z.y,0⟩
  else ⟨z.a,z.b,0,z.x+z.y⟩
def best (m : Nat) (p : Plan) : Plan := p.map (pick m p)

inductive Refines (k : Nat) : Plan → Plan → Prop where
  | nil : Refines k [] []
  | cons {z w : Atom} {p q : Plan} (ha : w.a = z.a) (hb : w.b = z.b)
      (mass : w.x + w.y = k*(z.x+z.y)) (tail : Refines k p q) :
      Refines k (z::p) (w::q)

def optimal (m : Nat) (p : Plan) :=
  ∀ k q, 0 < k → Refines k p q → k^2 * energy m p ≤ energy m q

theorem reflexive (p : Plan) : Refines 1 p p := by
  induction p with
  | nil => exact .nil
  | cons z p ih => exact .cons rfl rfl (by simp) ih

theorem same (m : Nat) (p l : Plan) : Refines 1 l (l.map (pick m p)) := by
  induction l with
  | nil => exact .nil
  | cons z l ih =>
    rw [List.map_cons]
    unfold pick
    split <;> exact .cons rfl rfl (by simp) ih

theorem dot_nil (m : Nat) (f : Trace) : dot m f (fun _ => 0) = 0 := by
  induction m <;> simp_all [dot]

theorem dot_lin (m : Nat) (f u v : Trace) (x : Nat) :
    dot m f (fun t => x * u t + v t) = x * dot m f u + dot m f v := by
  induction m with
  | zero => simp [dot]
  | succ m ih => simp only [dot,ih]; grind

theorem pair_cons (m : Nat) (p q : Plan) (z : Atom) :
    pair m p (z::q) = z.x * F m p z.a + z.y * G m p z.b + pair m p q := by
  have hl : left (z::q) = fun t => z.x * cut z.a t + left q t := by funext t; rfl
  have hr : right (z::q) = fun t => z.y * cut z.b t + right q t := by funext t; rfl
  unfold pair F G
  rw [hl,hr,dot_lin,dot_lin]
  omega

theorem pair_nil (m : Nat) (p : Plan) : pair m p [] = 0 := by
  change dot m (left p) (fun _ => 0) + dot m (right p) (fun _ => 0) = 0
  simp [dot_nil]

theorem least (m k : Nat) (p l q : Plan) (h : Refines k l q) :
    k * price m p l ≤ pair m p q := by
  induction h with
  | nil => simp [price,pair_nil]
  | @cons z w l q ha hb mass _ ih =>
    rw [price,pair_cons,ha,hb,Nat.mul_add,← Nat.mul_assoc,← mass,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
      (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))) ih

theorem attain (m : Nat) (p l : Plan) :
    pair m p (l.map (pick m p)) = price m p l := by
  induction l with
  | nil => simp [price,pair_nil]
  | cons z l ih =>
    rw [List.map_cons,pair_cons,ih,price]
    unfold pick
    split
    next h => simp [Nat.min_eq_left h]
    next h => simp [Nat.min_eq_right (Nat.le_of_not_ge h)]

theorem twice (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

theorem dot_square (m k : Nat) (f g : Trace) :
    2*k*dot m f g ≤ k^2*dot m f f + dot m g g := by
  induction m with
  | zero => simp [dot]
  | succ m ih =>
    have ht := twice (k*f m) (g m)
    simp only [dot]
    grind

theorem weak (m k : Nat) (p q : Plan) (h : Refines k p q) :
    2*k^2*price m p p ≤ k^2*energy m p + energy m q := by
  have a := dot_square m k (left p) (left q)
  have b := dot_square m k (right p) (right q)
  have c := Nat.mul_le_mul_left (2*k) (least m k p p q h)
  unfold energy pair at *
  grind

def mix (n : Nat) : Plan → Plan → Plan
  | z::p,w::q => ⟨z.a,z.b,n*z.x+w.x,n*z.y+w.y⟩ :: mix n p q
  | _,_ => []

theorem refine_mix (n : Nat) {p q : Plan} (h : Refines 1 p q) :
    Refines (n+1) p (mix n p q) := by
  induction h with
  | nil => exact .nil
  | @cons z w l q ha hb mass _ ih =>
    rw [mix]
    exact .cons rfl rfl (by simp only; grind) ih

theorem mix_tails (n : Nat) {p q : Plan} (h : Refines 1 p q) :
    left (mix n p q) = (fun t => n*left p t + left q t) ∧
    right (mix n p q) = (fun t => n*right p t + right q t) := by
  induction h with
  | nil => constructor <;> funext t <;> simp [mix,left,right]
  | @cons z w l q ha hb mass _ ih =>
    constructor
    · funext t
      rw [mix,left,ih.1,left,left,ha]
      grind
    · funext t
      rw [mix,right,ih.2,right,right,hb]
      grind

theorem dot_mix (m n : Nat) (f g : Trace) :
    dot m (fun t => n*f t+g t) (fun t => n*f t+g t) =
       n^2*dot m f f + 2*n*dot m f g + dot m g g := by
  induction m with
  | zero => simp [dot]
  | succ m ih => simp only [dot,ih]; grind

theorem expansion (m n : Nat) {p q : Plan} (h : Refines 1 p q) :
    energy m (mix n p q) = n^2*energy m p + 2*n*pair m p q + energy m q := by
  obtain ⟨hl,hr⟩ := mix_tails n h
  unfold energy pair
  rw [hl,hr,dot_mix,dot_mix]
  grind

theorem improve (m n : Nat) (p : Plan)
    (gap : 2*n*price m p p + energy m (best m p) < (2*n+1)*energy m p) :
    energy m (mix n p (best m p)) < (n+1)^2 * energy m p := by
  have hs : Refines 1 p (best m p) := same m p p
  rw [expansion m n hs]
  have a : pair m p (best m p) = price m p p := attain m p p
  rw [a]
  grind

/-- Exact finite analogue of the supporting functional formula.
Necessity is proved by one explicit rational perturbation. Sufficiency
holds against all denominators by weak duality. -/
theorem duality (m : Nat) (p : Plan) : optimal m p ↔ energy m p = price m p p := by
  constructor
  · intro h
    have lo : price m p p ≤ energy m p := by
      simpa [energy] using least m 1 p p p (reflexive p)
    by_cases he : energy m p = price m p p
    · exact he
    let n := energy m (best m p) + 1
    have ha := Nat.mul_le_mul_left (2*n)
      (show price m p p + 1 ≤ energy m p by omega)
    have gap : 2*n*price m p p + energy m (best m p) < (2*n+1)*energy m p := by
      rw [Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_add,Nat.mul_one] at ha
      unfold n at *
      omega
    exact False.elim (Nat.not_lt_of_ge (h _ _ (by omega) (refine_mix n (same m p p)))
      (improve m n p gap))
  · intro he k q _ h
    have a := weak m k p q h
    rw [← he] at a
    grind

def mass : Plan → Nat
  | [] => 0
  | z::p => z.x+z.y+mass p

theorem refine_trans {p q r : Plan} {k l : Nat} (h : Refines k p q)
    (g : Refines l q r) : Refines (l*k) p r := by
  induction h generalizing r with
  | nil => cases g; exact .nil
  | cons ha hb ht _ ih =>
    cases g with
    | cons ga gb gt gs =>
      exact .cons (ga.trans ha) (gb.trans hb) (by rw [gt,ht,Nat.mul_assoc]) (ih gs)

theorem equal_mass {p q : Plan} {k : Nat} (h : Refines k p q) :
    mass q = k*mass p := by
  induction h with
  | nil => simp [mass]
  | cons _ _ ht _ ih => rw [mass,mass,ht,ih,← Nat.mul_add]

theorem tails_le (p : Plan) (t : Nat) : left p t + right p t ≤ mass p := by
  induction p with
  | nil => simp [left,right,mass]
  | cons z p ih =>
    rw [left,right,mass]
    unfold cut
    split <;> split <;> simp <;> omega

theorem bound (p : Plan) (m : Nat) : energy m p ≤ m*(mass p)^2 := by
  unfold energy pair
  induction m with
  | zero => simp [dot]
  | succ m ih =>
    have h := Nat.pow_le_pow_left (tails_le p m) 2
    simp only [dot]
    grind

/-- If the linear oracle has the squared upper bound C/D and the current
normalized energy exceeds (C+1)/D, a step of relative size 1/(n+1)
improves the normalized objective by at least 1/(D*(n+1)^2). -/
theorem descent (m D C k n : Nat) (p : Plan)
    (dual : 2*D*price m p p ≤ D*energy m p + k^2*C)
    (fail : k^2*(C+1) < D*energy m p)
    (cap : D*energy m (best m p) ≤ k^2*n) :
    D * energy m (mix n p (best m p)) + k^2 ≤ (n+1)^2*D*energy m p := by
  have hs : Refines 1 p (best m p) := same m p p
  rw [expansion m n hs, show pair m p (best m p) = price m p p from attain m p p]
  have a := Nat.mul_le_mul_left n dual
  have b := Nat.mul_le_mul_left n (Nat.le_of_lt fail)
  rw [Nat.mul_add] at fail
  grind

/-- Finite approximation from a uniform linear-oracle bound. C and D need
not be coprime. The conclusion has additive error 1/D in squared norm.
There is no assumed exact minimizer, compactness or separation theorem. -/
theorem approximate (m D C : Nat) (base : Plan)
    (dual : ∀ k p, 0 < k → Refines k base p →
      2*D*price m p p ≤ D*energy m p + k^2*C) :
    ∃ k p, 0 < k ∧ Refines k base p ∧ D*energy m p ≤ k^2*(C+1) := by
  let n := D*(m*(mass base)^2)
  let B := (n+1)^2*D*energy m base
  by_cases win : ∃ k p, 0 < k ∧ Refines k base p ∧ D*energy m p ≤ k^2*(C+1)
  · exact win
  have iter (s : Nat) : ∃ k p, 0 < k ∧ Refines k base p ∧
      (n+1)^2*D*energy m p + s*k^2 ≤ k^2*B := by
    induction s with
    | zero => exact ⟨1,base,by decide,reflexive base,by simp [B]⟩
    | succ s ih =>
      obtain ⟨k,p,hk,hp,hs⟩ := ih
      have fail : k^2*(C+1) < D*energy m p := Nat.lt_of_not_ge
        (fun h => win ⟨k,p,hk,hp,h⟩)
      have hb : Refines 1 p (best m p) := same m p p
      have cap : D*energy m (best m p) ≤ k^2*n := by
        apply Nat.le_trans (Nat.mul_le_mul_left D (bound (best m p) m))
        rw [equal_mass hb,Nat.one_mul,equal_mass hp]
        unfold n
        grind
      have hd := descent m D C k n p (dual k p hk hp) fail cap
      refine ⟨(n+1)*k,mix n p (best m p),Nat.mul_pos (by omega) hk,
        refine_trans hp (refine_mix n hb),?_⟩
      have h := Nat.mul_le_mul_left ((n+1)^2) (Nat.le_trans
        (Nat.add_le_add_left hd (s*k^2))
        (show s*k^2+(n+1)^2*D*energy m p ≤ k^2*B by omega))
      rw [Nat.mul_pow]
      grind
  obtain ⟨k,p,hk,_,hs⟩ := iter (B+1)
  have h : 0 < k^2 := Nat.pow_pos hk
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_comm B] at hs
  omega
end HilbertQuarter.Dual
