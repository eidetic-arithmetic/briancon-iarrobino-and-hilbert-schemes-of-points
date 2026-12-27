import Simplex
namespace HilbertQuarter.Simplex
open Prices Dual Lower

def cost (x l : Nat) (s : List Nat) := (s.map fun a => x*(l/a)).sum

def residual (x y B l : Nat) : List Nat → List Nat → Nat
| a::s,b::t => (B - (x*(l/a) + y*(l/b))) + residual x y B l s t
| _,_ => 0

theorem amortize (x y B l : Nat) (s t : List Nat) :
    B * min s.length t.length ≤ cost x l s + cost y l t + residual x y B l s t := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    cases t with
    | nil => simp
    | cons b t =>
      have h := ih t
      simp only [List.length_cons,show min (s.length+1) (t.length+1) = min s.length t.length + 1 by omega,Nat.mul_add,Nat.mul_one,residual]
      simp only [cost,List.map_cons,List.sum_cons] at *
      omega

theorem costs (x l : Nat) (f : Trace) (m : Nat) :
    cost x l (tickets f m) ≤ x*l*m := by
  induction m with
  | zero => simp [tickets,cost]
  | succ m ih =>
    have h : cost x l (List.replicate (f m) (f m)) ≤ x*l := by
      have eq (a n : Nat) : cost x l (List.replicate n a) = x*(l/a*n) := by
        induction n with
        | zero => simp [cost]
        | succ n hi =>
          rw [List.replicate_succ]
          change x*(l/a) + cost x l (List.replicate n a) = _
          rw [hi,Nat.mul_succ,Nat.mul_add,Nat.add_comm]
      rw [eq]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    rw [tickets,Nat.mul_succ]
    unfold cost at *
    rw [List.map_append,List.sum_append]
    exact Nat.add_le_add ih h

theorem residual_mono (x y B l : Nat) (s t : List Nat) (a b : Nat) :
    residual x y B l (s.take a) (t.take b) ≤ residual x y B l s t := by
  induction s generalizing t a b with
  | nil => simp [residual]
  | cons z s ih =>
    cases t with
    | nil => cases a <;> simp [residual]
    | cons w t =>
      cases a with
      | zero => simp [residual]
      | succ a =>
        cases b with
        | zero => simp [residual]
        | succ b =>
          simp only [List.take_succ_cons,residual]
          exact Nat.add_le_add_left (ih t a b) _

theorem local_charge (x y B l m a b : Nat) (z : Plan) :
    B * min (F m z a) (G m z b) ≤ x*l*a + y*l*b +
      residual x y B l (tickets (left z) m) (tickets (right z) m) := by
  let f := left z
  let g := right z
  have h := amortize x y B l (tickets f (min m a)) (tickets g (min m b))
  rw [length_tickets_cut,length_tickets_cut] at h
  apply Nat.le_trans h
  apply Nat.add_le_add
  · exact Nat.add_le_add
      (Nat.le_trans (costs _ _ _ _) (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)))
      (Nat.le_trans (costs _ _ _ _) (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)))
  · rw [← take_tickets_cut,← take_tickets_cut]
    exact residual_mono _ _ _ _ _ _ _ _

def line (f : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => f 1 + line (fun i => f (i+1)) n

def mesh (n : Nat) : List Bool → (Nat → Nat → Nat) → Nat
| [], f => f 0 0
| d::ds, f => line (fun i => mesh n ds (fun x y =>
    f (x + if d then i else 0) (y + if d then 0 else i))) n

theorem line_add (n : Nat) (f g : Nat → Nat) :
    line (fun i => f i + g i) n = line f n + line g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [line,line,line,ih]; omega

theorem mesh_add (n : Nat) (ds : List Bool) (f g : Nat → Nat → Nat) :
    mesh n ds (fun x y => f x y + g x y) = mesh n ds f + mesh n ds g := by
  induction ds generalizing f g with
  | nil => rfl
  | cons d ds ih =>
    rw [mesh,mesh,mesh,← line_add]
    congr 1
    funext i
    exact ih _ _

theorem line_axis (f : Nat → Nat) (w n B : Nat) :
    line (fun i => f (B-i*w)) n = axis f w n B := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    rw [line,axis,Nat.one_mul,← ih]
    congr 2
    funext i
    rw [Nat.succ_mul]
    congr 1; omega

theorem mesh_grid (n : Nat) (ds : List Bool) (u v B : Nat) :
    mesh n ds (fun x y => B - (x*u+y*v)) =
      grid n (ds.map fun d => if d then u else v) B := by
  induction ds generalizing B with
  | nil => simp [mesh,grid]
  | cons d ds ih =>
    rw [mesh,List.map_cons,grid,← line_axis]
    congr 1
    funext i
    rw [← ih]
    congr 1
    funext x y
    cases d <;> simp [Nat.add_mul] <;> omega

def groups (p q : Nat) := List.replicate p true ++ List.replicate q false

theorem mesh_residual (p q n B l : Nat) (s t : List Nat) :
    mesh n (groups p q) (fun x y => residual x y B l s t) = charge p q n B l s t := by
  have zero : mesh n (groups p q) (fun _ _ => 0) = 0 := by
    have h := mesh_add n (groups p q) (fun _ _ => 0) (fun _ _ => 0)
    simp only [Nat.add_zero] at h
    omega
  induction s generalizing t with
  | nil => exact zero
  | cons a s ih =>
    cases t with
    | nil => exact zero
    | cons b t =>
      simp only [residual,charge]
      rw [mesh_add,ih,mesh_grid]
      simp [groups]

theorem line_le (n : Nat) (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) :
    line f n ≤ line g n := by
  induction n generalizing f g with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [line,line]
    exact Nat.add_le_add (h _) (ih _ _ (fun i => h (i+1)))

theorem mesh_le (n : Nat) (ds : List Bool) (f g : Nat → Nat → Nat)
    (h : ∀ i j, f i j ≤ g i j) : mesh n ds f ≤ mesh n ds g := by
  induction ds generalizing f g with
  | nil => exact h _ _
  | cons d ds ih =>
    rw [mesh,mesh]
    apply line_le
    intro i
    exact ih _ _ (fun _ _ => h _ _)

/-- Finite volume-charge estimate. A and D are the two cutoff fields.
The charge is the positive excess over the weighted volume term. -/
theorem volume_charge (p q m n B l : Nat) (z : Plan) (h : q+1 ≤ p) (hp : p ≤ q+2)
    (hs : ∀ a ∈ tickets (left z) (m+1), a ∣ l)
    (ht : ∀ b ∈ tickets (right z) (m+1), b ∣ l)
    (A D : Nat → Nat → Nat) :
    2^(p+(q+1)+1) * (fac (p+(q+1)+1) * l^(p+(q+1)) *
      mesh n (groups p (q+1)) (fun x y =>
        B * min (F (m+1) z (A x y)) (G (m+1) z (D x y)) -
        (x*l*A x y + y*l*D x y)))^2 ≤
      (B^(p+(q+1)+1))^2 * energy (m+1) z ^ (p+(q+1)+1) := by
  apply Nat.le_trans _ (plan_charge p q m n B l z h hp hs ht)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  rw [← mesh_residual]
  apply mesh_le
  intro x y
  have step := local_charge x y B l (m+1) (A x y) (D x y) z
  omega
end HilbertQuarter.Simplex
