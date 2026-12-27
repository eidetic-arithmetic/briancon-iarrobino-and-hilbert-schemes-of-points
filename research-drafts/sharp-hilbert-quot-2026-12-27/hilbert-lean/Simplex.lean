import Prices
import Frames
import Lower
namespace HilbertQuarter.Simplex
open Lower

/-- Right endpoints, so the discrete simplex charge has no boundary error. -/
def axis (g : Nat → Nat) (w : Nat) : Nat → Nat → Nat
| 0, _ => 0
| n+1, B => g (B-w) + axis g w n (B-w)

def grid (n : Nat) : List Nat → Nat → Nat
| [], B => B
| w::ws, B => axis (grid n ws) w n B

theorem strip (g : Nat → Nat) (w m C : Nat) (hm : 0 < m)
    (h : ∀ b, C * g b ≤ b^m) (n B : Nat) :
    (m+1)*w*C * axis g w n B ≤ B^(m+1) := by
  induction n generalizing B with
  | zero => simp [axis]
  | succ n ih =>
    rw [axis,Nat.mul_add]
    have step : (m+1)*w*(B-w)^m + (B-w)^(m+1) ≤ B^(m+1) := by
      by_cases hw : w ≤ B
      · have hy := Frames.young B (B-w) m
        have eq : B = w + (B-w) := by omega
        rw [show (m+1)*B*(B-w)^m =
            (m+1)*w*(B-w)^m+(m+1)*(B-w)^(m+1) by
          rw [Nat.pow_succ]; grind] at hy
        rw [Nat.succ_mul m ((B-w)^(m+1))] at hy
        omega
      · simp [Nat.sub_eq_zero_of_le (by omega : B ≤ w),Nat.zero_pow hm]
    rw [Nat.mul_assoc ((m+1)*w)]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (ih _)) step

theorem simplex (ws : List Nat) (n B : Nat) :
    fac (ws.length+1) * ws.prod * grid n ws B ≤ B^(ws.length+1) := by
  induction ws generalizing B with
  | nil => simp [grid,fac]
  | cons w ws ih =>
    rw [List.length_cons,List.prod_cons,grid,show fac (ws.length+1+1) = (ws.length+1+1)*fac (ws.length+1) from rfl]
    have s := strip (grid n ws) w (ws.length+1) _ (by omega) ih n B
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) s

theorem copies (a p : Nat) : (List.replicate p a).prod = a^p := by
  induction p with
  | zero => simp
  | succ p ih => rw [List.replicate_succ,List.prod_cons,ih,Nat.pow_succ,Nat.mul_comm]

theorem ticket (p q n B a b x y l : Nat) (hx : x*a = l) (hy : y*b = l) :
    fac (p+q+1) * l^(p+q) *
      grid n (List.replicate p x ++ List.replicate q y) B ≤ B^(p+q+1) * (a^p * b^q) := by
  have h := simplex (List.replicate p x ++ List.replicate q y) n B
  simp only [List.length_append,List.length_replicate,List.prod_append,copies] at h
  have e : l^(p+q) = (x^p*y^q)*(a^p*b^q) := by
    rw [Nat.pow_add,← hx,show (x*a)^q = (y*b)^q by rw [hx,hy],Nat.mul_pow,Nat.mul_pow]
    ac_rfl
  rw [e]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ h)

open Prices Dual
def charge (p q n B l : Nat) : List Nat → List Nat → Nat
| a::as,b::bs => grid n (List.replicate p (l/a) ++ List.replicate q (l/b)) B +
    charge p q n B l as bs
| _,_ => 0

theorem sum_charge (p q n B l : Nat) (s t : List Nat)
    (hs : ∀ a ∈ s, a ∣ l) (ht : ∀ b ∈ t, b ∣ l) :
    fac (p+q+1) * l^(p+q) * charge p q n B l s t ≤ B^(p+q+1) * score p q s t := by
  induction s generalizing t with
  | nil => simp [charge]
  | cons a s ih =>
    cases t with
    | nil => simp [charge]
    | cons b t =>
      rw [charge,score,Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add (ticket _ _ _ _ _ _ _ _ _
        (Nat.div_mul_cancel (hs a (by simp))) (Nat.div_mul_cancel (ht b (by simp))))
        (ih t (fun c hc => hs c (by simp [hc])) (fun c hc => ht c (by simp [hc])))

theorem plan_charge (p q m n B l : Nat) (z : Plan) (h : q+1 ≤ p) (hp : p ≤ q+2)
    (hs : ∀ a ∈ tickets (left z) (m+1), a ∣ l)
    (ht : ∀ b ∈ tickets (right z) (m+1), b ∣ l) :
    2^(p+(q+1)+1) * (fac (p+(q+1)+1) * l^(p+(q+1)) *
      charge p (q+1) n B l (tickets (left z) (m+1)) (tickets (right z) (m+1)))^2 ≤
      (B^(p+(q+1)+1))^2 * energy (m+1) z ^ (p+(q+1)+1) := by
  have s := Nat.pow_le_pow_left (sum_charge p (q+1) n B l _ _ hs ht) 2
  rw [Nat.mul_pow (B^(p+(q+1)+1))] at s
  apply Nat.le_trans (Nat.mul_le_mul_left _ s)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (plan_score q p m z h hp)
end HilbertQuarter.Simplex
