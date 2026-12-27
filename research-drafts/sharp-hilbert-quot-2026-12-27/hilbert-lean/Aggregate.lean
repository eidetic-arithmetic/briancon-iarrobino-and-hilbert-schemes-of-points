import Frames
import Support

/-! Finite composition of the scalar position bound, the squaring step,
and support concentration. Costs, lengths and additive errors are integers.
The scale factors d,w allow rational upper bounds after clearing denominators. -/
namespace HilbertQuarter.Aggregate
open Frames
structure Point where
  positions : List (Nat × Nat)
  dim : Nat
  overhead : Nat

def v (P : Point) := Frames.mass P.positions
def y (P : Point) := P.dim - P.overhead
def pair (P : Point) := (v P, y P)
def valid (P : Point) (e w m d : Nat) : Prop :=
  0 < v P ∧ P.positions.length = e ∧
  (∀ z ∈ P.positions, z.2^(m+1) ≤ w*z.1^m) ∧
  d * y P ≤ (cost P.positions)^2

theorem local_bound {P : Point} {e w m d : Nat} (h : valid P e w m d) :
    (d*y P)^(m+1) ≤ (e*w)^2*(v P)^(2*m) := by
  have a := Frames.aggregate P.positions w m h.2.2.1
  rw [h.2.1] at a
  apply Nat.le_trans (Nat.pow_le_pow_left h.2.2.2 (m+1))
  rw [← Nat.pow_mul,Nat.mul_comm 2 (m+1),Nat.pow_mul]
  have b := Nat.pow_le_pow_left a 2
  rw [Nat.mul_pow, ← Nat.pow_mul (Frames.mass P.positions), Nat.mul_comm m 2] at b
  exact b

theorem global_bound (L : List Point) (e w m d gap : Nat)
    (hm : 1 ≤ m) (ok : ∀ P ∈ L, valid P e w m d)
    (small : ∀ P ∈ L, v P + gap ≤ (L.map v).sum) :
    (d*(L.map y).sum)^(m+1) ≤
      (e*w)^2*((L.map v).sum-gap)^(m-1)*(L.map v).sum^(m+1) := by
  by_cases hempty : L = []
  · subst L; simp
  let S := L.map pair
  have hs : S ≠ [] := by simp [S,hempty]
  have pos : ∀ p ∈ S, 0 < p.1 := by
    intro p hp
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
    exact (ok P hP).1
  obtain ⟨u,z,hmem,hmax⟩ := Support.pivot S hs pos
  have hu : 0 < u := pos (u,z) hmem
  have hh := Support.cross_sum S u z hmax
  have hz : Support.mass S = (L.map y).sum := by simp [Support.mass,S,pair,Function.comp_def]
  have hv : Support.volume S = (L.map v).sum := by simp [Support.volume,S,pair,Function.comp_def]
  rw [hz,hv] at hh
  obtain ⟨P,hP,eq⟩ := List.mem_map.mp hmem
  have h1 := local_bound (ok P hP)
  have h2 := small P hP
  obtain ⟨ev,ey⟩ := Prod.mk.inj eq
  change v P = u at ev
  change y P = z at ey
  rw [ev,ey] at h1
  rw [ev] at h2
  have h3 := Nat.mul_le_mul_left d hh
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at h3
  have h4 := Nat.pow_le_pow_left h3 (m+1)
  rw [Nat.mul_pow, Nat.mul_pow (d*z)] at h4
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m+1) hu)
  apply Nat.le_trans h4
  have h5 := Nat.pow_le_pow_left (show u ≤ (L.map v).sum-gap by omega) (m-1)
  rw [show 2*m = (m-1)+(m+1) by omega, Nat.pow_add u (m-1) (m+1)] at h1
  have h6 := Nat.mul_le_mul_right (u^(m+1)) h5
  have h7 := Nat.le_trans h1 (Nat.mul_le_mul_left ((e*w)^2) h6)
  apply Nat.le_trans (Nat.mul_le_mul_right ((L.map v).sum^(m+1)) h7)
  exact Nat.le_of_eq (by ac_rfl)
end HilbertQuarter.Aggregate
