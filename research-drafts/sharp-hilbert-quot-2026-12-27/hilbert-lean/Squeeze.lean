import Limits
import Lower

namespace HilbertQuarter.Squeeze
open Limits Lower

def A (m : Nat) := (fac (m+1))^(2*m)
def B (m : Nat) := (4*(fac m)^2)^(m+1)

/-- R is the r-th power of the target dimension multiplied by B. -/
def R (m e n : Nat) := A m * scale m e n

/-- Geometric hypotheses remain explicit. P and Q are arbitrary numerical
functions, to be instantiated with the punctual and unrestricted dimensions.
This is the uniform arithmetic implication, not a definition of those schemes. -/
theorem simultaneous (m : Nat) (hm : 2 ≤ m) (P Q : Nat → Nat → Nat)
    (inclusion : ∀ e n, P e n ≤ Q e n)
    (grassmannian : ∀ e n j, 0 < e → 1 ≤ j → midpoint m e j ≤ n →
      grass (e*layer m (j-1)) ≤ P e n)
    (geometry : uniform (fun k e n =>
      Nonempty (Certificate m (A m) (B m) k e n (Q e n)))) :
    uniform (fun k e n =>
      R m e n * k^(2*m*(m+1)) ≤
        B m * (P e n)^(m+1) * (k+1)^(2*m*(m+1)) ∧
      B m * (P e n)^(m+1) ≤ B m * (Q e n)^(m+1) ∧
      B m * (Q e n)^(m+1) * k^(m+1) ≤ R m e n * (k+1)^(m+1)) := by
  intro k hk
  obtain ⟨C,hC⟩ := uniform_lower m hm k
  obtain ⟨D,hD⟩ := uniform_upper m (A m) (B m) (by omega) Q geometry k hk
  refine ⟨C+D,?_⟩
  intro e n he hn
  rw [Nat.add_mul] at hn
  have lo := hC e n (P e n) he (by omega) (fun j => grassmannian e n j he)
  have hi := hD e n he (by omega)
  refine ⟨?_,Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (inclusion e n) _),?_⟩
  · unfold R A scale B
    rw [Nat.mul_pow (fac (m+1)) n, Nat.mul_pow (4*(fac m)^2)] at lo
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) lo
  · simp only [upper] at hi
    rw [Nat.mul_pow k] at hi
    unfold R
    apply Nat.le_trans _ (Nat.le_trans hi _)
    · exact Nat.le_of_eq (by ac_rfl)
    · exact Nat.le_of_eq (by ac_rfl)
end HilbertQuarter.Squeeze
