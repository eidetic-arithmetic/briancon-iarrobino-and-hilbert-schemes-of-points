import Commuting
import Squeeze

namespace HilbertQuarter.ChartDimension
open MatrixChart Squeeze Limits Dimension Transfer Lower

variable {K : Type} [Lean.Grind.Field K]

def dimension (K : Type) [Lean.Grind.Field K] (m e n : Nat) (p : Bool) (d : Nat) :=
  hasChain K m e n d p ∧ ∀ j, hasChain K m e n j p → j ≤ d

theorem inclusion {m e n d} (h : hasChain K m e n d true) :
    hasChain K m e n d false := by
  obtain ⟨L,hs,hl,hu,hf,hc⟩ := h
  exact ⟨L,hs,hl,hu,hf,enlarge (fun _ h => ⟨h.1,h.2.1,by simp⟩) hc⟩

theorem max_exists (P : Nat → Prop) (bound : Nat) (x : Nat) (hx : P x)
    (ub : ∀ j, P j → j ≤ bound) : ∃ d, P d ∧ ∀ j, P j → j ≤ d := by
  classical
  suffices ∀ t i, P i → bound ≤ i+t → ∃ d, P d ∧ ∀ j, P j → j ≤ d from
    this bound x hx (by omega)
  intro t
  induction t with
  | zero =>
    intro i hi h
    exact ⟨i,hi,fun j hj => Nat.le_trans (ub j hj) (by omega)⟩
  | succ t ih =>
    intro i hi h
    by_cases ex : ∃ j, P j ∧ i < j
    · obtain ⟨j,hj,hij⟩ := ex
      exact ih j hj (by omega)
    exact ⟨i,hi,fun j hj => Nat.le_of_not_gt (fun lt => ex ⟨j,hj,lt⟩)⟩

/-- Outstanding geometric estimate, quantified on the actual commuting
matrix equations. No abstract dimension function is passed to this predicate. -/
def upperInput (K : Type) [Lean.Grind.Field K] (m : Nat) :=
  uniform (fun k e n => ∀ j, hasChain K m e n j false →
    Nonempty (Certificate m (A m) (B m) k e n j))

theorem both (u : Nat → K) (hu : Function.Injective u) (m : Nat) (hm : 2 ≤ m)
    (geom : upperInput K m) :
    uniform (fun k e n => ∃ a b,
      dimension K m e n true a ∧ dimension K m e n false b ∧ a ≤ b ∧
      R m e n * k^(2*m*(m+1)) ≤ B m * a^(m+1) * (k+1)^(2*m*(m+1)) ∧
      B m * b^(m+1) * k^(m+1) ≤ R m e n * (k+1)^(m+1)) := by
  intro k hk
  obtain ⟨C,hC⟩ := MatrixChart.uniform_lower u hu m hm k
  obtain ⟨D,hD⟩ := geom k hk
  refine ⟨C+D,?_⟩
  intro e n he hn
  rw [Nat.add_mul] at hn
  obtain ⟨d,hp,hq,lo⟩ := hC e n he (by omega)
  have est (j) (h : hasChain K m e n j false) :
      B m * j^(m+1) * k^(m+1) ≤ R m e n * (k+1)^(m+1) := by
    obtain ⟨c⟩ := hD e n he (by omega) j h
    have hi := from_certificate (by omega) c
    unfold upper at hi
    rw [Nat.mul_pow k] at hi
    unfold R
    apply Nat.le_trans _ (Nat.le_trans hi _)
    · exact Nat.le_of_eq (by ac_rfl)
    · exact Nat.le_of_eq (by ac_rfl)
  have bound (j) (h : hasChain K m e n j false) : j ≤ R m e n * (k+1)^(m+1) := by
    have pos : 0 < B m := Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by
      have h : fac m * layer m 0 = rising 1 m := count m 0
      have a : 0 < rising 1 m := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (bounds 1 m).1
      by_cases z : fac m = 0
      · rw [z,Nat.zero_mul] at h; omega
      omega)))
    have t := Nat.mul_le_mul (Nat.mul_le_mul pos (Nat.le_self_pow (n := m+1) (by omega) j))
      (Nat.pow_pos (n := m+1) hk)
    exact Nat.le_trans (by simpa using t) (est j h)
  obtain ⟨a,ha,hA⟩ := max_exists _ _ d hp (fun j h => bound j (inclusion h))
  obtain ⟨b,hb,hB⟩ := max_exists _ _ d hq bound
  refine ⟨a,b,⟨ha,hA⟩,⟨hb,hB⟩,hB a (inclusion ha),?_,est b hb⟩
  have inc := Nat.pow_le_pow_left (hA d hp) (m+1)
  unfold R A scale B
  rw [Nat.mul_pow (fac (m+1)) n,Nat.mul_pow (4*(fac m)^2)] at lo
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ inc))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) lo
end HilbertQuarter.ChartDimension
