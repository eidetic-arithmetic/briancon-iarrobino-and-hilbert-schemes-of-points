import MeshCharge
import MeshScore

/-!
# From the finite mesh to the sharp two-plane coefficient

The occupied mesh points encode the copies with common multiplicity
(d). All expressions use the scale of the right-endpoint grid.
-/
noncomputable section
namespace HilbertQuarter.MeshOptimize
open Dual MeshCharge Finset
open scoped BigOperators

def rounding {I : Type*} (s : Finset I) (A B : I → ℕ) (T d : ℕ) : ℝ :=
  (d : ℝ) * (∑ i ∈ s, (min T (A i) + min T (B i))) / 2

def simplexArea (m : ℕ) (R : ℝ) : ℝ := R^m/(m.factorial : ℝ)

private theorem raw_score_square (d p q T : ℕ) (hm : 0 < p+q) (z : Plan) :
    ((d : ℝ)^(p+q) *
      (Prices.score p q (Prices.tickets (left z) T) (Prices.tickets (right z) T) : ℝ))^2 =
        (d : ℝ)^(p+q+1) * (MeshScore.scaled d p q T z)^2 := by
  rw [MeshScore.scaled,mul_pow,mul_pow,pow_right_comm (Real.sqrt _),Real.sq_sqrt (by positivity)]
  rw [← mul_assoc,← pow_add,← pow_mul,show (p+q+1)+(p+q-1) = (p+q)*2 by omega]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A minimizing assignment attains the sharp simplex budget up to the
single-copy rounding allowance. If it nearly attains that budget after
rounding, its occupied mesh has nearly the full area. -/
theorem assignment {p q N d T : ℕ} (D : Finset (Grid p (q+1) N))
    (a b : Grid p (q+1) N → ℕ) (s : Finset I) (A B : I → ℕ)
    (hp : q+1 ≤ p) (hq : p ≤ q+2) (hd : 0 < d) (hT : d ≤ T)
    (hA : ∀ i ∈ s, d ≤ A i) (hB : ∀ i ∈ s, d ≤ B i)
    (hmesh : ∀ f : ℕ → ℕ → ℕ, ∑ u ∈ D, f (a u) (b u) = d * ∑ i ∈ s, f (A i) (B i))
    {R : ℝ} (hR : 0 < R)
    (hvol : volume D a b d ≤ (↑(p+(q+1)) : ℝ) *
      (R^(p+(q+1)+1)/(↑(p+(q+1)+1).factorial : ℝ))) :
    ∃ side : I → Bool,
      let E : ℝ := (d : ℝ) * MeshAssignment.value T s A B side
      let C := Real.sqrt (E/2)
      let H := simplexArea (p+(q+1)) R
      E/2 ≤ H^2/4 + rounding s A B T d ∧
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
          (1-ε^2/(2*(↑(p+(q+1)+1) : ℝ)))*C*H + rounding s A B T d ≤ E →
          (1-ε)*2*E ≤ (D.card : ℝ)^2 := by
  obtain ⟨side,hside⟩ := MeshAssignment.minimize T s A B
  refine ⟨side,?_⟩
  let m := p+(q+1)
  let r := m+1
  let z := MeshAssignment.plan s A B side
  let E : ℝ := (d : ℝ) * energy T z
  let C := Real.sqrt (E/2)
  let H := simplexArea m R
  let err := rounding s A B T d
  change E/2 ≤ H^2/4 + err ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (1-ε^2/(2*(r : ℝ)))*C*H + err ≤ E → (1-ε)*2*E ≤ (D.card : ℝ)^2
  have hE : 0 ≤ E := by positivity
  have herr : 0 ≤ err := by unfold err rounding; positivity
  have hC : C^2 = E/2 := Real.sq_sqrt (by positivity)
  by_cases hzero : C = 0
  · have heq : E = 0 := by nlinarith only [hC,hzero]
    rw [heq]
    exact ⟨by simpa using add_nonneg (show 0 ≤ H^2/4 by positivity) herr,fun _ _ _ _ => by simp⟩
  have hCpos : 0 < C := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
  let k := C/R
  have hk : 0 < k := div_pos hCpos hR
  have hfac : 0 < (r.factorial : ℝ) := by positivity
  have hr : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hH : 0 < H := by unfold H simplexArea; positivity
  let S : ℝ := Prices.score p (q+1) (Prices.tickets (left z) T) (Prices.tickets (right z) T)
  let Q := (d : ℝ)^m * S
  let U := k^m * (r.factorial : ℝ)
  have hU : 0 < U := mul_pos (pow_pos hk _) hfac
  have hQ : 0 ≤ Q := by positivity
  obtain ⟨ht,hstab⟩ := MeshScore.plan s A B side hp hq hd hT hA hB
  have hQsq : Q^2 = (d : ℝ)^r * (MeshScore.scaled d p (q+1) T z)^2 :=
    raw_score_square d p (q+1) T (by omega) z
  have hCr : (C^r)^2 = (d : ℝ)^r * (((energy T z : ℝ)/2)^r) := by
    rw [pow_right_comm,hC]
    dsimp only [E]
    rw [show (d : ℝ) * energy T z / 2 =
      (d : ℝ) * (energy T z / 2) by ring,mul_pow]
  have hQle : Q ≤ C^r := by
    apply nonneg_le_nonneg_of_sq_le_sq (pow_nonneg hCpos.le _)
    rw [← pow_two,← pow_two,hQsq,hCr]
    exact mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg _) _)
  have hLinear : E ≤ oracle D a b T z + err := by
    have hpNat := MeshAssignment.support T s A B side hside
    have heNat : oracle D a b T z = ((d * ∑ i ∈ s, min (F T z (A i)) (G T z (B i)) : ℕ) : ℝ) := by
      unfold oracle
      rw [← Nat.cast_sum,hmesh (fun a b => min (F T z a) (G T z b))]
    rw [heNat]
    unfold err rounding E
    push_cast
    have hNat : 2*(energy T z : ℝ) ≤
        2*↑(∑ i ∈ s, min (F T z (A i)) (G T z (B i))) +
          ↑(∑ i ∈ s, (min T (A i) + min T (B i))) := by exact_mod_cast hpNat
    have hz := mul_le_mul_of_nonneg_left hNat (Nat.cast_nonneg (α := ℝ) d)
    push_cast at hz
    nlinarith only [hz]
  have hOracle := oracle_bound (T := T) D a b z hk hd
  have hFacEq : (r.factorial : ℝ) = (r : ℝ)*(m.factorial : ℝ) := by
    change (↑(m+1).factorial : ℝ) = (↑(m+1) : ℝ)*(m.factorial : ℝ)
    rw [Nat.factorial_succ,Nat.cast_mul]
  have hVol' : k * volume D a b d ≤ (m : ℝ)*(C*H/(r : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hvol hk.le).trans_eq ?_
    change k*((m : ℝ)*(R^r/(r.factorial : ℝ))) = _
    rw [hFacEq,show R^r = R^m*R from pow_succ R m]
    unfold k H simplexArea
    field_simp
  have hCharge : ((d : ℝ)/k)^m*S/(r.factorial : ℝ) = Q/U := by
    unfold Q U
    rw [div_pow]
    field_simp
  have hBase : C^r/U = C*H/(r : ℝ) := by
    rw [show C^r = C^m*C from pow_succ C m]
    unfold U k H simplexArea
    rw [hFacEq,div_pow]
    field_simp
  have hBound : E ≤ (m : ℝ)*(C*H/(r : ℝ)) + Q/U + err := by
    refine hLinear.trans (add_le_add (hOracle.trans ?_) (le_refl _))
    rw [← hCharge]
    exact add_le_add hVol' (le_refl _)
  have hBudget : E ≤ C*H+err := by
    have hy := div_le_div_of_nonneg_right hQle hU.le
    rw [hBase] at hy
    have hfrac : (m : ℝ)*(C*H/(r : ℝ)) + C*H/(r : ℝ) = C*H := by
      rw [show (r : ℝ) = (m : ℝ)+1 by exact_mod_cast (show r = m+1 from rfl)]
      have hr' : (m : ℝ)+1 ≠ 0 := by positivity
      field_simp
    nlinarith only [hBound,hy,hfrac]
  refine ⟨?_,?_⟩
  · nlinarith only [hBudget,hC,sq_nonneg (C-H/2)]
  · intro ε hε hε₁ hnear
    let b := 1-ε^2/2
    have hb : 0 ≤ b := by dsimp [b]; nlinarith
    have hm : (m : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (show m+1 = r by rfl)
    have hn : (1-ε^2/(2*(r : ℝ)))*C*H = ((m : ℝ)+b)*(C*H/(r : ℝ)) := by
      unfold b
      rw [← hm]
      have hne : (m : ℝ) + 1 ≠ 0 := by rw [hm]; exact hr.ne'
      field_simp
      ring
    have hBnum : b*C^r ≤ Q := by
      apply le_of_mul_le_mul_right _ (inv_pos.mpr hU)
      have hb' : b*(C*H/(r : ℝ)) ≤ Q/U := by
        rw [hn] at hnear
        nlinarith only [hnear,hBound]
      rw [← hBase,div_eq_mul_inv,← mul_assoc] at hb'
      exact hb'
    have hSQ : (1-ε^2)*(C^r)^2 ≤ Q^2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hb (pow_nonneg hCpos.le _)) hBnum 2
      rw [mul_pow] at hsq
      have hεb : 1-ε^2 ≤ b^2 := by dsimp [b]; nlinarith [sq_nonneg (ε^2)]
      exact (mul_le_mul_of_nonneg_right hεb (sq_nonneg _)).trans hsq
    rw [hQsq,hCr] at hSQ
    rw [mul_left_comm] at hSQ
    have hScale := hstab ε hε hε₁
      (le_of_mul_le_mul_left hSQ (pow_pos (by exact_mod_cast hd) _))
    have hcard : D.card = d * s.card := by simpa using hmesh (fun _ _ => 1)
    rw [hcard,Nat.cast_mul,mul_pow]
    unfold E
    have hh := mul_le_mul_of_nonneg_left hScale (Nat.cast_nonneg (α := ℝ) d)
    nlinarith only [hh]

end HilbertQuarter.MeshOptimize
