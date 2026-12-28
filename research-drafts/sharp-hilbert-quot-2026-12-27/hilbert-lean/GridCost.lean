import BoxGrid

/-!
# Uniform bill for testing an arbitrary number of positions

The fourth power avoids fractional exponents. The last statement compares
the twelfth power with the target scale for r = 3, the worst exponent.
-/
namespace HilbertQuarter.Box
open Echelon Plucker PowerGrid
variable {U : Type} [Fintype U] [DecidableEq U] {e n : ℕ}

private theorem sqSum (f : Fin e → ℕ) :
    (∑ i, f i)^2 ≤ e * ∑ i, f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) f

private theorem fourthSum (f : Fin e → ℕ) :
    (∑ i, f i)^4 ≤ e^3 * ∑ i, f i^4 := by
  calc
    _ = ((∑ i, f i)^2)^2 := by ring
    _ ≤ (e * ∑ i, f i^2)^2 := Nat.pow_le_pow_left (sqSum f) 2
    _ = e^2 * (∑ i, f i^2)^2 := mul_pow _ _ _
    _ ≤ e^2 * (e * ∑ i, (f i^2)^2) := Nat.mul_le_mul_left _ (sqSum _)
    _ = _ := by simp only [← pow_mul]; ring

theorem grid_card (D : ℕ) [NeZero D] (hD : Fintype.card U * 4 = D)
    (O : Finset (Idx U e n)) :
    (grid D O).card ^ 4 ≤ e^3 * (3^D * (e + O.card)) := by
  rw [← size_sum (grid D O)]
  apply (fourthSum _).trans
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ j, 3^D * (1+size O j) := by
      apply Finset.sum_le_sum
      intro j _
      apply (Nat.pow_le_pow_left (grid_size D O j) 4).trans
      rw [← pow_mul,hD]
      exact cost D _
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,size_sum]; simp

variable (D : ℕ) [NeZero D] (O : Finset (Idx U e n))

noncomputable def bill := (grid D O).card * (O.card * (2^D)^Fintype.card U)

def gridFactor (D r : ℕ) := 2 * 3^D * ((2^D)^r)^4

theorem bill_fourth (hD : Fintype.card U * 4 = D) (he : e ≤ O.card) :
    bill D O ^ 4 ≤ gridFactor D (Fintype.card U) * e^3 * O.card^5 := by
  rw [bill,mul_pow]
  calc
    _ ≤ e^3 * (3^D * (O.card+O.card)) * (O.card * (2^D)^Fintype.card U)^4 :=
      Nat.mul_le_mul_right _ ((grid_card D hD O).trans (by gcongr))
    _ = _ := by unfold gridFactor; ring

theorem bill_small (hD : Fintype.card U * 4 = D) (k : ℕ) (he : e ≤ O.card)
    (hn : k^12 * gridFactor D (Fintype.card U)^3 * e ≤ O.card) :
    (k * bill D O)^12 ≤ e^8 * O.card^16 := by
  calc
    _ = k^12 * (bill D O ^ 4)^3 := by ring
    _ ≤ k^12 * (gridFactor D (Fintype.card U) * e^3 * O.card^5)^3 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bill_fourth D O hD he) _)
    _ = (k^12 * gridFactor D (Fintype.card U)^3 * e) * (e^8 * O.card^15) := by ring
    _ ≤ O.card * (e^8 * O.card^15) := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

variable {K F J : Type} [Field K] [Field F] [Algebra K F] [Fintype J] [DecidableEq J]
    {w : U → ℕ} {c : Fin e → ℕ} {p : J → Idx U e n} {X : Matrix (Idx U e n) J F}

theorem tested (K : Type) [Field K] [Algebra K F]
    (ha : Function.Injective (weight (n := n) w c))
    (h : Ordered (weight w c) p X) (hw : Kept (nil F U e n) (space X)) {d : Cardinal}
    (hb : Invariant.Bound (Band.cut (band (standard p) (grid D (standard p))) (nil K U e n)) d) :
    Plucker.cost K (space X) ≤ ↑(bill D (standard p)) + d := by
  apply (sparse K ha h hw _ hb).trans
  gcongr
  have hm := outer_card D (down ha h hw)
  have hp : (standard p).card ≤ (standard p).card * (2^D)^Fintype.card U :=
    Nat.le_mul_of_pos_right _ (by positivity)
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hm)).trans
  rw [← Nat.add_mul,high,low,Finset.card_sdiff_add_card_inter]
  exact le_rfl

end HilbertQuarter.Box
