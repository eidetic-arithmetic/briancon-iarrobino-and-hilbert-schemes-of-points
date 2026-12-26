import HilbertProfile.Accounting
import HilbertProfile.Restrictions

/-!
# The aggregated tangent bound (Paper 32, Proposition 3.1)

This estimate applies to any monomial staircase. Strong stability
will first enter the dimension estimate through the shadow bound.
-/

noncomputable section

namespace HilbertMax

open Finset Module

variable {m N : ℕ} {D : Finset (Exp (m+2))}

theorem restricted_bound (K : Type*) [Field K] (hl : IsLowerSet (↑D : Set (Exp (m+2))))
    (hN : ∀ a, heightAt D a ≤ N) (a b : Exp m) :
    finrank K (restricted K hl a b) +
      ((simplex 2 (heightAt D a - heightAt D b)).card +
       (simplex 2 (heightAt D b - priorOrder D N a)).card) ≤
      (planeSlice D a).card + (planeSlice D b).card := by
  rw [← add_assoc]
  exact two_corrections (planeSlice_lower hl a) (planeSlice_lower hl b) K _ _
    (fun h => prior_witness hl (h.trans_le (hN b)))

theorem double_slice_total (hl : IsLowerSet (↑D : Set (Exp (m+2)))) :
    (∑ a ∈ enlarged (baseSet D), ∑ b ∈ baseSet D,
      ((planeSlice D a).card + (planeSlice D b).card)) = envelope D 1 * D.card := by
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,slice_card_sum,
    slice_total (base_enlarged hl),envelope,level_one hl,add_mul]

theorem aggregate_bound (K : Type*) [Field K] (hl : IsLowerSet (↑D : Set (Exp (m+2))))
    (hN : ∀ a, heightAt D a ≤ N) :
    finrank K (arrows K D) ≤ envelope D 1 * (D.card - weightMass D N) +
      ∑ t ∈ Icc 1 N, envelope D t * levelTail D N t := by
  have hh := sum_le_sum (s := enlarged (baseSet D)) (fun a _ =>
    sum_le_sum (s := baseSet D) (fun b _ => restricted_bound K hl hN a b))
  have hp := predecessor_bound K hl
  have hc := corrections_total hl hN
  simp only [sum_add_distrib] at hh hc
  have he := double_slice_total hl
  simp only [sum_add_distrib] at he
  rw [he] at hh
  rw [Nat.mul_sub]
  omega

end HilbertMax
