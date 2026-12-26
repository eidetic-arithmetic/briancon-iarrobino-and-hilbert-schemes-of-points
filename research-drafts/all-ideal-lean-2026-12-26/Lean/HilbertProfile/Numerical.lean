import HilbertProfile.Aggregate
import HilbertProfile.Shadow

/-!
# From a stable staircase to the numerical profile

The actual level counts determine all simplicial coordinates. Their
weighted mass is at most the staircase cardinality, and the tangent
bound is at most the paper's profile functional evaluated at that
cardinality.
-/

noncomputable section

namespace HilbertMax

open Module Finset BrianconIarrobinoHallMassHankel

variable {m N : ℕ} {D : Finset (Exp (m+2))}

def coords (D : Finset (Exp (m+2))) (t : ℕ) := simplicial m (level D t).card

theorem coords_nonneg (D : Finset (Exp (m+2))) (t : ℕ) : 0 ≤ coords D t :=
  simplicial_nonneg _ _

theorem coords_count (hm : 1 ≤ m) (D : Finset (Exp (m+2))) (t : ℕ) :
    binPoly m (coords D t) = (level D t).card := binPoly_simplicial hm _

theorem coords_antitone (hm : 1 ≤ m) (D : Finset (Exp (m+2))) :
    Antitone (coords D) := by
  intro t u h
  apply simplicial_mono hm
  exact card_le_card (fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,h.trans (mem_filter.mp hu).2⟩)

theorem coords_step (hm : 1 ≤ m) (hl : IsLowerSet (↑D : Set (Exp (m+2))))
    (hs : Stable D) (t : ℕ) (ht : 1 ≤ t) : coords D t - coords D (t+1) ≤ 1 := by
  rw [sub_le_iff_le_add,add_comm]
  apply simplicial_le hm _ (add_nonneg (coords_nonneg _ _) zero_le_one)
  have h : 1 ≤ t+1 := by omega
  exact le_trans (Nat.cast_le.mpr (card_le_card (level_enlarged hl hs ht)))
    (stable_shadow hm _ (level_lower hl h) (level_stable hs h))

theorem level_empty (hN : ∀ a, heightAt D a ≤ N) (t : ℕ) (ht : N < t) : level D t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  exact ht.not_ge (((mem_level (by omega : 1 ≤ t)).mp ha).trans (hN a))

theorem coords_zero (hm : 1 ≤ m) (hN : ∀ a, heightAt D a ≤ N) (t : ℕ) (ht : N < t) :
    coords D t = 0 := by rw [coords,level_empty hN t ht,card_empty,simplicial_zero hm]

theorem coords_mass (hm : 1 ≤ m) (hN : ∀ a, heightAt D a ≤ N) :
    ∑ t ∈ Icc 1 N, (t : ℝ) * binPoly m (coords D t) ≤ D.card := by
  simp only [coords_count hm]
  exact_mod_cast (show ∑ t ∈ Icc 1 N, t * (level D t).card ≤ D.card from weightMass_le hN)

theorem envelope_le (hm : 1 ≤ m) (hl : IsLowerSet (↑D : Set (Exp (m+2))))
    (hs : Stable D) {t : ℕ} (ht : 1 ≤ t) : (envelope D t : ℝ) ≤ profF m (coords D t) := by
  rw [envelope,Nat.cast_add,profF,coords_count hm]
  exact add_le_add le_rfl (stable_shadow hm _ (level_lower hl ht) (level_stable hs ht))

theorem profile_bound (K : Type*) [Field K] (hm : 1 ≤ m)
    (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (hs : Stable D)
    (hN : ∀ a, heightAt D a ≤ N) :
    (finrank K (arrows K D) : ℝ) ≤ profileB m N D.card (coords D) := by
  apply (Nat.cast_le.mpr (aggregate_bound K hl hN)).trans
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (weightMass_le hN),Nat.cast_sum,profileB]
  simp only [coords_count hm, weightMass, levelTail, Nat.cast_mul, Nat.cast_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (envelope_le hm hl hs le_rfl) ?_) ?_
  · apply sub_nonneg.mpr
    simpa only [coords_count hm] using coords_mass hm hN
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
    (envelope_le hm hl hs (mem_Icc.mp ht).1) (by positivity)

end HilbertMax
