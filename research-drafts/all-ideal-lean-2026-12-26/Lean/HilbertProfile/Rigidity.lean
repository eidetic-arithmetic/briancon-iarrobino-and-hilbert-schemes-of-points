import HilbertProfile.Numerical

/-!
# Rigidity of the simplex profile

The step inclusion bounds the degree of every element of each level.
For the equality profile this forces the entire simplex, since its
cardinality agrees with the level count. All monomials of total degree
less than k therefore belong to the original staircase.
-/

noncomputable section

namespace HilbertMax

open Finset BrianconIarrobinoHallMassHankel

variable {m N k : ℕ} {D : Finset (Exp (m+2))}

theorem simplex_bin (hm : 1 ≤ m) (t : ℕ) : binPoly m t = (simplex m t).card := by
  cases t with
  | zero => simp [binPoly_at_zero hm]
  | succ t =>
    rw [binPoly_nat_eq_choose _ _ (by omega), simplex_card _ (by omega)]

theorem simplex_coord_eq (k t : ℕ) :
    max 0 (simplexCoord k (t : ℤ)) = ((k+1-t : ℕ) : ℝ) := by
  unfold simplexCoord
  rcases le_total t (k+1) with h|h
  · rw [Nat.cast_sub h]
    push_cast
    have h' : (t : ℝ) ≤ k+1 := by exact_mod_cast h
    rw [max_eq_right (by linarith)]
    ring
  rw [Nat.sub_eq_zero_of_le h]
  have h' : (k : ℝ)+1 ≤ t := by exact_mod_cast h
  push_cast
  exact max_eq_left (by linarith)

theorem simplex_counts (hm : 1 ≤ m) (hN : ∀ a, heightAt D a ≤ N) (hk : k ≤ N)
    (he : ∀ t ∈ Icc 1 N, coords D t = max 0 (simplexCoord k (t : ℤ)))
    (t : ℕ) (ht : 1 ≤ t) :
    (level D t).card = (simplex m (k+1-t)).card := by
  rcases le_or_gt t N with hl|hl
  · have h := coords_count hm D t
    rw [he t (mem_Icc.mpr ⟨ht,hl⟩),simplex_coord_eq,simplex_bin hm] at h
    exact_mod_cast h.symm
  rw [level_empty hN _ hl, Nat.sub_eq_zero_of_le (by omega : k+1 ≤ t), simplex_zero]

theorem simplex_levels (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (hs : Stable D)
    (he : ∀ t, 1 ≤ t → (level D t).card = (simplex m (k+1-t)).card)
    (t : ℕ) (ht : 1 ≤ t) :
    level D t = simplex m (k+1-t) := by
  apply eq_of_subset_of_card_le _ (he t ht).ge
  intro a
  rw [mem_simplex]
  induction a using profile_exp_induction generalizing t with
  | h0 =>
    intro h
    have hp := card_pos.mpr (show (level D t).Nonempty from ⟨_,h⟩)
    rw [he t ht] at hp
    by_contra! hv
    rw [deg_zero] at hv
    rw [show k+1-t = 0 by omega,simplex_zero,card_empty] at hp
    omega
  | hs a i ih =>
    intro h
    have hp := ih (t+1) (by omega) (level_step hl hs ht h)
    rw [deg_add,deg_single]
    omega

theorem simplex_included (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (hs : Stable D)
    (he : ∀ t, 1 ≤ t → (level D t).card = (simplex m (k+1-t)).card) :
    simplex (m+2) k ⊆ D := by
  intro x hx
  let a := front m 2 x
  let b := back m 2 x
  have h : Fin.append a b = x := append_parts _ _ _
  rw [← h,mem_simplex,append_deg] at hx
  have ha : a ∈ level D (deg b + 1) := by
    rw [simplex_levels hl hs he _ (by omega),mem_simplex]
    omega
  have hb : deg b < planeOrder (planeSlice D a) := (mem_level (by omega : 1 ≤ deg b+1)).mp ha
  rw [← h]
  exact mem_planeSlice.mp (planeOrder_mem hb)

theorem simplex_rigid (hm : 1 ≤ m) (hk : 1 ≤ k) (hkN : k ≤ N)
    (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (hs : Stable D)
    (hN : ∀ a, heightAt D a ≤ N) (hn : D.card ≤ (k+m+1).choose (m+2))
    (he : ∀ t ∈ Icc 1 N, coords D t = max 0 (simplexCoord k (t : ℤ))) :
    D = simplex (m+2) k := by
  symm
  apply eq_of_subset_of_card_le (simplex_included hl hs (simplex_counts hm hN hkN he))
  rwa [simplex_card _ hk,show k+(m+2)-1 = k+m+1 by omega]

end HilbertMax
