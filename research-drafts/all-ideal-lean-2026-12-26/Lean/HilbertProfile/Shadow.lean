import HilbertProfile.Scale
import HilbertProfile.Peel

/-!
# Strongly stable shadow inequality (Paper 32, Lemma 3.2)

Peel off the bottom layer and apply Pascal's identity. Inducting on
the remaining cardinality avoids any choice of an integer cutoff for
the real simplicial coordinate.
-/

noncomputable section

namespace HilbertMax

open Finset BrianconIarrobinoHallMassHankel

def Shadow (m : ℕ) := ∀ S : Finset (Exp m), IsLowerSet (↑S : Set (Exp m)) → Stable S →
  ((enlarged S).card : ℝ) ≤ binPoly m (simplicial m S.card + 1)

theorem shadow_one : Shadow 1 := by
  intro S _ _
  have h := enlarged_size S
  have h₁ : (enlarged (bottomLayer S)).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
  have he := binPoly_simplicial (m := 1) le_rfl S.card
  rw [binPoly_one] at he
  rw [binPoly_one,he]
  exact_mod_cast (show (enlarged S).card ≤ S.card + 1 by omega)

variable {m : ℕ}

private theorem peel_coordinate (hm : 1 ≤ m) (h : Shadow m) (S : Finset (Exp (m+1)))
    (hl : IsLowerSet (↑S : Set (Exp (m+1)))) (hs : Stable S) :
    simplicial m (bottomLayer S).card ≤ simplicial m (bottomLayer (peelLast S)).card + 1 := by
  apply simplicial_le hm _ (add_nonneg (simplicial_nonneg _ _) zero_le_one)
  exact le_trans (Nat.cast_le.mpr (card_le_card (bottom_peel hs)))
    (h _ (bottom_lower (peel_lower hl)) (bottom_stable (peel_stable hs)))

theorem bottom_mass (hm : 1 ≤ m) (h : Shadow m) (S : Finset (Exp (m+1)))
    (hl : IsLowerSet (↑S : Set (Exp (m+1)))) (hs : Stable S) :
    binPoly (m+1) (simplicial m (bottomLayer S).card) ≤ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let y := simplicial m (bottomLayer S).card
    have hy : 0 ≤ y := simplicial_nonneg _ _
    rcases hy.eq_or_lt with he|hy'
    · change binPoly (m+1) y ≤ _
      rw [← he,binPoly_at_zero (by omega)]
      positivity
    have hb : 0 < (bottomLayer S).card := by
      by_contra! hx
      have h0 : (bottomLayer S).card = 0 := by omega
      exact hy'.ne' (by unfold y; rw [h0,simplicial_zero hm])
    have hc := peel_size S
    have hsub : peelLast S ⊂ S :=
      ⟨fun _ ha => hl le_self_add (mem_peel.mp ha),fun h => by have := card_le_card h; omega⟩
    have ht := ih _ hsub (peel_lower hl) (peel_stable hs)
    have hyz : y-1 ≤ simplicial m (bottomLayer (peelLast S)).card :=
      sub_le_iff_le_add.mpr (peel_coordinate hm h S hl hs)
    have hh : binPoly (m+1) (y-1) ≤ (peelLast S).card := by
      rcases le_total 0 (y-1) with ha|ha
      · exact (binPoly_mono_le (by omega) ha hyz).trans ht
      exact (binPoly_neg_interval_nonpos (by omega) (by linarith : -1 < y-1) ha).trans
        (Nat.cast_nonneg _)
    have he : binPoly m y = (bottomLayer S).card := binPoly_simplicial hm _
    have hc' : ((bottomLayer S).card : ℝ) + (peelLast S).card ≤ S.card := by exact_mod_cast hc
    change binPoly (m+1) y ≤ _
    linarith [binPoly_pascal m y]

theorem shadow_next (hm : 1 ≤ m) (h : Shadow m) : Shadow (m+1) := by
  intro S hl hs
  let x := simplicial (m+1) S.card
  let y := simplicial m (bottomLayer S).card
  have hx : (S.card : ℝ) = binPoly (m+1) x := (binPoly_simplicial (by omega) _).symm
  have hy : y ≤ x := by
    by_contra! hy
    have ht := binPoly_lt_of_lt (j := m+1) (by omega) (simplicial_nonneg _ _) hy
    exact ht.not_ge ((bottom_mass hm h S hl hs).trans hx.le)
  have hc : ((enlarged S).card : ℝ) ≤ (S.card : ℝ) + (enlarged (bottomLayer S)).card :=
    by exact_mod_cast enlarged_size S
  have hb := (h _ (bottom_lower hl) (bottom_stable hs)).trans
    (binPoly_mono_le hm (add_nonneg (simplicial_nonneg _ _) zero_le_one) (add_le_add_left hy 1))
  have hp := binPoly_pascal m (x+1)
  rw [add_sub_cancel_right,← hx] at hp
  change _ ≤ binPoly (m+1) (x+1)
  linarith

theorem stable_shadow (hm : 1 ≤ m) : Shadow m := by
  induction m, hm using Nat.le_induction with
  | base => exact shadow_one
  | succ m hm ih => exact shadow_next hm ih

end HilbertMax
