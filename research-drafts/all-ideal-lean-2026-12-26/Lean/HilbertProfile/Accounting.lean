import HilbertProfile.Triangles
import HilbertProfile.Hull

/-!
# Exact level counts and both triangle sums
-/

noncomputable section

namespace HilbertMax

open Finset

variable {m N : ℕ} {D : Finset (Exp (m+2))}

def heightAt (D : Finset (Exp (m+2))) (a : Exp m) := planeOrder (planeSlice D a)

def weightMass (D : Finset (Exp (m+2))) (N : ℕ) :=
  ∑ t ∈ Icc 1 N, t * (level D t).card

def levelTail (D : Finset (Exp (m+2))) (N t : ℕ) :=
  ∑ s ∈ Icc t N, (level D s).card

theorem level_count {A : Finset (Exp m)} (hA : baseSet D ⊆ A) {t : ℕ} (ht : 1 ≤ t) :
    layerCard A (heightAt D) t = (level D t).card := by
  unfold layerCard
  congr 1
  ext a
  rw [mem_filter,mem_level ht]
  exact and_iff_right_of_imp (fun h => hA (level_support _ _ ((mem_level ht).mpr h)))

theorem prior_count {t : ℕ} (ht : 1 ≤ t) (hn : t ≤ N) :
    layerCard (enlarged (baseSet D)) (priorOrder D N) t = (enlarged (level D t)).card := by
  unfold layerCard
  congr 1
  ext a
  rw [mem_filter, prior_level ht hn]
  exact and_iff_right_of_imp (fun h => enlarged_mono (level_support _ _) h)

theorem slice_mass (hN : ∀ a, heightAt D a ≤ N) :
    (∑ a ∈ baseSet D, (simplex 2 (heightAt D a)).card) = weightMass D N := by
  rw [layer_mass _ _ (fun _ _ => hN _)]
  apply sum_congr rfl
  intro s hs
  rw [level_count (Subset.refl _) (mem_Icc.mp hs).1]

theorem weightMass_le (hN : ∀ a, heightAt D a ≤ N) : weightMass D N ≤ D.card := by
  rw [← slice_mass hN,← slice_card_sum]
  exact sum_le_sum fun a _ => card_le_card (triangle_subset _)

theorem slice_total {A : Finset (Exp m)} (hA : baseSet D ⊆ A) :
    (∑ a ∈ A, (planeSlice D a).card) = D.card := by
  rw [← slice_card_sum]
  symm
  apply sum_subset hA
  intro a _ ha
  rw [mem_baseSet] at ha
  exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ha)

theorem correction_sum {A B : Finset (Exp m)} (hA : baseSet D ⊆ A)
    (hN : ∀ a, heightAt D a ≤ N) (q : Exp m → ℕ) (c : ℕ → ℕ)
    (hc : ∀ t ∈ Icc 1 N, layerCard B q t = c t) :
    (∑ x ∈ A, ∑ y ∈ B, (simplex 2 (heightAt D x - q y)).card) +
      (∑ t ∈ Icc 1 N, c t * levelTail D N t) = B.card * weightMass D N := by
  have he := aggregate_triangles A B (heightAt D) q (fun x _ => hN x)
  have hf (t : ℕ) (ht : 1 ≤ t) := level_count hA ht
  have hu (t : ℕ) (ht : 1 ≤ t) :
      (∑ s ∈ Icc t N, layerCard A (heightAt D) s) = levelTail D N t :=
    sum_congr rfl fun s hs => hf _ (ht.trans (mem_Icc.mp hs).1)
  have hw : (∑ s ∈ Icc 1 N, s * layerCard A (heightAt D) s) = weightMass D N :=
    sum_congr rfl fun _ hs => congrArg (_ * ·) (hf _ (mem_Icc.mp hs).1)
  rw [hw] at he
  rw [← he]
  congr 1
  exact sum_congr rfl (fun t ht => by rw [hc t ht,hu t (mem_Icc.mp ht).1])

def envelope (D : Finset (Exp (m+2))) (t : ℕ) :=
  (level D t).card + (enlarged (level D t)).card

theorem corrections_total (hl : IsLowerSet (↑D : Set (Exp (m+2))))
    (hN : ∀ a, heightAt D a ≤ N) :
    (∑ a ∈ enlarged (baseSet D), ∑ b ∈ baseSet D,
      ((simplex 2 (heightAt D a - heightAt D b)).card +
       (simplex 2 (heightAt D b - priorOrder D N a)).card)) +
    (∑ t ∈ Icc 1 N, envelope D t * levelTail D N t) =
    envelope D 1 * weightMass D N := by
  have h₁ := correction_sum (base_enlarged hl) (B := baseSet D) hN (heightAt D)
    (fun t => (level D t).card) (fun _ ht => level_count (Subset.refl _) (mem_Icc.mp ht).1)
  have h₂ := correction_sum (Subset.refl (baseSet D)) (B := enlarged (baseSet D)) hN
    (priorOrder D N) (fun t => (enlarged (level D t)).card)
    (fun _ ht => prior_count (mem_Icc.mp ht).1 (mem_Icc.mp ht).2)
  rw [sum_comm] at h₂
  unfold envelope
  simp only [add_mul, sum_add_distrib, level_one hl]
  omega

end HilbertMax
