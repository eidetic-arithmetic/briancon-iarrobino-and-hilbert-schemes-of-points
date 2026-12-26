import HilbertMax.Simplex

/-!
# Counting the colon triangles by levels

All identities use natural numbers. We add the counted correction to
the remaining term to avoid truncated subtraction in the double sums.
-/

namespace HilbertMax

open Finset

variable {X Y : Type*} {N : ℕ}

theorem triangle_step (n : ℕ) :
    (simplex 2 (n+1)).card = (simplex 2 n).card + (n+1) := by
  have h := shell_card 1 n
  rw [shell, card_sdiff_of_subset (show simplex 2 n ⊆ simplex 2 (n+1) by
    intro x hx
    exact mem_simplex.mpr ((mem_simplex.mp hx).trans (Nat.lt_succ_self _))), Nat.choose_one_right] at h
  change (simplex 2 (n+1)).card - (simplex 2 n).card = n+1 at h
  omega

theorem triangle_sum (p q : ℕ) :
    (simplex 2 (p-q)).card = ∑ s ∈ Icc 1 p, (s-q) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ p+1), ← ih]
    rcases le_or_gt q p with h|h
    · rw [show p+1-q = p-q+1 by omega,triangle_step]
    rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le h.le, Nat.add_zero]

def layerCard (S : Finset X) (p : X → ℕ) (t : ℕ) :=
  (S.filter fun x => t ≤ p x).card

theorem layer_sum (S : Finset X) (p : X → ℕ) (hp : ∀ x ∈ S, p x ≤ N) (f : ℕ → ℕ) :
    ∑ x ∈ S, ∑ s ∈ Icc 1 (p x), f s =
      ∑ s ∈ Icc 1 N, f s * layerCard S p s := by
  have he (s) : f s * layerCard S p s = ∑ x ∈ S, if s ≤ p x then f s else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rfl
  simp only [he]
  rw [sum_comm (s := Icc 1 N)]
  apply sum_congr rfl
  intro x hx
  rw [← sum_filter]
  have h := hp x hx
  congr 1
  ext
  simp
  omega

theorem layer_mass (S : Finset X) (p : X → ℕ) (hp : ∀ x ∈ S, p x ≤ N) :
    ∑ x ∈ S, (simplex 2 (p x)).card = ∑ s ∈ Icc 1 N, s * layerCard S p s := by
  have h := layer_sum S p hp (fun s => s-0)
  simp only [← triangle_sum] at h
  simpa only [tsub_zero] using h

theorem level_reverse (N : ℕ) (a b : ℕ → ℕ) :
    ∑ s ∈ Icc 1 N, (∑ t ∈ Icc 1 s, b t) * a s =
      ∑ t ∈ Icc 1 N, b t * ∑ s ∈ Icc t N, a s := by
  have he (s) (hs : s ∈ Icc 1 N) : Icc 1 s = (Icc 1 N).filter (fun t => t ≤ s) := by
    ext
    simp only [mem_filter,mem_Icc] at *
    omega
  have hf (t) (ht : t ∈ Icc 1 N) : Icc t N = (Icc 1 N).filter (fun s => t ≤ s) := by
    ext
    simp only [mem_filter,mem_Icc] at *
    omega
  rw [sum_congr rfl (fun s hs => by rw [he s hs] :
    ∀ s ∈ Icc 1 N, (∑ t ∈ Icc 1 s, b t) * a s =
      (∑ t ∈ (Icc 1 N).filter (fun t => t ≤ s), b t) * a s)]
  simp only [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [hf t ht, mul_sum, sum_filter]

theorem remainder_count (S : Finset Y) (q : Y → ℕ) (s : ℕ) :
    ∑ y ∈ S, (s - q y) + ∑ t ∈ Icc 1 s, layerCard S q t = s * S.card := by
  have h := layer_sum S (fun y => min (q y) s) (N := s) (fun _ _ => min_le_right _ _) (fun _ => 1)
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one, one_mul] at h
  have he (t) (ht : t ∈ Icc 1 s) : layerCard S q t = layerCard S (fun y => min (q y) s) t := by
    have := (mem_Icc.mp ht).2
    simp [layerCard, le_min_iff, this]
  rw [sum_congr rfl he, ← h, ← sum_add_distrib, mul_comm s S.card, ← smul_eq_mul,
    ← sum_const]
  exact sum_congr rfl (fun _ _ => by omega)

theorem aggregate_triangles (A : Finset X) (B : Finset Y) (p : X → ℕ) (q : Y → ℕ)
    (hp : ∀ x ∈ A, p x ≤ N) :
    (∑ x ∈ A, ∑ y ∈ B, (simplex 2 (p x - q y)).card) +
      (∑ t ∈ Icc 1 N, layerCard B q t * ∑ s ∈ Icc t N, layerCard A p s) =
      B.card * ∑ s ∈ Icc 1 N, s * layerCard A p s := by
  have he (x) : (∑ y ∈ B, (simplex 2 (p x - q y)).card) =
      ∑ s ∈ Icc 1 (p x), ∑ y ∈ B, (s-q y) := by
    simp only [triangle_sum]
    rw [sum_comm]
  simp only [he]
  rw [layer_sum A p hp, ← level_reverse, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← add_mul, remainder_count, mul_comm s B.card, mul_assoc]

end HilbertMax
