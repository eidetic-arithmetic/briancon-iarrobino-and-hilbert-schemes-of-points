import MeshCentral

/-! # Selecting a central mesh level beyond the coarse scales -/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped BigOperators
local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p
open Box Sample Branch Staircase

variable {U : Type} [Fintype U] [DecidableEq U] {m e n : ℕ}
  {s : Finset (Idx U e n)} {u : U ≃ Fin (m + 1)} {k j w : ℕ}

namespace CentralReady
variable {g : Point (Fin m) → ℕ} (T : CentralReady u s g k j w)

omit [Fintype U] [DecidableEq U] in
theorem badGrid_card :
    ((T.badGrid).card : ℝ) ≤ ((k : ℝ) ^ (j + 1)) ^ m *
      (discardedFraction (fun p => ¬ T.good p) + m * (4 / (k : ℝ))) := by
  have hk := T.children_ge
  simpa only [badGrid, Fintype.card_fin] using discardedGrid_loss_le (by omega : 4 ≤ k)
    (fun p => ¬ T.good p)

end CentralReady

private theorem width_cover {j J : ℕ} (h : j ≤ J) (k L : ℕ) :
    k ^ j * width J k L j = width J k L 0 := by
  simp only [width, Nat.sub_zero, ← Nat.mul_assoc, ← pow_add]
  rw [Nat.add_sub_of_le h]

omit [Fintype U] [DecidableEq U] in
theorem choose_central_level (g : Point (Fin m) → ℕ) (hg : Antitone g)
    (root : Point (Fin m)) (pos : Fin e) (j₀ J k L ρ : ℕ)
    (hJ : 0 < J) (hk : 5 ≤ k) (hL : 0 < L) (hρ : ρ ≤ L) (hroot : ∀ i, ρ ≤ root i)
    (hpos : ∀ x : s, x.val.1 = pos)
    (hbase : ∀ x : s, ∀ i, root i ≤ base u x.val i ∧
      base u x.val i < root i + width (j₀ + J) k L 0)
    (hband : ∀ x : s, last u x.val < g (fun i => base u x.val i - ρ) + ρ ∧
      g (fun i => base u x.val i + ρ) ≤ last u x.val + ρ)
    {M B η : ℝ} (hB : 0 < B) (hη : 0 < η)
    (hM : ∑ i, slope (fun y => (g y : ℝ)) (width (j₀ + J) k L 0) root i ≤ M) :
    ∃ j, j₀ ≤ j ∧ j < j₀ + J ∧
      ∃ T : CentralReady u s g k j (width (j₀ + J) k L (j + 1)),
        T.layout.root = root ∧ T.layout.position = pos ∧ T.radius = ρ ∧ T.bound = B ∧
        (∀ p, T.good p → T.fit p =
          cubeSlopes (j₀ + J) k L root (fun y => (g y : ℝ)) j p) ∧
        T.err = m * (k * (width (j₀ + J) k L (j + 1) : ℝ) * η +
          (width (j₀ + J) k L (j + 1) : ℝ) * (3 * B + η)) ∧
        discardedFraction (fun p => ¬ T.good p) ≤
          M / B + ((k : ℝ) ^ m / detection B η) * (M / J) := by
  let f (x : Point (Fin m)) : ℝ := g x
  have hf : Antitone f := fun x y h => by
    change (g y : ℝ) ≤ g x
    exact_mod_cast hg h
  let A := j₀ + J
  have kpos : 0 < k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, kpos⟩⟩
  let S := cubeSlopes A k L root f
  obtain ⟨j, hj₀, hj, hfrac⟩ := exists_stable_cube_level_from j₀ J k L root f hf hJ kpos hM hB hη
  let w := width A k L (j + 1)
  have hw : 0 < w := by dsimp [w, width]; positivity
  have hwr : ρ ≤ w := hρ.trans (by dsimp [w, width]; exact Nat.le_mul_of_pos_left _ (by positivity))
  have hW : k ^ j * k * w = width A k L 0 := by
    rw [Nat.mul_assoc, ← width_split hj, width_cover hj.le]
  let lay : CentralLayout u s k j w := ⟨root, pos, hpos, hw, kpos, by simpa only [hW] using hbase⟩
  have horigin (p : Parent m k j) : lay.parentOrigin p = origin A k L root j p := by
    rw [origin_eq_child A k L root hj.le, width_split hj]
    rfl
  let good (p : Parent m k j) := stable S B η j p
  let fit (p : Parent m k j) (i : Fin m) : ℝ := min B (S j p i)
  have hfit (p : Parent m k j) (hp : good p) : fit p = S j p := by
    funext i
    exact min_eq_right (hp.1 i)
  refine ⟨j, hj₀, hj, ⟨lay, hk, ρ, hwr, hroot, hg, hband, good, fit, B,
    m * (k * (w : ℝ) * η + (w : ℝ) * (3 * B + η)), ?_, ?_⟩, rfl, rfl, rfl, rfl, hfit, rfl, ?_⟩
  · intro p i
    exact ⟨le_min hB.le (slope_nonneg f hf _ _ _), min_le_left _ _⟩
  · intro p hp x hx
    rw [hfit p hp, horigin p]
    rw [horigin p] at hx
    simpa only [Fintype.card_fin] using stable_cube_affine A k L root f hf kpos hL hη.le p hp x hx
  · change discardedFraction (fun p => ¬ stable S B η j p) ≤ _
    rw [discardedFraction_unstable]
    simpa [Digit] using hfrac

end HilbertQuarter.Mesh
