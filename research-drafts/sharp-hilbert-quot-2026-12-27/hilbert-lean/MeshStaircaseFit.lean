import MeshStaircase
import MeshInterior

/-! # The weight strip of an affine staircase fit -/

noncomputable section
open scoped BigOperators
namespace HilbertQuarter.Mesh.Staircase
open Box

variable {U : Type} [Fintype U] {m e n : ℕ} (u : U ≃ Fin (m+1))
  {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def chartWeights (fit : Fin m → R) (l : U) : R :=
  Fin.snoc (α := fun _ => R) fit 1 (u l)

omit [Fintype U] [LinearOrder R] [IsStrictOrderedRing R] in
@[simp] theorem chartWeights_last (fit : Fin m → R) :
    chartWeights u fit (u.symm (Fin.last m)) = 1 := by simp [chartWeights]

omit [Fintype U] [LinearOrder R] [IsStrictOrderedRing R] in
@[simp] theorem chartWeights_base (fit : Fin m → R) (i : Fin m) :
    chartWeights u fit (u.symm i.castSucc) = fit i := by simp [chartWeights]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem affineValue_chartWeights (fit : Fin m → R) (b : Idx U e n) :
    affineValue (chartWeights u fit) b =
      (∑ i, (base u b i : R) * fit i) + (last u b : R) := by
  unfold affineValue
  rw [Fintype.sum_equiv u _ (fun i => chartWeights u fit (u.symm i) *
    ((b.2 (u.symm i)).val : R)) (fun i => by simp), Fin.sum_univ_castSucc]
  simp [base, last, mul_comm]

def chartLevel (g : Point (Fin m) → R) (w : ℕ) (a : Point (Fin m)) (fit : Fin m → R) : R :=
  cubeAvg w a g + ∑ i, (a i : R) * fit i

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem chart_residual (g : Point (Fin m) → R) (w : ℕ) (a : Point (Fin m)) (fit : Fin m → R)
    (b : Idx U e n) :
    affineValue (chartWeights u fit) b - chartLevel g w a fit =
      (last u b : R) - affineHeight g w a fit (base u b) := by
  rw [affineValue_chartWeights]
  simp only [chartLevel, affineHeight, sub_mul, Finset.sum_sub_distrib]
  ring

variable {O : Finset (Idx U e n)}

omit [Fintype U] in
theorem cast_height_antitone (hO : Down O) (j : Fin e) :
    Antitone (fun x => (height u O j x : R)) := by
  intro x y hxy
  change (height u O j y : R) ≤ (height u O j x : R)
  exact_mod_cast height_antitone u (j := j) hO hxy

/-- Apply weight ordering directly to an affine height estimate. -/
theorem cubical_affineSlab (hO : Down O) (p : Idx U e n) (W w : ℕ) (a : Point (Fin m))
    (fit : Fin m → R) {err : R}
    (hfit : ∀ x : Point (Fin m),
      (∀ i, base u p i ≤ x i + W ∧ x i ≤ base u p i + W) →
      |(height u O p.1 x : R) - affineHeight (fun y => (height u O p.1 y : R)) w a fit x| ≤ err) :
    AffineSlab O p W (chartWeights u fit)
      (chartLevel (fun y => (height u O p.1 y : R)) w a fit) (err + 1) := by
  let g (x : Point (Fin m)) : R := height u O p.1 x
  have hw : 0 < chartWeights u fit (u.symm (Fin.last m)) := by simp
  have hs := affineSlab_of_height (w := chartWeights u fit) (c := chartLevel g w a fit) u hO hw
    (a := p) (W := W) (err := err) (fun b hb hnear => by
      have hc := hfit (base u b) (fun i => hnear (u.symm i.castSucc))
      rw [chartWeights_last, one_mul, hb]
      change |affineValue (chartWeights u fit) b +
        (g (base u b) - (last u b : R)) - chartLevel g w a fit| ≤ err
      rw [show affineValue (chartWeights u fit) b + (g (base u b) - (last u b : R)) -
        chartLevel g w a fit = g (base u b) - affineHeight g w a fit (base u b) by
          linarith [chart_residual u g w a fit b]]
      exact hc)
  simpa only [chartWeights_last] using hs

/-- Two height tests at horizontal distance `ρ` put a lattice height into
the fitted strip, including horizontal and vertical rounding. -/
theorem bracket_weight_strip (g : Point (Fin m) → R) (w : ℕ) (a : Point (Fin m))
    (fit : Fin m → R) {B err : R} (hfit : ∀ i, 0 ≤ fit i ∧ fit i ≤ B)
    (x : Point (Fin m)) (ρ z : ℕ)
    (hlo : (z : R) ≤ g (fun i => x i - ρ) + ρ)
    (hhi : g (fun i => x i + ρ) ≤ (z : R) + ρ)
    (hlofit : |g (fun i => x i - ρ) - affineHeight g w a fit (fun i => x i - ρ)| ≤ err)
    (hhifit : |g (fun i => x i + ρ) - affineHeight g w a fit (fun i => x i + ρ)| ≤ err) :
    |(z : R) - affineHeight g w a fit x| ≤ err + ρ + (m : R) * (ρ * B) := by
  have h₁ := affineHeight_sub_le g w a fit hfit (fun i => x i - ρ) x ρ (fun i => by omega)
  have h₂ := affineHeight_sub_le g w a fit hfit x (fun i => x i + ρ) ρ (fun _ => le_rfl)
  simp only [Fintype.card_fin] at h₁ h₂
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp hhifit).1, h₂],
    by linarith [(abs_le.mp hlofit).2, h₁]⟩

end HilbertQuarter.Mesh.Staircase
