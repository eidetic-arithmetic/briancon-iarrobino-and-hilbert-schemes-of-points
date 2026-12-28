import MeshHeight
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cubical refinement of coordinate drops

A parent cube has one child for each tuple of base-`k` digits. Averaging
the drops over these children exactly recovers the parent slope.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators

variable {R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]

abbrev Point (ι : Type*) := ι → ℕ
abbrev Digit (ι : Type*) (k : ℕ) := ι → Fin k

/-- Points of the half-open lattice cube at `a` of side `w`. -/
def cubeAvg (w : ℕ) (a : Point ι) (f : Point ι → R) : R :=
  avg (fun z : Digit ι w => f (fun i => a i + (z i : ℕ)))

/-- The lower corner of child `d` of side `w`. -/
def child (w : ℕ) (a : Point ι) {k : ℕ} (d : Digit ι k) : Point ι :=
  fun i => a i + (d i : ℕ) * w

def cubeEquiv (k w : ℕ) : Digit ι k × Digit ι w ≃ Digit ι (k * w) :=
  (Equiv.arrowProdEquivProdArrow ι (fun _ => Fin k) (fun _ => Fin w)).symm.trans
    (Equiv.piCongrRight fun _ => finProdFinEquiv)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem cubeAvg_split (k w : ℕ) (a : Point ι) (f : Point ι → R) :
    cubeAvg (k * w) a f = avg (fun d : Digit ι k => cubeAvg w (child w a d) f) := by
  unfold cubeAvg
  rw [← avg_equiv (cubeEquiv k w), avg_prod]
  congr 1
  funext d
  congr 1
  funext z
  congr 1
  funext i
  change a i + ((z i : ℕ) + w * (d i : ℕ)) = a i + (d i : ℕ) * w + (z i : ℕ)
  ac_rfl

/-- The elementary increment in one coordinate. -/
def step (x : Point ι) (i : ι) : Point ι := Function.update x i (x i + 1)

omit [Fintype ι] in
theorem le_step (x : Point ι) (i : ι) : x ≤ step x i := by
  intro j
  by_cases h : j = i <;> simp [step, h]

def slope (g : Point ι → R) (w : ℕ) (a : Point ι) (i : ι) : R :=
  cubeAvg w a (fun x => g x - g (step x i))

theorem slope_nonneg (g : Point ι → R) (hg : Antitone g) (w : ℕ) (a : Point ι) (i : ι) :
    0 ≤ slope g w a i :=
  avg_nonneg fun _ => sub_nonneg.mpr (hg (le_step _ _))

def width (J k L j : ℕ) : ℕ := k ^ (J - j) * L

theorem width_split {J k L j : ℕ} (hj : j < J) :
    width J k L j = k * width J k L (j + 1) := by
  have h : J - j = (J - (j + 1)) + 1 := by omega
  simp only [width]
  rw [h, pow_succ]
  ac_rfl

/-- The origin of a cube, determined by its path from the root. -/
def origin (J k L : ℕ) (a : Point ι) : (j : ℕ) → (Fin j → Digit ι k) → Point ι
  | 0, _ => a
  | j + 1, p => child (width J k L (j + 1)) (origin J k L a j (Fin.init p)) (p (Fin.last j))

omit [Fintype ι] in
@[simp] theorem origin_snoc (J k L : ℕ) (a : Point ι) {j : ℕ}
    (p : Fin j → Digit ι k) (d : Digit ι k) :
    origin J k L a (j + 1) (Fin.snoc p d) = child (width J k L (j + 1)) (origin J k L a j p) d := by
  simp [origin]

def cubeSlopes (J k L : ℕ) (a : Point ι) (g : Point ι → R) : SlopeFamily R (Digit ι k) ι :=
  fun j p i => slope g (width J k L j) (origin J k L a j p) i

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem cubeSlopes_avg (J k L : ℕ) (a : Point ι) (g : Point ι → R)
    {j : ℕ} (hj : j < J) (p : Fin j → Digit ι k) (i : ι) :
    avg (fun d => cubeSlopes J k L a g (j + 1) (Fin.snoc p d) i) =
      cubeSlopes J k L a g j p i := by
  simp only [cubeSlopes, slope, origin_snoc]
  rw [width_split hj, cubeAvg_split]

/-- The quantitative stable-level theorem for the actual drops of a height function. -/
theorem exists_stable_cube_level (J k L : ℕ) (a : Point ι) (g : Point ι → R)
    (hg : Antitone g) (hJ : 0 < J) (hk : 0 < k) {M B η : R}
    (hM : ∑ i, slope g (width J k L 0) a i ≤ M) (hB : 0 < B) (hη : 0 < η) :
    ∃ j < J, unstableFraction (cubeSlopes J k L a g) B η j ≤
      M / B + (Fintype.card (Digit ι k) / detection B η) * (M / J) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  apply exists_stable_level (cubeSlopes J k L a g)
    (fun j p i => slope_nonneg g hg (width J k L j) (origin J k L a j p) i)
    (fun _ hj p i => cubeSlopes_avg J k L a g hj p i) _ hB hη hJ
  simpa only [slopeMass, cubeSlopes, origin, avg_const] using hM

/-- The refinement can start after any prescribed number of coarse levels. -/
theorem exists_stable_cube_level_from (j₀ J k L : ℕ) (a : Point ι) (g : Point ι → R)
    (hg : Antitone g) (hJ : 0 < J) (hk : 0 < k) {M B η : R}
    (hM : ∑ i, slope g (width (j₀ + J) k L 0) a i ≤ M) (hB : 0 < B) (hη : 0 < η) :
    ∃ j, j₀ ≤ j ∧ j < j₀ + J ∧ unstableFraction (cubeSlopes (j₀ + J) k L a g) B η j ≤
      M / B + (Fintype.card (Digit ι k) / detection B η) * (M / J) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  apply exists_stable_level_from (cubeSlopes (j₀ + J) k L a g)
    (fun j p i => slope_nonneg g hg (width (j₀ + J) k L j) (origin (j₀ + J) k L a j p) i) j₀
    (fun _ hj p i => cubeSlopes_avg (j₀ + J) k L a g hj p i) _ hB hη hJ
  simpa only [slopeMass, cubeSlopes, origin, avg_const] using hM

end HilbertQuarter.Mesh
