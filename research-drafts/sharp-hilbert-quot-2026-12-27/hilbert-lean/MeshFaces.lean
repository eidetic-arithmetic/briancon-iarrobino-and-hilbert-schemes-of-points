import MeshCubes

/-!
# Face averages and height differences

Averaging over the other coordinates, a slope times the side length
is exactly the difference between the two opposite face averages.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators

variable {R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]

/-- Translate one coordinate to the right by `t`. -/
def move (a : Point ι) (i : ι) (t : ℕ) : Point ι :=
  Function.update a i (a i + t)

omit [Fintype ι] in
@[simp] theorem move_zero (a : Point ι) (i : ι) : move a i 0 = a := by
  simp [move]

omit [Fintype ι] in
theorem move_add (a : Point ι) (i : ι) (t u : ℕ) :
    move (move a i t) i u = move a i (t + u) := by
  simp [move, Function.update_idem, Nat.add_assoc]

omit [Fintype ι] in
def axisSwap (w : ℕ) (i : ι) : Digit ι w × Fin w ≃ Digit ι w × Fin w where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp [Function.update_idem]
  right_inv p := by simp [Function.update_idem]

theorem avg_axis {w : ℕ} (hw : 0 < w) (i : ι) (f : Digit ι w → R) :
    avg f = avg (fun z => avg (fun t : Fin w => f (Function.update z i t))) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  calc
    avg f = avg (fun z => avg (fun _ : Fin w => f z)) :=
      congrArg avg (funext fun z => (avg_const (α := Fin w) (f z)).symm)
    _ = avg (fun p : Digit ι w × Fin w => f p.1) :=
      (avg_prod (fun p : Digit ι w × Fin w => f p.1)).symm
    _ = avg (fun p : Digit ι w × Fin w => f (Function.update p.1 i p.2)) :=
      (avg_equiv (axisSwap w i) (fun p => f p.1)).symm
    _ = _ := avg_prod (fun p : Digit ι w × Fin w => f (Function.update p.1 i p.2))

/-- Hold all transverse coordinates fixed and choose position `t` along the axis. -/
def linePoint {w : ℕ} (a : Point ι) (z : Digit ι w) (i : ι) (t : ℕ) : Point ι :=
  Function.update (fun j => a j + (z j : ℕ)) i (a i + t)

def face (g : Point ι → R) (w : ℕ) (a : Point ι) (i : ι) : R :=
  avg fun z : Digit ι w => g (linePoint a z i 0)

omit [Fintype ι] in
theorem sample_update {w : ℕ} (a : Point ι) (z : Digit ι w) (i : ι) (t : Fin w) :
    (fun j => a j + (Function.update z i t j : ℕ)) = linePoint a z i t := by
  funext j
  by_cases h : j = i <;> simp [linePoint, h]

omit [Fintype ι] in
theorem step_linePoint {w : ℕ} (a : Point ι) (z : Digit ι w) (i : ι) (t : ℕ) :
    step (linePoint a z i t) i = linePoint a z i (t + 1) := by
  simp [step, linePoint, Function.update_idem, Nat.add_assoc]

omit [Fintype ι] in
theorem linePoint_move {w : ℕ} (a : Point ι) (z : Digit ι w) (i : ι) (t u : ℕ) :
    linePoint (move a i t) z i u = linePoint a z i (t + u) := by
  funext j
  by_cases h : j = i <;> simp [linePoint, move, h, Nat.add_assoc]

theorem slope_mul_width (g : Point ι → R) {w : ℕ} (hw : 0 < w) (a : Point ι) (i : ι) :
    (w : R) * slope g w a i = face g w a i - face g w (move a i w) i := by
  have hwR : (w : R) ≠ 0 := by exact_mod_cast hw.ne'
  unfold slope cubeAvg
  rw [avg_axis hw i, ← avg_mul]
  simp_rw [sample_update, step_linePoint]
  unfold face
  rw [← avg_sub]
  congr 1
  funext z
  unfold avg
  rw [Fintype.card_fin, mul_div_cancel₀ _ hwR, linePoint_move, Nat.add_zero,
    Fin.sum_univ_eq_sum_range (fun t => g (linePoint a z i t) - g (linePoint a z i (t + 1))) w,
    Finset.sum_range_sub']

theorem cubeAvg_le_face (g : Point ι → R) (hg : Antitone g) (w : ℕ) (a : Point ι) (i : ι) :
    cubeAvg w a g ≤ face g w a i := by
  apply avg_mono
  intro z
  apply hg
  intro j
  by_cases h : j = i <;> simp [linePoint, h]

theorem face_move_le_cubeAvg (g : Point ι → R) (hg : Antitone g)
    (w : ℕ) (a : Point ι) (i : ι) :
    face g w (move a i w) i ≤ cubeAvg w a g := by
  apply avg_mono
  intro z
  rw [linePoint_move]
  apply hg
  intro j
  by_cases h : j = i
  · subst j
    simp [linePoint]
  · simp [linePoint, h]

theorem slope_le_of_range (g : Point ι → R) {w : ℕ} (hw : 0 < w) (a : Point ι)
    (i : ι) {H : R} (hH : ∀ x y, g x - g y ≤ H) : slope g w a i ≤ H / w := by
  have hwR : (0 : R) < w := by exact_mod_cast hw
  rw [le_div_iff₀ hwR, mul_comm, slope_mul_width g hw]
  unfold face
  rw [← avg_sub]
  calc
    _ ≤ avg (fun _ : Digit ι w => H) := avg_mono fun _ => hH _ _
    _ = _ := by
      have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
      exact avg_const H

theorem cubeMass_le_of_range (J k L : ℕ) (a : Point ι) (g : Point ι → R)
    (hk : 0 < k) (hL : 0 < L) {H : R} (hH : ∀ x y, g x - g y ≤ H) :
    ∑ i, slope g (width J k L 0) a i ≤ Fintype.card ι * (H / width J k L 0) := by
  have hw : 0 < width J k L 0 := by
    unfold width
    positivity
  calc
    _ ≤ ∑ _ : ι, H / width J k L 0 :=
      Finset.sum_le_sum fun i _ => slope_le_of_range g hw a i hH
    _ = _ := by simp

theorem slope_le_of_range_above (g : Point ι → R) {w : ℕ} (hw : 0 < w) (a : Point ι)
    (i : ι) {H : R} (hH : ∀ x y, a ≤ x → a ≤ y → g x - g y ≤ H) :
    slope g w a i ≤ H / w := by
  have hwR : (0 : R) < w := by exact_mod_cast hw
  rw [le_div_iff₀ hwR, mul_comm, slope_mul_width g hw]
  unfold face
  rw [← avg_sub]
  have hline (z : Digit ι w) (t : ℕ) : a ≤ linePoint a z i t := by
    intro j
    by_cases hj : j = i <;> simp [linePoint, hj]
  simp_rw [linePoint_move, Nat.add_zero]
  calc
    _ ≤ avg (fun _ : Digit ι w => H) :=
      avg_mono fun z => hH _ _ (hline z 0) (hline z w)
    _ = _ := by
      have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
      exact avg_const H

theorem cubeMass_le_of_range_above (J k L : ℕ) (a : Point ι) (g : Point ι → R)
    (hk : 0 < k) (hL : 0 < L) {H : R} (hH : ∀ x y, a ≤ x → a ≤ y → g x - g y ≤ H) :
    ∑ i, slope g (width J k L 0) a i ≤ Fintype.card ι * (H / width J k L 0) := by
  have hw : 0 < width J k L 0 := by
    unfold width
    positivity
  calc
    _ ≤ ∑ _ : ι, H / width J k L 0 :=
      Finset.sum_le_sum fun i _ => slope_le_of_range_above g hw a i hH
    _ = _ := by simp

end HilbertQuarter.Mesh
