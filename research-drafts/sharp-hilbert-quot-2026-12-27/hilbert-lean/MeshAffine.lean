import MeshFaces

/-!
# Affine approximation from stable slopes

A row of children estimates the height difference between its ends.
Monotonicity sandwiches the cube mean between the two face means, so
only the endpoint errors enter.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators

variable {R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]

theorem row_face_drop (g : Point ι → R) {w : ℕ} (hw : 0 < w)
    (a : Point ι) (i : ι) (n : ℕ) :
    face g w a i - face g w (move a i (n * w)) i =
      ∑ t ∈ Finset.range n, (w : R) * slope g w (move a i (t * w)) i := by
  calc
    _ = ∑ t ∈ Finset.range n,
          (face g w (move a i (t * w)) i - face g w (move a i ((t + 1) * w)) i) := by
      rw [Finset.sum_range_sub' (fun t => face g w (move a i (t * w)) i)]
      simp
    _ = _ := by simp only [slope_mul_width g hw, move_add, Nat.add_mul, Nat.one_mul]

theorem row_cube_error (g : Point ι → R) (hg : Antitone g) {w : ℕ} (hw : 0 < w)
    (a : Point ι) (i : ι) (n : ℕ) {slopeFit η U : R}
    (hclose : ∀ t < n, |slope g w (move a i (t * w)) i - slopeFit| ≤ η)
    (hstart : slope g w a i ≤ U)
    (hend : slope g w (move a i (n * w)) i ≤ U) :
    |cubeAvg w a g - cubeAvg w (move a i (n * w)) g - (n : R) * w * slopeFit| ≤
      (n : R) * w * η + w * U := by
  have hwR : (0 : R) ≤ w := by positivity
  let b := move a i (n * w)
  have hface : |face g w a i - face g w b i - (n : R) * w * slopeFit| ≤ (n : R) * w * η := by
    rw [show b = move a i (n * w) from rfl, row_face_drop g hw]
    have hconst : (n : R) * w * slopeFit = ∑ _ ∈ Finset.range n, (w : R) * slopeFit := by
      simp [mul_assoc]
    rw [hconst, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ ∑ t ∈ Finset.range n, |(w : R) * (slope g w (move a i (t * w)) i - slopeFit)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range n, (w : R) * η := by
        apply Finset.sum_le_sum
        intro t ht
        rw [abs_mul, abs_of_nonneg hwR]
        exact mul_le_mul_of_nonneg_left (hclose t (Finset.mem_range.mp ht)) hwR
      _ = _ := by simp [mul_assoc]
  have ha₀ := cubeAvg_le_face g hg w a i
  have hb₀ := cubeAvg_le_face g hg w b i
  have ha₁ : face g w a i - cubeAvg w a g ≤ w * U := calc
    _ ≤ face g w a i - face g w (move a i w) i :=
      sub_le_sub_left (face_move_le_cubeAvg g hg w a i) _
    _ = (w : R) * slope g w a i := (slope_mul_width g hw a i).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hstart hwR
  have hb₁ : face g w b i - cubeAvg w b g ≤ w * U := calc
    _ ≤ face g w b i - face g w (move b i w) i :=
      sub_le_sub_left (face_move_le_cubeAvg g hg w b i) _
    _ = (w : R) * slope g w b i := (slope_mul_width g hw b i).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hend hwR
  obtain ⟨hl, hu⟩ := abs_le.mp hface
  change |cubeAvg w a g - cubeAvg w b g - (n : R) * w * slopeFit| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Fintype ι] in
def mask {k : ℕ} (hk : 0 < k) (d : Digit ι k) (s : Finset ι) : Digit ι k :=
  fun i => if i ∈ s then d i else ⟨0, hk⟩

omit [Fintype ι] in
theorem move_child_mask {k : ℕ} (hk : 0 < k) (d : Digit ι k) (s : Finset ι)
    (a : Point ι) (w : ℕ) (i : ι) (hi : i ∉ s) (t : Fin k) :
    move (child w a (mask hk d s)) i (t * w) =
      child w a (Function.update (mask hk d s) i t) := by
  funext j
  by_cases h : j = i <;> simp [h, child, mask, move, hi]

omit [Fintype ι] in
theorem update_mask {k : ℕ} (hk : 0 < k) (d : Digit ι k) (s : Finset ι) (i : ι) :
    Function.update (mask hk d s) i (d i) = mask hk d (insert i s) := by
  funext j
  by_cases h : j = i <;> simp [h, mask]

theorem masked_cube_error (g : Point ι → R) (hg : Antitone g)
    {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (a : Point ι) (d : Digit ι k)
    (slopeFit : ι → R) {η U : R}
    (hclose : ∀ (v : Digit ι k) i, |slope g w (child w a v) i - slopeFit i| ≤ η)
    (hbound : ∀ (v : Digit ι k) i, slope g w (child w a v) i ≤ U) :
    ∀ s : Finset ι,
      |cubeAvg w a g - cubeAvg w (child w a (mask hk d s)) g -
        ∑ i ∈ s, (d i : ℕ) * w * slopeFit i| ≤
        (∑ i ∈ s, (d i : ℕ) * w * η) + (s.card : R) * (w * U) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hzero : child w a (mask hk d ∅) = a := by funext i; simp [child, mask]
    simp [hzero]
  | @insert i s hi ih =>
    let x := child w a (mask hk d s)
    let y := child w a (mask hk d (insert i s))
    have hy : move x i ((d i : ℕ) * w) = y := by
      dsimp [x, y]
      rw [move_child_mask hk d s a w i hi (d i), update_mask]
    have hr := row_cube_error g hg hw x i (d i) (slopeFit := slopeFit i) (η := η) (U := U)
      (fun t ht => by
        let t' : Fin k := ⟨t, ht.trans (d i).isLt⟩
        change |slope g w (move x i ((t' : ℕ) * w)) i - slopeFit i| ≤ η
        dsimp [x]
        rw [move_child_mask hk d s a w i hi t']
        exact hclose _ _)
      (hbound _ _) (by rw [hy]; exact hbound _ _)
    rw [hy] at hr
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one]
    change |cubeAvg w a g - cubeAvg w y g -
      ((d i : ℕ) * w * slopeFit i + ∑ j ∈ s, (d j : ℕ) * w * slopeFit j)| ≤ _
    change |cubeAvg w a g - cubeAvg w x g - ∑ j ∈ s, (d j : ℕ) * w * slopeFit j| ≤ _ at ih
    rw [show cubeAvg w a g - cubeAvg w y g -
      ((d i : ℕ) * w * slopeFit i + ∑ j ∈ s, (d j : ℕ) * w * slopeFit j) =
      (cubeAvg w a g - cubeAvg w x g - ∑ j ∈ s, (d j : ℕ) * w * slopeFit j) +
        (cubeAvg w x g - cubeAvg w y g - (d i : ℕ) * w * slopeFit i) by ring]
    exact (abs_add_le _ _).trans (by linarith [add_le_add ih hr])

def affineHeight (g : Point ι → R) (w : ℕ) (a : Point ι) (slopeFit : ι → R) (x : Point ι) : R :=
  cubeAvg w a g - ∑ i, ((x i : R) - (a i : R)) * slopeFit i

theorem cube_error (g : Point ι → R) (hg : Antitone g)
    {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (a : Point ι) (d : Digit ι k)
    (slopeFit : ι → R) {η U : R} (hη : 0 ≤ η)
    (hclose : ∀ (v : Digit ι k) i, |slope g w (child w a v) i - slopeFit i| ≤ η)
    (hbound : ∀ (v : Digit ι k) i, slope g w (child w a v) i ≤ U) :
    |cubeAvg w (child w a d) g - affineHeight g w a slopeFit (child w a d)| ≤
      Fintype.card ι * (k * w * η + w * U) := by
  have hmask : mask hk d (Finset.univ : Finset ι) = d := by funext i; simp [mask]
  have he := masked_cube_error g hg hk hw a d slopeFit hclose hbound Finset.univ
  rw [hmask, Finset.card_univ] at he
  have hre : cubeAvg w (child w a d) g - affineHeight g w a slopeFit (child w a d) =
      -(cubeAvg w a g - cubeAvg w (child w a d) g - ∑ i, (d i : ℕ) * w * slopeFit i) := by
    simp [affineHeight, child]
    ring
  rw [hre, abs_neg]
  refine he.trans ?_
  have hsum : (∑ i, (d i : ℕ) * (w : R) * η) ≤ Fintype.card ι * (k * w * η) := by
    calc
      _ ≤ ∑ _ : ι, (k : R) * w * η := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (d i).isLt.le) (by positivity)) hη
      _ = _ := by simp
  rw [mul_add]
  linarith

end HilbertQuarter.Mesh
