import MeshAffine

/-!
# Uniform approximation on the interior of a parent cube

For an interior lattice point, child means in the preceding and the
following coordinate blocks bracket its height. The bracket keeps the
one-child-width strips at the edge of the parent out of the estimate.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators

variable {R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]

theorem affineHeight_sub_le (g : Point ι → R) (w : ℕ) (a : Point ι) (fit : ι → R)
    {B : R} (hfit : ∀ i, 0 ≤ fit i ∧ fit i ≤ B)
    (x y : Point ι) (C : ℕ) (hxy : ∀ i, y i ≤ x i + C) :
    affineHeight g w a fit x - affineHeight g w a fit y ≤ Fintype.card ι * (C * B) := by
  have heq : affineHeight g w a fit x - affineHeight g w a fit y =
      ∑ i, ((y i : R) - (x i : R)) * fit i := by
    unfold affineHeight
    rw [show (cubeAvg w a g - ∑ i, ((x i : R) - (a i : R)) * fit i) -
      (cubeAvg w a g - ∑ i, ((y i : R) - (a i : R)) * fit i) =
      (∑ i, ((y i : R) - (a i : R)) * fit i) -
      ∑ i, ((x i : R) - (a i : R)) * fit i by ring, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  calc
    _ ≤ ∑ _ : ι, (C : R) * B := by
      apply Finset.sum_le_sum
      intro i _
      have hc : (y i : R) ≤ (x i : R) + C := by exact_mod_cast hxy i
      exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (by linarith)) (hfit i).1).trans
        (mul_le_mul_of_nonneg_left (hfit i).2 (by positivity))
    _ = _ := by simp

/-- The radius of the affine error is proportional to the parent side
times `η + (3B+η)/k`. The statement uses child side `w` and no division. -/
theorem affine_interior (g : Point ι → R) (hg : Antitone g)
    {k w : ℕ} (hk : 0 < k) (hw : 0 < w) (a x : Point ι)
    (fit : ι → R) {η B : R} (hη : 0 ≤ η) (hfit : ∀ i, 0 ≤ fit i ∧ fit i ≤ B)
    (hclose : ∀ (d : Digit ι k) i, |slope g w (child w a d) i - fit i| ≤ η)
    (hx : ∀ i, a i + w ≤ x i ∧ x i + w < a i + k * w) :
    |g x - affineHeight g w a fit x| ≤ Fintype.card ι * (k * w * η + w * (3 * B + η)) := by
  let q (i : ι) := (x i - a i) / w
  have hq₁ (i : ι) : 1 ≤ q i := by
    apply (Nat.le_div_iff_mul_le hw).2
    have := (hx i).1
    omega
  have hq₀ (i : ι) : a i + q i * w ≤ x i := by
    have h := Nat.div_mul_le_self (x i - a i) w
    have := (hx i).1
    dsimp [q]
    omega
  have hq₂ (i : ι) : x i < a i + (q i + 1) * w := by
    have h := Nat.lt_div_mul_add (a := x i - a i) hw
    have := (hx i).1
    dsimp [q]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hq₃ (i : ι) : q i + 1 < k := by
    apply Nat.lt_of_mul_lt_mul_right (a := w)
    rw [Nat.add_mul, Nat.one_mul]
    have := (hq₀ i)
    have := (hx i).2
    omega
  let low : Digit ι k := fun i => ⟨q i - 1, by have := hq₃ i; omega⟩
  let high : Digit ι k := fun i => ⟨q i + 1, hq₃ i⟩
  let aLow := child w a low
  let aHigh := child w a high
  have hbefore (i : ι) : aLow i + w = a i + q i * w := by
    have h : (q i - 1 + 1) * w = q i * w := by rw [Nat.sub_add_cancel (hq₁ i)]
    rw [Nat.add_mul, Nat.one_mul] at h
    change a i + (q i - 1) * w + w = _
    omega
  have hafter (i : ι) : aHigh i = a i + (q i + 1) * w := rfl
  have hupper : g x ≤ cubeAvg w aLow g := by
    have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
    rw [← avg_const (α := Digit ι w) (g x)]
    apply avg_mono
    intro z
    apply hg
    intro i
    change aLow i + (z i : ℕ) ≤ x i
    have hz := (z i).isLt
    have ht := hq₀ i
    have h := hbefore i
    omega
  have hlower : cubeAvg w aHigh g ≤ g x := by
    have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
    rw [← avg_const (α := Digit ι w) (g x)]
    apply avg_mono
    intro z
    apply hg
    intro i
    change x i ≤ aHigh i + (z i : ℕ)
    have h := hq₂ i
    rw [← hafter i] at h
    omega
  have hstayLow : ∀ i, x i ≤ aLow i + 2 * w := by
    intro i
    have h := hq₂ i
    rw [Nat.add_mul, Nat.one_mul] at h
    have := hbefore i
    omega
  have hstayHigh : ∀ i, aHigh i ≤ x i + 2 * w := by
    intro i
    rw [hafter, Nat.add_mul, Nat.one_mul]
    have := hq₀ i
    omega
  have hbound (d : Digit ι k) (i : ι) : slope g w (child w a d) i ≤ B + η := by
    have h := (abs_le.mp (hclose d i)).2
    have := (hfit i).2
    linarith
  have hLow := (abs_le.mp (cube_error g hg hk hw a low fit hη hclose hbound)).2
  have hHigh := (abs_le.mp (cube_error g hg hk hw a high fit hη hclose hbound)).1
  have hsLow := affineHeight_sub_le g w a fit hfit aLow x (2 * w) hstayLow
  have hsHigh := affineHeight_sub_le g w a fit hfit x aHigh (2 * w) hstayHigh
  push_cast at hsLow hsHigh
  change cubeAvg w aLow g - affineHeight g w a fit aLow ≤ _ at hLow
  change -_ ≤ cubeAvg w aHigh g - affineHeight g w a fit aHigh at hHigh
  have herr : (Fintype.card ι : R) * (k * w * η + w * (B + η)) +
      Fintype.card ι * (2 * w * B) = Fintype.card ι * (k * w * η + w * (3 * B + η)) := by ring
  rw [← herr]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The affine fit uses exactly the parent slopes on each stable cube. -/
theorem stable_cube_affine (J k L : ℕ) (a : Point ι) (g : Point ι → R)
    (hg : Antitone g) (hk : 0 < k) (hL : 0 < L) {η B : R} (hη : 0 ≤ η)
    {j : ℕ} (p : Fin j → Digit ι k)
    (hst : stable (cubeSlopes J k L a g) B η j p) :
    let b := origin J k L a j p
    let w := width J k L (j + 1)
    ∀ x : Point ι, (∀ i, b i + w ≤ x i ∧ x i + w < b i + k * w) →
      |g x - affineHeight g w b (cubeSlopes J k L a g j p) x| ≤
        Fintype.card ι * (k * w * η + w * (3 * B + η)) := by
  intro b w x hx
  have hw : 0 < w := by dsimp [w, width]; positivity
  apply affine_interior g hg hk hw b x _ hη (fun i => ⟨slope_nonneg _ hg _ _ _, hst.1 i⟩) _ hx
  intro d i
  simpa only [cubeSlopes, origin_snoc] using hst.2 d i

omit [Fintype ι] in
/-- Boundary children meet one of the two end faces in some coordinate. -/
def boundaryChild {k : ℕ} (d : Digit ι k) : Prop :=
  ∃ i, (d i : ℕ) = 0 ∨ (d i : ℕ) + 1 = k

theorem avg_digit_eq {k : ℕ} (hk : 0 < k) (i : ι) (b : Fin k) :
    avg (fun d : Digit ι k => if d i = b then (1 : R) else 0) = 1 / k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [avg_axis hk i]
  simp only [Function.update_self, avg_const]
  simp [avg]

/-- At most a fraction `2 * card ι / k` is lost to the strips. -/
theorem boundaryFraction_le {k : ℕ} (hk : 0 < k) :
    avg (fun d : Digit ι k => if boundaryChild d then (1 : R) else 0) ≤
      (Fintype.card ι : R) * (2 / k) := by
  let first : Fin k := ⟨0, hk⟩
  let last : Fin k := ⟨k - 1, by omega⟩
  let q (d : Digit ι k) (i : ι) : R :=
    (if d i = first then 1 else 0) + (if d i = last then 1 else 0)
  have hq (d : Digit ι k) (i : ι) : 0 ≤ q d i := add_nonneg
    (by split <;> norm_num) (by split <;> norm_num)
  have hpoint (d : Digit ι k) : (if boundaryChild d then (1 : R) else 0) ≤ ∑ i, q d i := by
    by_cases hd : boundaryChild d
    · simp only [hd, ite_true]
      obtain ⟨i, hi⟩ := hd
      apply (show 1 ≤ q d i from ?_).trans (Finset.single_le_sum
        (fun j _ => hq d j) (Finset.mem_univ i))
      rcases hi with h | h
      · have h' : d i = first := Fin.ext h
        simp [q, h']
        split <;> norm_num
      · have h' : d i = last := Fin.ext (by change (d i : ℕ) = k - 1; omega)
        simp [q, h']
        split <;> norm_num
    · simp only [hd, ite_false]
      exact Finset.sum_nonneg fun i _ => hq d i
  refine (avg_mono hpoint).trans_eq ?_
  rw [avg_sum]
  have hsum : ∀ i, avg (fun d => q d i) = (2 : R) / k := by
    intro i
    unfold q
    rw [avg_add, avg_digit_eq hk i first, avg_digit_eq hk i last, ← add_div]
    norm_num
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype ι] in
theorem child_inside_parent {k w : ℕ} (a x : Point ι) (d : Digit ι k)
    (hd : ¬ boundaryChild d)
    (hx : ∀ i, child w a d i ≤ x i ∧ x i < child w a d i + w) :
    ∀ i, a i + w ≤ x i ∧ x i + w < a i + k * w := by
  intro i
  have hd₀ : 1 ≤ (d i : ℕ) := by
    by_contra! h
    exact hd ⟨i, Or.inl (by omega)⟩
  have hd₁ : (d i : ℕ) + 2 ≤ k := by
    have h := (d i).isLt
    by_contra! h'
    exact hd ⟨i, Or.inr (by omega)⟩
  have h₀ := Nat.mul_le_mul_right w hd₀
  have h₁ := Nat.mul_le_mul_right w hd₁
  have h₂ := hx i
  simp only [Nat.one_mul] at h₀
  rw [Nat.add_mul, Nat.two_mul] at h₁
  simp only [child] at h₂
  omega

end HilbertQuarter.Mesh
