import MeshFaces
import MeshMass
import MeshRectanglePrice

/-!
# Corner drops in a translated grid

The total drop across enlarged base cells is bounded by telescoping
on the coordinate rows.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
def gridPoint (a : Point ι) (L : ℕ) (shift : Point ι) {k : ℕ} (d : Digit ι k) :
    Point ι := fun i => a i + ((d i : ℕ) + shift i) * L

omit [Fintype ι] in
theorem gridPoint_mono (a : Point ι) (L : ℕ) {s t : Point ι} (hst : s ≤ t)
    {k : ℕ} (d : Digit ι k) : gridPoint a L s d ≤ gridPoint a L t d :=
  fun i => Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.add_le_add_left (hst i) _)) _

omit [Fintype ι] in
def gridShift (pad : ℕ) (s : Finset ι) : Point ι := fun i => if i ∈ s then pad else 0

omit [Fintype ι] in
theorem gridShift_insert (pad : ℕ) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    gridShift pad (insert i s) = move (gridShift pad s) i pad := by
  funext j
  by_cases h : j = i <;> simp [gridShift, move, h, hi]

private theorem row_stride (f : ℕ → ℝ) (k pad : ℕ) {H : ℝ}
    (hH : ∀ x y, f x - f y ≤ H) :
    ∑ t ∈ Finset.range k, (f t - f (t + pad)) ≤ pad * H := by
  induction pad with
  | zero => simp
  | succ p ih =>
    have he : (∑ t ∈ Finset.range k, (f t - f (t + (p + 1)))) =
        (∑ t ∈ Finset.range k, (f t - f (t + p))) +
          ∑ t ∈ Finset.range k, (f (t + p) - f (t + p + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [← Nat.add_assoc, sub_add_sub_cancel]
    have htel : (∑ t ∈ Finset.range k, (f (t + p) - f (t + p + 1))) =
        f (0 + p) - f (k + p) := by
      simpa only [add_right_comm _ p 1] using Finset.sum_range_sub' (fun t => f (t + p)) k
    rw [he, htel, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (hH (0 + p) (k + p))

theorem avg_grid_axis_drop {k : ℕ} (hk : 0 < k) (g : Point ι → ℝ)
    (a : Point ι) (L pad : ℕ) (s : Point ι) (i : ι)
    {H : ℝ} (hH : ∀ x y, a ≤ x → a ≤ y → g x - g y ≤ H) :
    avg (fun d : Digit ι k => g (gridPoint a L s d) -
      g (gridPoint a L (move s i pad) d)) ≤ (pad * H) / k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [avg_axis hk i, ← avg_const (α := Digit ι k) ((pad * H) / k)]
  apply avg_mono
  intro d
  let f (t : ℕ) := g (Function.update (gridPoint a L s d) i (a i + (t + s i) * L))
  have he (t : Fin k) : g (gridPoint a L s (Function.update d i t)) = f t := by
    unfold f
    congr 1
    funext j
    by_cases h : j = i <;> simp [gridPoint, h]
  have he' (t : Fin k) :
      g (gridPoint a L (move s i pad) (Function.update d i t)) = f ((t : ℕ) + pad) := by
    unfold f
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [gridPoint, move, Nat.add_left_comm, Nat.add_comm]
    · simp [gridPoint, move, h]
  simp_rw [he, he']
  simp only [avg, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun t => f t - f (t + pad))]
  have hbase (t : ℕ) : a ≤ Function.update (gridPoint a L s d) i (a i + (t + s i) * L) := by
    intro j
    by_cases h : j = i <;> simp [gridPoint, h]
  exact div_le_div_of_nonneg_right
    (row_stride f k pad (fun x y => hH _ _ (hbase x) (hbase y))) (by positivity)

theorem avg_grid_drop {k : ℕ} (hk : 0 < k) (g : Point ι → ℝ)
    (a : Point ι) (L pad : ℕ) {H : ℝ} (hH : ∀ x y, a ≤ x → a ≤ y → g x - g y ≤ H)
    (S : Finset ι) :
    avg (fun d : Digit ι k => g (gridPoint a L 0 d) -
      g (gridPoint a L (gridShift pad S) d)) ≤ S.card * ((pad * H) / k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  induction S using Finset.induction_on with
  | empty =>
    have he : gridShift pad (∅ : Finset ι) = 0 := by ext i; simp [gridShift]
    simp [he]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      gridShift_insert pad S i hi]
    have he : (fun d : Digit ι k => g (gridPoint a L 0 d) -
        g (gridPoint a L (move (gridShift pad S) i pad) d)) =
        (fun d => (g (gridPoint a L 0 d) - g (gridPoint a L (gridShift pad S) d)) +
          (g (gridPoint a L (gridShift pad S) d) -
            g (gridPoint a L (move (gridShift pad S) i pad) d))) :=
      funext fun _ => (sub_add_sub_cancel _ _ _).symm
    rw [he, avg_add]
    exact add_le_add ih (avg_grid_axis_drop hk g a L pad (gridShift pad S) i hH)

omit [Fintype ι] in
def cornerDrop (g : Point ι → ℝ) (a : Point ι) (L pad : ℕ) {k : ℕ} (d : Digit ι k) : ℝ :=
  g (gridPoint a L 0 d) - g (gridPoint a L (fun _ => pad) d)

omit [Fintype ι] in
theorem cornerDrop_nonneg (g : Point ι → ℝ) (hg : Antitone g) (a : Point ι)
    (L pad : ℕ) {k : ℕ} (d : Digit ι k) : 0 ≤ cornerDrop g a L pad d :=
  sub_nonneg.mpr (hg (gridPoint_mono a L (fun _ => Nat.zero_le pad) d))

theorem sum_cornerDrop_le {k : ℕ} (hk : 0 < k) (g : Point ι → ℝ) (hg : Antitone g)
    (a : Point ι) (L pad : ℕ) {H : ℝ} (hH : ∀ x y, a ≤ x → a ≤ y → g x - g y ≤ H)
    (E : Finset (Digit ι k)) :
    ∑ d ∈ E, cornerDrop g a L pad d ≤
      (Fintype.card (Digit ι k) : ℝ) * (Fintype.card ι * ((pad * H) / k)) := by
  have hfull : avg (cornerDrop g a L pad : Digit ι k → ℝ) ≤
      Fintype.card ι * ((pad * H) / k) := by
    have he : gridShift pad (Finset.univ : Finset ι) = fun _ => pad := by ext i; simp [gridShift]
    change avg (fun d : Digit ι k => g (gridPoint a L 0 d) -
      g (gridPoint a L (fun _ => pad) d)) ≤ _
    simpa only [Finset.card_univ, he] using avg_grid_drop hk g a L pad hH Finset.univ
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcard : (Fintype.card (Digit ι k) : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ∑ d : Digit ι k, cornerDrop g a L pad d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun d _ _ =>
        cornerDrop_nonneg g hg a L pad d
    _ = Fintype.card (Digit ι k) * avg (cornerDrop g a L pad : Digit ι k → ℝ) := by
      rw [avg, mul_div_cancel₀ _ hcard]
    _ ≤ _ := mul_le_mul_of_nonneg_left hfull (by positivity)

/-- The exceptional cost has a factor equal to the square root of the
number of selected base cells. The accumulated drop can be estimated on
the entire grid, independently of the selected subset. -/
theorem sum_bad_grid_price {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (g : Point ι → ℝ) (hg : Antitone g) (a : Point ι) (pad : ℕ)
    {H R C : ℝ} (hH : ∀ x y, a ≤ x → a ≤ y → g x - g y ≤ H) (hC : 0 ≤ C)
    (E : Finset (Digit ι k)) (V : Digit ι k → ℕ) (price : Digit ι k → ℝ)
    (hV : ∀ d ∈ E, (V d : ℝ) ≤ cornerDrop g a L pad d + R)
    (hp : ∀ d ∈ E, price d ≤ C * Real.sqrt (1 + (V d : ℝ) / L)) :
    ∑ d ∈ E, price d ≤ C * Real.sqrt E.card *
      Real.sqrt (E.card + (E.card * R +
        Fintype.card (Digit ι k) * (Fintype.card ι * ((pad * H) / k))) / L) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum : ∑ d ∈ E, (V d : ℝ) ≤
      E.card * R + Fintype.card (Digit ι k) * (Fintype.card ι * ((pad * H) / k)) := calc
    _ ≤ ∑ d ∈ E, (cornerDrop g a L pad d + R) := Finset.sum_le_sum hV
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith only [sum_cornerDrop_le hk g hg a L pad hH E]
  have hcs : ∑ d ∈ E, Real.sqrt (1 + (V d : ℝ) / L) ≤
      Real.sqrt E.card * Real.sqrt (E.card + (∑ d ∈ E, (V d : ℝ)) / L) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt E (fun _ => 1)
      (fun d => Real.sqrt (1 + (V d : ℝ) / L))
    have hn (d : Digit ι k) : 0 ≤ 1 + (V d : ℝ) / L := by positivity
    simp only [one_mul, one_pow, Real.sq_sqrt (hn _), Finset.sum_const, nsmul_eq_mul, mul_one] at h
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_eq_mul_inv, Finset.sum_mul] using h
  calc
    _ ≤ C * ∑ d ∈ E, Real.sqrt (1 + (V d : ℝ) / L) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hp
    _ ≤ C * (Real.sqrt E.card * Real.sqrt (E.card + (∑ d ∈ E, (V d : ℝ)) / L)) :=
      mul_le_mul_of_nonneg_left hcs hC
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (add_le_add_right (div_le_div_of_nonneg_right hsum hLr.le) _))
        (mul_nonneg hC (Real.sqrt_nonneg _))

/-- With `β` the exceptional area fraction, this form factors out the
entire root base volume and leaves a factor `√β`. -/
theorem sum_bad_grid_price_scaled {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (g : Point ι → ℝ) (hg : Antitone g) (a : Point ι) (pad : ℕ)
    {H R C β : ℝ} (hH : ∀ x y, a ≤ x → a ≤ y → g x - g y ≤ H) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (E : Finset (Digit ι k)) (V : Digit ι k → ℕ) (price : Digit ι k → ℝ)
    (hβ : (E.card : ℝ) ≤ (Fintype.card (Digit ι k) : ℝ) * β)
    (hV : ∀ d ∈ E, (V d : ℝ) ≤ cornerDrop g a L pad d + R)
    (hp : ∀ d ∈ E, price d ≤ C * (L : ℝ) ^ Fintype.card ι *
      Real.sqrt (1 + (V d : ℝ) / L)) :
    ∑ d ∈ E, price d ≤ C * ((k : ℝ) * L) ^ Fintype.card ι *
      Real.sqrt β * Real.sqrt (β * (1 + R / L) + Fintype.card ι * ((pad * H) / k) / L) := by
  let K : ℝ := Fintype.card (Digit ι k)
  let Q := Fintype.card ι * ((pad * H) / k)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcoef : 0 ≤ C * (L : ℝ) ^ Fintype.card ι := by positivity
  have hB : (E.card : ℝ) + (E.card * R + K * Q) / L ≤ K * (β * (1 + R / L) + Q / L) :=
    calc
      _ ≤ K * β + (K * β * R + K * Q) / L :=
        add_le_add hβ (div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_right hβ hR) le_rfl) hLr.le)
      _ = _ := by ring
  have hKpow : K = (k : ℝ) ^ Fintype.card ι := by
    dsimp [K]
    exact_mod_cast (show Fintype.card (Digit ι k) = k ^ Fintype.card ι by simp)
  calc
    _ ≤ C * (L : ℝ) ^ Fintype.card ι * Real.sqrt E.card *
        Real.sqrt (E.card + (E.card * R + K * Q) / L) :=
      sum_bad_grid_price hk hL g hg a pad hH hcoef E V price hV hp
    _ ≤ C * (L : ℝ) ^ Fintype.card ι * Real.sqrt (K * β) *
        Real.sqrt (K * (β * (1 + R / L) + Q / L)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hβ) hcoef)
        (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul hK, Real.sqrt_mul hK, mul_pow, ← hKpow]
      calc
        _ = C * ((L : ℝ) ^ Fintype.card ι * (Real.sqrt K) ^ 2) *
            Real.sqrt β * Real.sqrt (β * (1 + R / L) + Q / L) := by ring
        _ = _ := by rw [Real.sq_sqrt hK]; ring

omit [Fintype ι] in
def badBottom (g : Point ι → ℕ) (a : Point ι) (L ρ : ℕ) {k : ℕ} (d : Digit ι k) : ℕ :=
  g (gridPoint a L (fun _ => 3) d) - ρ

omit [Fintype ι] in
def badWidth (g : Point ι → ℕ) (a : Point ι) (L ρ : ℕ) {k : ℕ} (d : Digit ι k) : ℕ :=
  g (gridPoint a L 0 d) + ρ + 1 - badBottom g a L ρ d

omit [Fintype ι] in
theorem badWidth_le (g : Point ι → ℕ) (hg : Antitone g)
    (a : Point ι) (L ρ : ℕ) {k : ℕ} (d : Digit ι k) :
    0 < badWidth g a L ρ d ∧
      (badWidth g a L ρ d : ℝ) ≤ cornerDrop (fun x => (g x : ℝ)) a L 3 d + (2 * ρ + 1) := by
  have h := hg (gridPoint_mono a L (s := 0) (t := fun _ => 3) (fun _ => Nat.zero_le _) d)
  unfold badWidth badBottom cornerDrop
  have hsub : g (gridPoint a L (fun _ => 3) d) - ρ ≤ g (gridPoint a L 0 d) + ρ + 1 := by omega
  rw [Nat.cast_sub hsub]
  constructor
  · omega
  · by_cases hr : ρ ≤ g (gridPoint a L (fun _ => 3) d)
    · rw [Nat.cast_sub hr]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : g (gridPoint a L (fun _ => 3) d) ≤ ρ)]
      push_cast
      have he : (g (gridPoint a L (fun _ => 3) d) : ℝ) ≤ ρ := by exact_mod_cast
        (by omega : g (gridPoint a L (fun _ => 3) d) ≤ ρ)
      linarith

omit [Fintype ι] in
/-- A term bracketed by heights at horizontal distance `ρ` fits the
exceptional cylinder based on the lower and upper stencil corners. -/
theorem bad_box (g : Point ι → ℕ) (hg : Antitone g)
    (a x : Point ι) (z L ρ : ℕ) {k : ℕ} (d : Digit ι k) (hρ : ρ ≤ L)
    (hx : ∀ i, gridPoint a L 0 d i + ρ ≤ x i ∧ x i < gridPoint a L 0 d i + ρ + L)
    (hz : z < g (fun i => x i - ρ) + ρ ∧ g (fun i => x i + ρ) ≤ z + ρ) :
    badBottom g a L ρ d ≤ z ∧ z < badBottom g a L ρ d + badWidth g a L ρ d := by
  have hl : gridPoint a L 0 d ≤ fun i => x i - ρ := fun i => by
    change gridPoint a L 0 d i ≤ x i - ρ
    have := (hx i).1
    omega
  have hu : (fun i => x i + ρ) ≤ gridPoint a L (fun _ => 3) d := fun i => by
    have := (hx i).2
    simp only [gridPoint, Pi.zero_apply, Nat.add_zero, Nat.add_mul] at *
    omega
  have hleft := hg hl
  have hright := hg hu
  have hmono := hg (gridPoint_mono a L (s := 0) (t := fun _ => 3) (fun _ => Nat.zero_le _) d)
  unfold badWidth badBottom
  omega

end HilbertQuarter.Mesh
