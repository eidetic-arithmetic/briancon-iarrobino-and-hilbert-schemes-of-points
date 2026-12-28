import MeshCentralBudget

/-!
# Uniform numerical choices for the central mesh

First fix the flat slope tolerance and the slope cap. The positive-label
construction can then prescribe its fit, radius and child tolerances.
The remaining refinement parameters depend only on those tolerances.
-/

noncomputable section
namespace HilbertQuarter.Mesh

private theorem nat_denominator {a b : ℝ} (hb : 0 < b) :
    ∃ n : ℕ, 0 < n ∧ a / (n : ℝ) ≤ b := by
  obtain ⟨s, hs⟩ := exists_nat_ge (a / b)
  let n := s + 1
  have hn : 0 < n := Nat.succ_pos s
  have hsn : (s : ℝ) ≤ n := by exact_mod_cast Nat.le_succ s
  refine ⟨n, hn, (div_le_iff₀ (Nat.cast_pos.mpr hn)).2 ?_⟩
  exact ((div_le_iff₀ hb).mp (hs.trans hsn)).trans_eq (mul_comm _ _)

private theorem dyadic_ge (x : ℝ) : ∃ ℓ : ℕ, x ≤ (2 : ℝ) ^ ℓ := by
  obtain ⟨ℓ, hℓ⟩ := exists_nat_ge x
  exact ⟨ℓ, hℓ.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := ℓ)).le)⟩

/-- The cap is chosen before the positive chart supplies its tolerances. -/
theorem central_parent_bound {M β : ℝ} (hβ : 0 < β) :
    ∃ B : ℝ, 1 ≤ B ∧ M / B ≤ β / 3 := by
  obtain ⟨b, hpos, hb⟩ := nat_denominator (a := M) (by positivity : 0 < β / 3)
  exact ⟨b, by exact_mod_cast hpos, hb⟩

structure CentralKnobs (m T K₀ : ℕ) (M B β κ δ : ℝ) where
  ℓ : ℕ
  η : ℝ
  j₀ : ℕ
  J : ℕ
  r : ℕ
  children : 5 ≤ 2 ^ ℓ
  childTolerance : K₀ ≤ 2 ^ ℓ
  positiveB : 0 < B
  positiveη : 0 < η
  positiveJ : 0 < J
  positiver : 0 < r
  loss : M / B + ((2 : ℝ) ^ ℓ) ^ m / detection B η * (M / J) +
    (4 * (m : ℝ)) / (2 : ℝ) ^ ℓ ≤ β
  fit : (m : ℝ) * (η + (3 * B + η) / (2 : ℝ) ^ ℓ) ≤ κ
  relativeRoot : (2 : ℝ) ^ (2 * T + 1) / ((2 : ℝ) ^ ℓ) ^ j₀ ≤ δ
  rounding : 1 / (r : ℝ) ≤ κ

/-- The choices of depth, refinement factor and rounding are uniform in the
actual scale and in the height function. -/
theorem central_knobs (m T K₀ : ℕ) {M B β κ δ : ℝ}
    (hB : 0 < B) (hβ : 0 < β) (hκ : 0 < κ) (hδ : 0 < δ) (hMB : M / B ≤ β / 3) :
    Nonempty (CentralKnobs m T K₀ M B β κ δ) := by
  let η := κ / (4 * ((m : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hmη : (m : ℝ) * η ≤ κ / 4 := by
    have h : ((m : ℝ) + 1) * η = κ / 4 := by dsimp [η]; field_simp
    linarith only [h, hη.le]
  let target := max (max 5 (K₀ : ℝ))
    (max ((4 * (m : ℝ)) / (β / 3)) (((m : ℝ) * (3 * B + η)) / (κ / 2)))
  obtain ⟨ℓ, hℓ⟩ := dyadic_ge target
  let k := (2 : ℝ) ^ ℓ
  have hk : 0 < k := by dsimp [k]; positivity
  have htarget : target ≤ k := hℓ
  have h5 : 5 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans htarget)
  have hK : (K₀ : ℝ) ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans htarget)
  have hstrip : (4 * (m : ℝ)) / k ≤ β / 3 := by
    apply (div_le_iff₀ hk).2
    have h := (le_max_left ((4 * (m : ℝ)) / (β / 3))
      (((m : ℝ) * (3 * B + η)) / (κ / 2))).trans ((le_max_right _ _).trans htarget)
    exact ((div_le_iff₀ (by positivity : 0 < β / 3)).mp h).trans_eq (mul_comm _ _)
  have hfit : (m : ℝ) * ((3 * B + η) / k) ≤ κ / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hk).2
    have h := (le_max_right ((4 * (m : ℝ)) / (β / 3))
      (((m : ℝ) * (3 * B + η)) / (κ / 2))).trans ((le_max_right _ _).trans htarget)
    exact ((div_le_iff₀ (by positivity : 0 < κ / 2)).mp h).trans_eq (mul_comm _ _)
  obtain ⟨J, hJ, hJerr⟩ := nat_denominator
    (a := (k ^ m / detection B η) * M) (by positivity : 0 < β / 3)
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge ((2 : ℝ) ^ (2 * T + 1) / δ)
  have hjk : (j₀ : ℝ) ≤ k ^ j₀ := by
    have hj₂ : (j₀ : ℝ) ≤ (2 : ℝ) ^ j₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := j₀)).le
    exact hj₂.trans (pow_le_pow_left₀ (by norm_num) ((by norm_num : (2 : ℝ) ≤ 5).trans h5) _)
  have hjratio : (2 : ℝ) ^ (2 * T + 1) / k ^ j₀ ≤ δ := by
    apply (div_le_iff₀ (pow_pos hk _)).2
    exact ((div_le_iff₀ hδ).mp (hj₀.trans hjk)).trans_eq (mul_comm _ _)
  obtain ⟨r, hr, hrad⟩ := nat_denominator (a := 1) hκ
  refine ⟨⟨ℓ, η, j₀, J, r,
    by exact_mod_cast (show (5 : ℝ) ≤ (2 : ℝ) ^ ℓ from h5),
    by exact_mod_cast (show (K₀ : ℝ) ≤ (2 : ℝ) ^ ℓ from hK),
    hB, hη, hJ, hr, ?_, ?_, hjratio, hrad⟩⟩
  · have he : (k ^ m / detection B η) * (M / J) ≤ β / 3 := by
      rw [← mul_div_assoc]
      exact hJerr
    change M / B + (k ^ m / detection B η) * (M / J) + 4 * (m : ℝ) / k ≤ β
    linarith only [hMB, he, hstrip]
  · change (m : ℝ) * (η + (3 * B + η) / k) ≤ κ
    rw [mul_add]
    linarith only [hmη, hfit, hκ.le]

namespace CentralKnobs
variable {m T K₀ : ℕ} {M B β κ δ : ℝ} (C : CentralKnobs m T K₀ M B β κ δ)

theorem child_le (w : ℕ) (hK₀ : 0 < K₀) :
    (w : ℝ) ≤ (((2 ^ C.ℓ) * w : ℕ) : ℝ) / K₀ := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hK₀)).2
  rw [mul_comm]
  exact_mod_cast Nat.mul_le_mul_right w C.childTolerance

theorem error_le (w : ℕ) :
    (m : ℝ) * ((2 : ℝ) ^ C.ℓ * w * C.η + w * (3 * B + C.η)) ≤
      κ * (((2 ^ C.ℓ) * w : ℕ) : ℝ) := by
  have hk : (0 : ℝ) < (2 : ℝ) ^ C.ℓ := by positivity
  have h := mul_le_mul_of_nonneg_right C.fit (show (0 : ℝ) ≤ (2 : ℝ) ^ C.ℓ * w by positivity)
  convert h using 1
  · field_simp
  · push_cast
    rfl

theorem radius_le {w ρ : ℕ} (hρ : C.r * ρ ≤ w) :
    (ρ : ℝ) ≤ (((2 ^ C.ℓ) * w : ℕ) : ℝ) / C.r ∧
      (ρ : ℝ) ≤ κ * (((2 ^ C.ℓ) * w : ℕ) : ℝ) := by
  have hkw : w ≤ (2 ^ C.ℓ) * w := Nat.le_mul_of_pos_left w (by positivity)
  have h : (ρ : ℝ) ≤ (((2 ^ C.ℓ) * w : ℕ) : ℝ) / C.r :=
    (le_div_iff₀ (Nat.cast_pos.mpr C.positiver)).2 (by
      rw [mul_comm]
      exact_mod_cast hρ.trans hkw)
  refine ⟨h, h.trans ?_⟩
  rw [div_eq_mul_one_div, mul_comm _ (1 / (C.r : ℝ))]
  exact mul_le_mul_of_nonneg_right C.rounding (by positivity)

theorem relative_le {j : ℕ} (hj : C.j₀ ≤ j) :
    (2 : ℝ) ^ (2 * T + 1) / (2 : ℝ) ^ (C.ℓ * j) ≤ δ := by
  rw [pow_mul]
  have hk₁ : (1 : ℝ) ≤ (2 : ℝ) ^ C.ℓ := one_le_pow₀ (by norm_num)
  have hk₀ : (0 : ℝ) < (2 : ℝ) ^ C.ℓ := by positivity
  exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hk₀ _)
    (pow_le_pow_right₀ hk₁ hj)).trans C.relativeRoot

end CentralKnobs

def flatCharge (m : ℕ) (μ : ℝ) (P ρ : ℕ) (err : ℝ) : ℝ :=
  err + ρ + (m : ℝ) * ((ρ : ℝ) * μ) + err + (m : ℝ) * ((P : ℝ) * μ)

def flatRadius (m : ℕ) (μ : ℝ) (P ρ : ℕ) (err : ℝ) : ℕ :=
  ⌈flatCharge m μ P ρ err⌉₊

structure CentralFlatScales (m : ℕ) (ε : ℝ) where
  μ : ℝ
  κ : ℝ
  P₀ : ℕ
  positiveμ : 0 < μ
  unitμ : μ ≤ 1
  positiveκ : 0 < κ
  choose : ∀ {P ρ : ℕ} {err : ℝ},
    P₀ ≤ P → 0 ≤ err → err ≤ κ * (P : ℝ) → (ρ : ℝ) ≤ κ * (P : ℝ) →
    let R := flatRadius m μ P ρ err
    flatCharge m μ P ρ err ≤ (R : ℝ) ∧ 2 * R + 1 ≤ P ∧
      centralFactor m * (((2 * R + 1 : ℕ) : ℝ) / P) ≤ ε

/-- The integer ceiling contributes at most three units to the full
vertical width. The scale threshold absorbs these units uniformly. -/
theorem central_flat_scales (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (CentralFlatScales m ε) := by
  let C := centralFactor m
  have hC : 0 < C := by unfold C centralFactor rectangleFactor; positivity
  let t := min 1 (ε / C)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htε : C * t ≤ ε := by
    have h := (le_div_iff₀ hC).mp (min_le_right (1 : ℝ) (ε / C))
    linarith only [h]
  let a := t / (16 * ((m : ℝ) + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have heq : ((m : ℝ) + 1) * a = t / 16 := by dsimp [a]; field_simp
  have hma : (m : ℝ) * a ≤ t / 16 := by linarith only [heq, ha.le]
  have ha' : a ≤ t / 16 := by linarith only [heq, mul_nonneg (Nat.cast_nonneg m) ha.le]
  have ha₁ : a ≤ 1 := by linarith only [ha', ht₁]
  obtain ⟨P₀,hP₀⟩ := exists_nat_ge (6/t)
  refine ⟨⟨a, a, P₀, ha, ha₁, ha, ?_⟩⟩
  intro P ρ err hP herr he hρ
  let R := flatRadius m a P ρ err
  have hP' : 6 / t ≤ (P : ℝ) := hP₀.trans (by exact_mod_cast hP)
  have hPpos : (0 : ℝ) < P := (by positivity : 0 < 6 / t).trans_le hP'
  have hscale : 6 ≤ t * (P : ℝ) := ((div_le_iff₀ ht).mp hP').trans_eq (mul_comm _ _)
  have hρcost : (ρ : ℝ) + (m : ℝ) * (ρ * a) ≤ (t / 16) * (P : ℝ) := calc
    _ = (1 + (m : ℝ) * a) * ρ := by ring
    _ ≤ ((m : ℝ) + 1) * ρ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := mul_le_mul_of_nonneg_left ha₁ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    _ ≤ ((m : ℝ) + 1) * (a * (P : ℝ)) := mul_le_mul_of_nonneg_left hρ (by positivity)
    _ = _ := by rw [← mul_assoc, heq]
  have hE : err ≤ (t / 16) * (P : ℝ) := he.trans (mul_le_mul_of_nonneg_right ha' hPpos.le)
  have hfit : (m : ℝ) * ((P : ℝ) * a) ≤ (t / 16) * (P : ℝ) := calc
    _ = ((m : ℝ) * a) * P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hma hPpos.le
  have hcharge : 0 ≤ flatCharge m a P ρ err := by unfold flatCharge; positivity
  have hcharge' : flatCharge m a P ρ err ≤ (t / 4) * (P : ℝ) := by
    unfold flatCharge
    linarith only [hρcost,hE,hfit]
  have hceil : (R : ℝ) < flatCharge m a P ρ err + 1 :=
    Nat.ceil_lt_add_one hcharge
  have hwidth : (((2 * R + 1 : ℕ) : ℝ)) ≤ t * (P : ℝ) := by
    push_cast
    nlinarith only [hceil, hcharge', hscale]
  change flatCharge m a P ρ err ≤ (R : ℝ) ∧ 2 * R + 1 ≤ P ∧
    C * (((2 * R + 1 : ℕ) : ℝ) / P) ≤ ε
  refine ⟨Nat.le_ceil _, ?_, ?_⟩
  · have hh : (((2 * R + 1 : ℕ) : ℝ)) ≤ P :=
      hwidth.trans (by simpa using mul_le_mul_of_nonneg_right ht₁ hPpos.le)
    exact_mod_cast hh
  · exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hPpos).2 hwidth) hC.le).trans htε

namespace CentralFlatScales
variable {U : Type} [Fintype U] [DecidableEq U] {m e n k j w : ℕ}
  {s : Finset (Box.Idx U e n)} {u : U ≃ Fin (m + 1)} {g : Point (Fin m) → ℕ}
  {ε : ℝ} (A : CentralFlatScales m ε)

omit [Fintype U] [DecidableEq U] in
theorem choose_ready (T : CentralReady u s g k j w)
    (hP : A.P₀ ≤ k * w) (herr : 0 ≤ T.err) (he : T.err ≤ A.κ * ((k * w : ℕ) : ℝ))
    (hρ : (T.radius : ℝ) ≤ A.κ * ((k * w : ℕ) : ℝ)) :
    ∃ R : ℕ, T.stripRadius A.μ + T.err + (m : ℝ) * (((k * w : ℕ) : ℝ) * A.μ) ≤ R ∧
      2 * R + 1 ≤ k * w ∧ centralFactor m * (((2 * R + 1 : ℕ) : ℝ) / (k * w : ℕ)) ≤ ε := by
  exact ⟨flatRadius m A.μ (k * w) T.radius T.err, A.choose hP herr he hρ⟩

end CentralFlatScales
theorem rounding_width_le_three {w ρ : ℕ} (hw : 0 < w) (hρ : ρ ≤ w) :
    (2 * (ρ : ℝ) + 1) / w ≤ 3 := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hw₁ : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hρ' : (ρ : ℝ) ≤ w := by exact_mod_cast hρ
  exact (div_le_iff₀ hw').2 (by linarith only [hw₁, hρ'])

/-- A fixed loss fraction controls the entire exceptional contribution
once the normalized height range and rounding are bounded. -/
theorem central_bad_tolerance (m : ℕ) {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      ∀ {padding height : ℝ}, padding ≤ 3 → height ≤ H →
        centralFactor m * Real.sqrt β *
          Real.sqrt (β * (1 + padding) + (m : ℝ) * (3 * height)) ≤ ε := by
  let C := centralFactor m
  have hC : 0 < C := by unfold C centralFactor rectangleFactor; positivity
  let L := 4 + (m : ℝ) * (3 * H)
  have hL : 0 < L := by dsimp [L]; positivity
  let t := ε / (C * Real.sqrt L)
  have hS : 0 < Real.sqrt L := Real.sqrt_pos_of_pos hL
  have ht : 0 < t := by dsimp [t]; positivity
  let β := min 1 (t ^ 2)
  have hβ : 0 < β := lt_min (by norm_num) (pow_pos ht _)
  have hβ₁ : β ≤ 1 := min_le_left _ _
  refine ⟨β, hβ, hβ₁, fun {padding height} hp hh => ?_⟩
  have hsq : Real.sqrt β ≤ t := calc
    _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (min_le_right 1 (t ^ 2))
    _ = _ := Real.sqrt_sq ht.le
  have hinn : β * (1 + padding) + (m : ℝ) * (3 * height) ≤ L := by
    have h₁ : β * (1 + padding) ≤ 4 := calc
      _ ≤ β * 4 := mul_le_mul_of_nonneg_left (by linarith only [hp]) hβ.le
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hβ₁ (by norm_num : (0 : ℝ) ≤ 4)
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    unfold L
    linarith only [h₁, h₂]
  calc
    _ ≤ C * t * Real.sqrt L :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq hC.le) (Real.sqrt_le_sqrt hinn)
        (Real.sqrt_nonneg _) (mul_nonneg hC.le ht.le)
    _ = _ := by dsimp [t]; field_simp

end HilbertQuarter.Mesh
