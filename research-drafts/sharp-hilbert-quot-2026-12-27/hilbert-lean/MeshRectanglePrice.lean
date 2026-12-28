import MeshMass
import MeshRectangles

/-!
# The mass of rectangular labels

All copies in a rectangular label have denominator one and one
assignment. Their exact mass and a longest-sides estimate follow.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators
open Branch

theorem mass_const_unit {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)
    (b : Slope) (hb : b.d = 1) (side : Bool) :
    mass (fun _ => b) (fun _ => side) s = s.card * Real.sqrt b.a := by
  have he : sqMass (fun _ => b) (fun _ => side) s = s.card ^ 2 * b.a := by
    simp [sqMass, Slope.fee, Slope.hit, error, hb, pow_two, mul_assoc]
  unfold mass
  rw [he, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

variable {U : Type} [Fintype U] [DecidableEq U]

def rectanglePrice (width : U → ℕ) (j k : U) : ℝ :=
  (boxCopies width j : ℝ) * Real.sqrt (boxSlope width j k).a

omit [Fintype U] in
def rectangleFactor (r : ℕ) : ℝ := (1 + 2 * (r : ℝ)) ^ (r - 1)

theorem rectanglePrice_eq_mass (width : U → ℕ) (j k : U) :
    rectanglePrice width j k =
      mass (fun _ : Fin (boxCopies width j) => boxSlope width j k)
        (fun _ => false) Finset.univ := by
  rw [mass_const_unit _ _ rfl]
  simp [rectanglePrice]

theorem card_subtype_ne (j : U) : Fintype.card {i : U // i ≠ j} = Fintype.card U - 1 := by
  have h := Fintype.card_congr (Equiv.optionSubtypeNe j)
  rw [Fintype.card_option] at h
  omega

theorem boxCopies_cast (width : U → ℕ) (j : U) :
    (boxCopies width j : ℝ) =
      rectangleFactor (Fintype.card U) * ∏ i : {i : U // i ≠ j}, (width i : ℝ) := by
  simp [boxCopies, Finset.prod_mul_distrib, rectangleFactor]

theorem rectanglePrice_le (width : U → ℕ) {j k : U}
    (hw : ∀ i, 0 < width i) (hmax : width k ≤ width j) :
    rectanglePrice width j k ≤
      (rectangleFactor (Fintype.card U) * Real.sqrt 2) * (∏ i, (width i : ℝ)) /
        Real.sqrt ((width j : ℝ) * width k) := by
  let P : ℝ := Real.sqrt ((width j : ℝ) * width k)
  have hwj : (0 : ℝ) < width j := by exact_mod_cast hw j
  have hwk : (0 : ℝ) < width k := by exact_mod_cast hw k
  have hP : 0 < P := by dsimp [P]; positivity
  have hs : ((boxSlope width j k).a : ℝ) * width k ≤ 2 * width j := by
    exact_mod_cast (weighted_side width (hw k) hmax).2
  have hstep : Real.sqrt ((boxSlope width j k).a : ℝ) * P ≤ Real.sqrt 2 * width j := calc
    _ = Real.sqrt (((boxSlope width j k).a : ℝ) * ((width j : ℝ) * width k)) := by
      rw [Real.sqrt_mul (by positivity)]
    _ ≤ Real.sqrt (2 * ((width j : ℝ) ^ 2)) := by
      apply Real.sqrt_le_sqrt
      calc
        _ = (((boxSlope width j k).a : ℝ) * width k) * width j := by ring
        _ ≤ (2 * (width j : ℝ)) * width j := mul_le_mul_of_nonneg_right hs hwj.le
        _ = _ := by ring
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hwj.le]
  apply (le_div_iff₀ hP).2
  rw [rectanglePrice, mul_assoc, boxCopies_cast,
    Fintype.prod_eq_mul_prod_subtype_ne (fun i => (width i : ℝ)) j]
  calc
    _ ≤ (rectangleFactor (Fintype.card U) * ∏ i : {i : U // i ≠ j}, (width i : ℝ)) *
        (Real.sqrt 2 * width j) := by
      apply mul_le_mul_of_nonneg_left hstep
      exact mul_nonneg (by unfold rectangleFactor; positivity)
        (Finset.prod_nonneg fun i _ => Nat.cast_nonneg (width i))
    _ = _ := by ring

/-- In a cylinder with at least two horizontal directions, the price
is linear in its vertical width whenever that width fits in one side. -/
theorem cylinderPrice (width : U → ℕ) {v i₁ i₂ : U}
    (h₁ : i₁ ≠ v) (h₂ : i₂ ≠ v) (hd : i₁ ≠ i₂) {L V : ℕ} (hL : 0 < L) (hV : 0 < V)
    (hv : width v = V) (hh : ∀ i, i ≠ v → width i = L) :
    let C := rectangleFactor (Fintype.card U) * Real.sqrt 2
    let base := (L : ℝ) ^ (Fintype.card U - 1)
    ∃ j k, j ≠ k ∧ (∀ i, width i ≤ width j) ∧
      rectanglePrice width j k ≤ C * base * Real.sqrt (1 + (V : ℝ) / L) ∧
      (V ≤ L → rectanglePrice width j k ≤ C * base * ((V : ℝ) / L)) := by
  intro C base
  have hw (i : U) : 0 < width i := by
    by_cases h : i = v
    · subst i; simpa [hv] using hV
    · simpa [hh i h] using hL
  have hprod : (∏ i, (width i : ℝ)) = V * base := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i => (width i : ℝ)) v, hv]
    congr 1
    calc
      _ = ∏ _ : {i : U // i ≠ v}, (L : ℝ) :=
        Finset.prod_congr rfl fun i _ => by rw [hh _ i.property]
      _ = _ := by simp [base]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have hcoef : 0 ≤ C * base := by dsimp [C, base, rectangleFactor]; positivity
  have hwidth : ∀ i, width i ≤ max L V := by
    intro i
    by_cases h : i = v
    · subst i; rw [hv]; exact le_max_right _ _
    · rw [hh i h]; exact le_max_left _ _
  by_cases hVL : V ≤ L
  · have hb : rectanglePrice width i₁ i₂ ≤ C * base * ((V : ℝ) / L) := by
      have he := rectanglePrice_le width (j := i₁) (k := i₂) hw
        (by rw [hh i₁ h₁, hh i₂ h₂])
      rw [hprod, hh i₁ h₁, hh i₂ h₂, Real.sqrt_mul_self hLr.le] at he
      convert he using 1
      change C * base * ((V : ℝ) / L) = C * ((V : ℝ) * base) / L
      ring
    refine ⟨i₁, i₂, hd, ?_, hb.trans ?_, fun _ => hb⟩
    · intro i
      simpa [max_eq_left hVL, hh i₁ h₁] using hwidth i
    · apply mul_le_mul_of_nonneg_left _ hcoef
      have hone : (V : ℝ) / L ≤ 1 := (div_le_one hLr).2 (by exact_mod_cast hVL)
      exact hone.trans (by
        simpa only [Real.sqrt_one] using
          Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + (V : ℝ) / L from
            le_add_of_nonneg_right (div_nonneg hVr.le hLr.le)))
  · have he := rectanglePrice_le width (j := v) (k := i₁) hw
      (by rw [hv, hh i₁ h₁]; omega)
    rw [hprod, hv, hh i₁ h₁] at he
    have hratio : (V : ℝ) / Real.sqrt ((V : ℝ) * L) = Real.sqrt ((V : ℝ) / L) := by
      rw [Real.sqrt_div hVr.le, Real.sqrt_mul hVr.le]
      have hhV : Real.sqrt (V : ℝ) ≠ 0 := (Real.sqrt_pos.2 hVr).ne'
      have hhL : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.2 hLr).ne'
      field_simp
      rw [Real.sq_sqrt hVr.le]
    refine ⟨v, i₁, h₁.symm, ?_, he.trans ?_, fun h => (hVL h).elim⟩
    · intro i
      simpa [max_eq_right (le_of_not_ge hVL), hv] using hwidth i
    · change C * ((V : ℝ) * base) / Real.sqrt ((V : ℝ) * L) ≤ _
      rw [show C * ((V : ℝ) * base) / Real.sqrt ((V : ℝ) * L) =
        C * base * ((V : ℝ) / Real.sqrt ((V : ℝ) * L)) by ring, hratio]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hcoef

end HilbertQuarter.Mesh
