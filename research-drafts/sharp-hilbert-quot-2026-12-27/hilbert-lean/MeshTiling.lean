import MeshInterior
import Mathlib.Analysis.Real.Sqrt

/-!
# The common grid of a refinement level

A path of child labels is equivalent to the coordinate address in the
full grid of that level. This lets all discarded strips be charged on
one grid rather than by separate range estimates for their parents.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators

variable {ι : Type*}

def pathEquiv (k : ℕ) : (j : ℕ) → (Fin j → Digit ι k) ≃ Digit ι (k ^ j)
  | 0 => {
      toFun := fun _ _ => ⟨0, by simp⟩
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := fun d => funext fun i => Fin.ext (by have := (d i).isLt; simp_all) }
  | j + 1 =>
      ((Fin.snocEquiv (fun _ : Fin (j + 1) => Digit ι k)).symm.trans
        (Equiv.prodComm (Digit ι k) (Fin j → Digit ι k))).trans
        ((Equiv.prodCongr (pathEquiv k j) (Equiv.refl _)).trans (cubeEquiv (k ^ j) k))

theorem pathEquiv_snoc (k j : ℕ) (p : Fin j → Digit ι k) (d : Digit ι k) (i : ι) :
    (pathEquiv k (j + 1) (Fin.snoc p d) i : ℕ) = (d i : ℕ) + k * (pathEquiv k j p i : ℕ) := by
  have h : (Fin.snocEquiv (fun _ : Fin (j + 1) => Digit ι k)).symm (Fin.snoc p d) = (d, p) := by
    apply (Fin.snocEquiv (fun _ : Fin (j + 1) => Digit ι k)).injective
    simp [Fin.snocEquiv]
  simp [pathEquiv, h, cubeEquiv, finProdFinEquiv]
  rfl

theorem origin_eq_child (J k L : ℕ) (a : Point ι) {j : ℕ} (hj : j ≤ J)
    (p : Fin j → Digit ι k) :
    origin J k L a j p = child (width J k L j) a (pathEquiv k j p) := by
  induction j with
  | zero =>
    funext i
    simp [origin, child, pathEquiv]
  | succ j ih =>
    have hj' : j < J := by omega
    rw [← Fin.snoc_init_self p, origin_snoc, ih hj'.le]
    funext i
    simp only [child, pathEquiv_snoc, width_split (k := k) (L := L) hj']
    ring

/-- The two child layers at each face provide a buffer for rounding. -/
def expandedBoundary {k : ℕ} (d : Digit ι k) : Prop :=
  ∃ i, (d i : ℕ) < 2 ∨ k ≤ (d i : ℕ) + 2

theorem child_rounding_inside {k w : ℕ} (a x : Point ι) (d : Digit ι k)
    (hd : ¬ expandedBoundary d) {ρ : ℕ} (hρ : ρ ≤ w)
    (hx : ∀ i, child w a d i ≤ x i ∧ x i < child w a d i + w) :
    (∀ i, a i + w ≤ x i - ρ ∧ x i - ρ + w < a i + k * w) ∧
    (∀ i, a i + w ≤ x i + ρ ∧ x i + ρ + w < a i + k * w) := by
  have hnear (i : ι) : a i + 2 * w ≤ x i ∧ x i + 2 * w < a i + k * w := by
    have hl : 2 ≤ (d i : ℕ) := le_of_not_gt fun h => hd ⟨i, Or.inl h⟩
    have hu : (d i : ℕ) + 2 < k := lt_of_not_ge fun h => hd ⟨i, Or.inr h⟩
    have hl' := Nat.mul_le_mul_right w hl
    have hu' := Nat.mul_le_mul_right w (show (d i : ℕ) + 3 ≤ k by omega)
    rw [Nat.add_mul] at hu'
    have hi := hx i
    simp only [child] at hi
    omega
  exact ⟨fun i => by have := hnear i; omega, fun i => by have := hnear i; omega⟩

variable [Fintype ι]

theorem expandedBoundaryFraction_le {k : ℕ} (hk : 4 ≤ k) :
    avg (fun d : Digit ι k => if expandedBoundary d then (1 : ℝ) else 0) ≤
      Fintype.card ι * (4 / (k : ℝ)) := by
  let first : Fin k := ⟨0, by omega⟩
  let next : Fin k := ⟨1, by omega⟩
  let prev : Fin k := ⟨k - 2, by omega⟩
  let last : Fin k := ⟨k - 1, by omega⟩
  let indicator (b t : Fin k) : ℝ := if t = b then 1 else 0
  let q (d : Digit ι k) (i : ι) : ℝ :=
    indicator first (d i) + indicator next (d i) + indicator prev (d i) + indicator last (d i)
  have hn (b t : Fin k) : 0 ≤ indicator b t := by unfold indicator; split <;> norm_num
  have hq (d : Digit ι k) (i : ι) : 0 ≤ q d i :=
    add_nonneg (add_nonneg (add_nonneg (hn _ _) (hn _ _)) (hn _ _)) (hn _ _)
  have hpoint (d : Digit ι k) : (if expandedBoundary d then (1 : ℝ) else 0) ≤ ∑ i, q d i := by
    by_cases h : expandedBoundary d
    · simp only [h, ite_true]
      obtain ⟨i, hi⟩ := h
      have hv : (d i : ℕ) = 0 ∨ (d i : ℕ) = 1 ∨ (d i : ℕ) = k - 2 ∨ (d i : ℕ) = k - 1 := by
        have := (d i).isLt
        omega
      have hiq : 1 ≤ q d i := by
        rcases hv with hh | hh | hh | hh
        · have hd : d i = first := Fin.ext hh
          have he : indicator first (d i) = 1 := ite_eq_left hd
          dsimp [q]
          linarith [hn next (d i), hn prev (d i), hn last (d i)]
        · have hd : d i = next := Fin.ext hh
          have he : indicator next (d i) = 1 := ite_eq_left hd
          dsimp [q]
          linarith [hn first (d i), hn prev (d i), hn last (d i)]
        · have hd : d i = prev := Fin.ext hh
          have he : indicator prev (d i) = 1 := ite_eq_left hd
          dsimp [q]
          linarith [hn first (d i), hn next (d i), hn last (d i)]
        · have hd : d i = last := Fin.ext hh
          have he : indicator last (d i) = 1 := ite_eq_left hd
          dsimp [q]
          linarith [hn first (d i), hn next (d i), hn prev (d i)]
      exact hiq.trans (Finset.single_le_sum (fun j _ => hq d j) (Finset.mem_univ i))
    · simp only [h, ite_false]
      exact Finset.sum_nonneg fun i _ => hq d i
  refine (avg_mono hpoint).trans_eq ?_
  have hk' : 0 < k := by omega
  have hs (i : ι) : avg (fun d => q d i) = 4 / (k : ℝ) := by
    unfold q indicator
    rw [avg_add, avg_add, avg_add, avg_digit_eq hk' i first, avg_digit_eq hk' i next,
      avg_digit_eq hk' i prev, avg_digit_eq hk' i last]
    ring
  rw [avg_sum]
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem expandedBoundaryPathFraction_le {k : ℕ} (hk : 4 ≤ k) (j : ℕ) :
    avg (fun p : Fin (j + 1) → Digit ι k =>
      if expandedBoundary (p (Fin.last j)) then (1 : ℝ) else 0) ≤
      Fintype.card ι * (4 / (k : ℝ)) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [avg_snoc]
  simp only [Fin.snoc_last, avg_const]
  exact expandedBoundaryFraction_le hk

def discardedGrid {k j : ℕ} (badParent : (Fin j → Digit ι k) → Prop) :
    Finset (Digit ι (k ^ (j + 1))) :=
  Finset.univ.filter fun d =>
    let p := (pathEquiv k (j + 1)).symm d
    badParent (Fin.init p) ∨ expandedBoundary (p (Fin.last j))

/-- Discarded children have either an exceptional parent or lie in the
rounding buffer. Both losses are paid on the full child grid. -/
theorem discardedGrid_card_le {k j : ℕ} (hk : 4 ≤ k)
    (badParent : (Fin j → Digit ι k) → Prop) :
    ((discardedGrid badParent).card : ℝ) ≤ Fintype.card (Digit ι (k ^ (j + 1))) *
      (avg (fun p => if badParent p then (1 : ℝ) else 0) + Fintype.card ι * (4 / (k : ℝ))) := by
  let q (b : Prop) [Decidable b] : ℝ :=
    if b then 1 else 0
  let I (p : Fin (j + 1) → Digit ι k) : ℝ :=
    q (badParent (Fin.init p) ∨ expandedBoundary (p (Fin.last j)))
  let I₁ (p : Fin (j + 1) → Digit ι k) : ℝ := q (badParent (Fin.init p))
  let I₂ (p : Fin (j + 1) → Digit ι k) : ℝ := q (expandedBoundary (p (Fin.last j)))
  have hI : avg I ≤ avg I₁ + avg I₂ := by
    rw [← avg_add]
    apply avg_mono
    intro p
    by_cases h : badParent (Fin.init p) <;> by_cases h' : expandedBoundary (p (Fin.last j)) <;>
      norm_num [I, I₁, I₂, q, h, h']
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hI₁ : avg I₁ = avg (fun p => if badParent p then (1 : ℝ) else 0) := by
    rw [avg_snoc]
    simp only [I₁, q, Fin.init_snoc, avg_const]
  have hI₂ : avg I₂ ≤ Fintype.card ι * (4 / (k : ℝ)) := expandedBoundaryPathFraction_le hk j
  have hcard : (Fintype.card (Digit ι (k ^ (j + 1))) : ℝ) ≠ 0 := by
    have hk' : 0 < k := by omega
    have : Nonempty (Fin (k ^ (j + 1))) := ⟨⟨0, pow_pos hk' _⟩⟩
    positivity
  have he : ((discardedGrid badParent).card : ℝ) =
      Fintype.card (Digit ι (k ^ (j + 1))) * avg I := by
    have hf := avg_equiv (pathEquiv k (j + 1)).symm I
    rw [← hf, avg, mul_div_cancel₀ _ hcard]
    simp only [I, q, discardedGrid, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
      mul_zero, add_zero]
  rw [he]
  rw [hI₁] at hI
  exact mul_le_mul_of_nonneg_left (hI.trans (add_le_add le_rfl hI₂)) (by positivity)

def discardedFraction {k j : ℕ} (badParent : (Fin j → Digit ι k) → Prop) : ℝ :=
  avg (fun p => if badParent p then 1 else 0)

theorem discardedGrid_loss_le {k j : ℕ} (hk : 4 ≤ k)
    (badParent : (Fin j → Digit ι k) → Prop) :
    ((discardedGrid badParent).card : ℝ) ≤ ((k : ℝ) ^ (j + 1)) ^ Fintype.card ι *
      (discardedFraction badParent + Fintype.card ι * (4 / (k : ℝ))) := by
  simpa [discardedFraction, Digit] using discardedGrid_card_le hk badParent

theorem discardedFraction_unstable {k j : ℕ} (S : SlopeFamily ℝ (Digit ι k) ι) (B η : ℝ) :
    discardedFraction (fun p => ¬ stable S B η j p) = unstableFraction S B η j := by
  unfold discardedFraction unstableFraction
  congr 1
  funext p
  by_cases h : stable S B η j p <;> simp [h]

end HilbertQuarter.Mesh
