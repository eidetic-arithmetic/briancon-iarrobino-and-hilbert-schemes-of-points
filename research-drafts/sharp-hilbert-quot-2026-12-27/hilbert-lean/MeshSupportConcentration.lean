import MeshSupportMoving
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Concentration from a sharp local support bound

For exponent at least one, the sum of local powers is controlled by
the largest length to the excess exponent. The geometric application
uses the actual support decomposition of the original chart.
-/

noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.MeshSupport
open Module ChartPoints MatrixChart Monomial Jets ChartRing Parameters
attribute [local instance] varType

theorem sum_support_cost {I : Type} [Fintype I] (v : I → ℕ) (y : I → ℝ) {N : ℕ}
    {α A C M : ℝ} (hα : 1 ≤ α) (hA : 0 ≤ A) (hvol : ∑ i, v i = N)
    (hsize : ∀ i, (v i : ℝ) ≤ M)
    (hlocal : ∀ i, y i ≤ A * (v i : ℝ) ^ α + C * (v i : ℝ)) :
    (∑ i, y i) ≤ A * (N : ℝ) * M ^ (α - 1) + C * (N : ℝ) := by
  have hp (i : I) : (v i : ℝ) ^ α ≤ (v i : ℝ) * M ^ (α - 1) := by
    by_cases hz : v i = 0
    · simp [hz, Real.zero_rpow (by linarith : α ≠ 0)]
    · have hv : (0 : ℝ) < v i := by exact_mod_cast Nat.pos_of_ne_zero hz
      rw [show α = 1 + (α - 1) by ring, Real.rpow_add hv, Real.rpow_one]
      rw [show (1 + (α - 1) - 1 : ℝ) = α - 1 by ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv.le (hsize i) (sub_nonneg.mpr hα)) hv.le
  have hvol' : (∑ i, (v i : ℝ)) = N := by exact_mod_cast hvol
  calc
    _ ≤ ∑ i, (A * ((v i : ℝ) * M ^ (α - 1)) + C * (v i : ℝ)) :=
      Finset.sum_le_sum fun i _ => (hlocal i).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hp i) hA) le_rfl)
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hvol', mul_assoc]

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {m e n : ℕ} {L : Frame m e} [Finite (Col L)] {x : Cell L → F}

/-- A chart above the stated dimension threshold has a geometric local
summand of length greater than `(1-ε)n`. The linear term in the local
upper bound can account for small support lengths. -/
theorem chart_concentration_map (hL : Valid L n)
    (hx : Normal L n false (ops L x) (generators L x))
    (D : ℕ → ℕ) (hpunct : ∀ v, topologicalKrullDim (QuotScheme.scheme K true m e v) ≤ ↑(D v))
    {α A C ε : ℝ} (hα : 1 ≤ α) (hA : 0 ≤ A)
    (hlocal : ∀ v : ℕ, (D v : ℝ) ≤ A * (v : ℝ) ^ α + C * (v : ℝ))
    (hnear : A * (n : ℝ) * ((1 - ε) * (n : ℝ)) ^ (α - 1) +
      (C + (m + 1 : ℕ)) * (n : ℝ) < ((count K x).toNat : ℝ)) :
    ∃ (G : Type) (_ : Field G) (_ : IsAlgClosed G) (_ : Algebra K G)
      (_ : Algebra F G) (_ : IsScalarTower K F G) (_ : Algebra.IsAlgebraic F G)
      (z : Cell L → G) (p : Point (ops L z)),
      z = algebraMap F G ∘ x ∧
      Normal L n false (ops L z) (generators L z) ∧ count K z = count K x ∧
      (1 - ε) * (n : ℝ) < (finrank G (block (ops L z) p) : ℝ) := by
  obtain ⟨G,_,_,_,_,_,_,z,hzmap,hz,hcount⟩ := algebraic_closure_chart_map (K := K) hL hx
  let T := ops L z
  let : Fintype (Point T) := pointType T hz.1
  let v (p : Point T) := finrank G (block T p)
  have hdim : finrank G (Space L G) = n := by
    let _ := colType L hL
    exact (finrank_pi (R := G) (ι := Col L)).trans (col_card L hL)
  obtain ⟨Q,hQ,y,hyn,hvol,hcost⟩ := chart_support_overhead (K := K) hL hz
  have hvn : Fintype.card (Point T) ≤ n := (points_card_le T hz.1).trans_eq hdim
  have hy (p : Point T) : count K (y p) ≤ ↑(D (v p)) := by
    let _ := colType (Q p) (hQ p)
    exact (QuotScheme.upper_iff K true m e (v p) (D (v p))).1 (hpunct (v p))
      (Q p) (hQ p) G (y p) (hyn p)
  have hbudget : count K z ≤ ↑((m+1) * n + ∑ p, D (v p)) := by
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    exact hcost.trans (add_le_add (by exact_mod_cast Nat.mul_le_mul_left (m+1) hvn)
      (Finset.sum_le_sum fun p _ => hy p))
  have hbudgetNat : (count K x).toNat ≤ (m+1) * n + ∑ p, D (v p) := by
    rw [← hcount]
    simpa only [Cardinal.toNat_natCast] using Cardinal.toNat_le_toNat hbudget Cardinal.natCast_lt_aleph0
  have hbudgetR : ((count K x).toNat : ℝ) ≤ (m + 1 : ℕ) * (n : ℝ) + ∑ p, (D (v p) : ℝ) := by
    exact_mod_cast hbudgetNat
  by_contra! hsmall
  have hs (p : Point T) : (v p : ℝ) ≤ (1 - ε) * (n : ℝ) :=
    hsmall G inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      z p hzmap hz hcount
  have hsum := sum_support_cost v (fun p => (D (v p) : ℝ)) hα hA hvol hs (fun p => hlocal (v p))
  linarith

theorem chart_concentration (hL : Valid L n)
    (hx : Normal L n false (ops L x) (generators L x))
    (D : ℕ → ℕ) (hpunct : ∀ v, topologicalKrullDim (QuotScheme.scheme K true m e v) ≤ ↑(D v))
    {α A C ε : ℝ} (hα : 1 ≤ α) (hA : 0 ≤ A)
    (hlocal : ∀ v : ℕ, (D v : ℝ) ≤ A * (v : ℝ) ^ α + C * (v : ℝ))
    (hnear : A * (n : ℝ) * ((1 - ε) * (n : ℝ)) ^ (α - 1) +
      (C + (m + 1 : ℕ)) * (n : ℝ) < ((count K x).toNat : ℝ)) :
    ∃ (G : Type) (_ : Field G) (_ : IsAlgClosed G) (_ : Algebra K G)
      (z : Cell L → G) (p : Point (ops L z)),
      Normal L n false (ops L z) (generators L z) ∧ count K z = count K x ∧
      (1 - ε) * (n : ℝ) < (finrank G (block (ops L z) p) : ℝ) := by
  obtain ⟨G,_,_,_,_,_,_,z,p,_,hz,hc,hv⟩ := chart_concentration_map hL hx D hpunct hα hA hlocal hnear
  exact ⟨G,inferInstance,inferInstance,inferInstance,z,p,hz,hc,hv⟩

end HilbertQuarter.MeshSupport
