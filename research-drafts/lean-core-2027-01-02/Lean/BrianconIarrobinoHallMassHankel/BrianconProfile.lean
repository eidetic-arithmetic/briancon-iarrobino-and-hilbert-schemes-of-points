import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Part I: The Briançon–Iarrobino Sharp Profile Inequality (`BrianconProfile`)

This module formalizes the core numerical, analytic, and combinatorial engine of Part I
(Sections 1–5) of *The Briançon–Iarrobino Conjecture, Hall Mass of Line-Separated Modules,
and Hankel Moments of Gorenstein Hilbert Schemes*:

- Simplicial polynomials `binPoly j x = F_j(x) = x(x+1)⋯(x+j-1)/j!` (Section 1): Pascal identity,
  binomial value on positive integers, positivity, strict monotonicity, and sign on `(-1, 0]`
  (used in Lemma 3.2).
- Exact root-interlacing factorization of `F_m'`, log-concavity of `F_m'`, antitone derivative
  ratio `f'(F_m(x)) = 1 + F_m'(x+1)/F_m'(x)`, concavity tangent inequality for `f`, and strict
  monotonicity of `x ↦ f'(F_m(x)) F_{m+1}(x)` on `(0, ∞)` (Lemma 4.3).
- Weighted first variation at the simplex: exact ratio `Y_1(X_{-1} - X_1)/(X_0 X_1) ≥ 1`,
  antitonicity of `(c_t^*)_{1 ≤ t ≤ k}`, and strict positivity `∑ w_t c_t^* > 0`
  (Lemma 4.2, eq. (11)).
- Normalized deficit monotonicity via Cauchy's mean value theorem, weighted Chebyshev sum
  inequality, and the **full machine-checked proof of the Sharp Profile Inequality**
  (Theorem 4.1, eq. (10)), including the exact uniqueness characterization `x_t = (k - t + 1)_+`.
- Strict per-unit-length bound for smaller lengths `0 < n' < F_r(k)`, strict monotonicity of
  `F_{r-1}(k) F_{r-1}(k+1) / F_r(k)` in `k ≥ 1` (Section 5), and exact low-dimensional checks.
-/

open scoped BigOperators
open Finset Polynomial

namespace BrianconIarrobinoHallMassHankel

/-! ### Elementary real-product and double-sum helpers -/

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    have hih := ih hfs (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)

private lemma real_prod_lt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hne : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a < g a := hfg a (Finset.mem_insert_self a s)
    have hga_pos : 0 < g a := lt_of_le_of_lt hfa hga
    by_cases hs : s.Nonempty
    · have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
      have hih := ih hs hfs (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have h1 : f a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, f i :=
        mul_le_mul_of_nonneg_right (le_of_lt hga) hps
      have h2 : g a * ∏ i ∈ s, f i < g a * ∏ i ∈ s, g i :=
        mul_lt_mul_of_pos_left hih hga_pos
      exact lt_of_le_of_lt h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simpa using hga

private lemma sum_swap_Icc (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc t N, F t s =
      ∑ s ∈ Finset.Icc 1 N, ∑ t ∈ Finset.Icc 1 s, F t s := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc1 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm1 : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc1, Finset.sum_insert hnm1, Finset.sum_insert hnm1, Finset.Icc_self, Finset.sum_singleton]
    have hinner : ∀ t ∈ Finset.Icc 1 N,
        ∑ s ∈ Finset.Icc t (N + 1), F t s = (∑ s ∈ Finset.Icc t N, F t s) + F t (N + 1) := by
      intro t ht
      have hle : t ≤ N := (Finset.mem_Icc.mp ht).2
      have hsp : Finset.Icc t (N + 1) = insert (N + 1) (Finset.Icc t N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : N + 1 ∉ Finset.Icc t N := by simp
      rw [hsp, Finset.sum_insert hnm, add_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih, hIcc1, Finset.sum_insert hnm1]
    ring

/-! ### Simplicial polynomials `F_j` and basic identities (Sections 1 and 3) -/

/-- Simplicial polynomial `F_j(x) = x(x+1)⋯(x+j-1)/j!` (Section 1). -/
noncomputable def binPoly (j : ℕ) (x : ℝ) : ℝ :=
  (∏ i ∈ Finset.range j, (x + (i : ℝ))) / (Nat.factorial j : ℝ)

/-- Polynomial representation of `F_j` over `ℝ`. -/
noncomputable def binPolyP (j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((Nat.factorial j : ℝ)⁻¹) *
    ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C (i : ℝ))

/-- Derivative `F_j'(x)` of the simplicial polynomial `F_j`. -/
noncomputable def binPolyDeriv (j : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.derivative (binPolyP j)).eval x

/-- Profile function `φ_m(x) = f(F_m(x)) = F_m(x) + F_m(x + 1)` (Section 3, eq. (8)). -/
noncomputable def profF (m : ℕ) (x : ℝ) : ℝ :=
  binPoly m x + binPoly m (x + 1)

/-- Slope `f'(F_m(x)) = 1 + F_m'(x + 1) / F_m'(x)` (Lemma 4.3). -/
noncomputable def profFSlope (m : ℕ) (x : ℝ) : ℝ :=
  1 + binPolyDeriv m (x + 1) / binPolyDeriv m x

lemma binPoly_eq_eval (j : ℕ) (x : ℝ) : binPoly j x = (binPolyP j).eval x := by
  unfold binPoly binPolyP
  rw [eval_mul, eval_C, eval_prod, div_eq_inv_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- `F_0(x) = 1` (Section 1). -/
theorem binPoly_zero (x : ℝ) : binPoly 0 x = 1 := by
  simp [binPoly]

/-- `F_1(x) = x` (Section 1). -/
theorem binPoly_one (x : ℝ) : binPoly 1 x = x := by
  simp [binPoly]

/-- `F_2(x) = x(x + 1) / 2` (Section 1). -/
theorem binPoly_two (x : ℝ) : binPoly 2 x = x * (x + 1) / 2 := by
  simp [binPoly, Finset.prod_range_succ]

/-- Step-up recurrence `F_{j+1}(x) = F_j(x) * (x + j) / (j + 1)` (Section 1). -/
theorem binPoly_succ (j : ℕ) (x : ℝ) :
    binPoly (j + 1) x = binPoly j x * (x + (j : ℝ)) / ((j : ℝ) + 1) := by
  unfold binPoly
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have h1 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
  have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Pascal identity `F_{j+1}(x) - F_{j+1}(x - 1) = F_j(x)` for all `j : ℕ` and `x : ℝ`
(Section 1 and Lemma 3.2). -/
theorem binPoly_pascal (j : ℕ) (x : ℝ) :
    binPoly (j + 1) x - binPoly (j + 1) (x - 1) = binPoly j x := by
  unfold binPoly
  have h1 : ∏ i ∈ Finset.range (j + 1), (x + (i : ℝ)) =
      (∏ i ∈ Finset.range j, (x + (i : ℝ))) * (x + (j : ℝ)) := Finset.prod_range_succ _ _
  have h2 : ∏ i ∈ Finset.range (j + 1), (x - 1 + (i : ℝ)) =
      (x - 1) * ∏ i ∈ Finset.range j, (x + (i : ℝ)) := by
    rw [Finset.prod_range_succ']
    have hshift : ∏ k ∈ Finset.range j, (x - 1 + ((k + 1 : ℕ) : ℝ)) =
        ∏ k ∈ Finset.range j, (x + (k : ℝ)) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hshift]
    ring
  rw [h1, h2, Nat.factorial_succ]
  have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := by positivity
  push_cast at hne ⊢
  field_simp [hne, hfac]
  ring

/-- On positive integers `k ≥ 1`, `F_j(k) = choose (k + j - 1) j` (Section 1). -/
theorem binPoly_nat_eq_choose (j k : ℕ) (hk : 1 ≤ k) :
    binPoly j (k : ℝ) = (Nat.choose (k + j - 1) j : ℝ) := by
  induction j generalizing k with
  | zero =>
    simp [binPoly]
  | succ j ih =>
    rw [binPoly_succ, ih k hk]
    have hnat : Nat.choose (k + j - 1) j * (k + j) =
        Nat.choose (k + j) (j + 1) * (j + 1) := by
      have h1 : k + j = (k + j - 1) + 1 := by omega
      have h2 := Nat.add_one_mul_choose_eq (k + j - 1) j
      rw [← h1] at h2
      linarith
    have hmul : (Nat.choose (k + j - 1) j : ℝ) * ((k : ℝ) + (j : ℝ)) =
        (Nat.choose (k + j) (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast hnat
    have hsub : k + (j + 1) - 1 = k + j := by omega
    rw [hsub, hmul]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj1]

/-- Nonnegativity of `F_j(x)` on `[0, ∞)`. -/
theorem binPoly_nonneg (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ binPoly j x := by
  unfold binPoly
  apply div_nonneg
  · exact Finset.prod_nonneg fun i _ => by positivity
  · positivity

/-- Positivity of `F_j(x)` on `(0, ∞)`. -/
theorem binPoly_pos (j : ℕ) {x : ℝ} (hx : 0 < x) : 0 < binPoly j x := by
  unfold binPoly
  apply div_pos
  · exact Finset.prod_pos fun i _ => by positivity
  · positivity

/-- For `j ≥ 1`, `F_j(0) = 0`. -/
lemma binPoly_at_zero {j : ℕ} (hj : 1 ≤ j) : binPoly j 0 = 0 := by
  unfold binPoly
  have hmem : (0 : ℕ) ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  rw [Finset.prod_eq_zero hmem (by simp)]
  simp

/-- For `j ≥ 1`, `F_j` is strictly increasing on `[0, ∞)` (Section 3, Lemma 3.2). -/
theorem binPoly_strictMono {j : ℕ} (hj : 1 ≤ j) :
    StrictMonoOn (binPoly j) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold binPoly
  apply div_lt_div_of_pos_right _ (by positivity)
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  exact real_prod_lt_prod (Finset.range j) (fun i => x + (i : ℝ)) (fun i => y + (i : ℝ))
    ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun i _ => by positivity)
    (fun i _ => by linarith)

lemma binPoly_mono_le {j : ℕ} (hj : 1 ≤ j) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    binPoly j x ≤ binPoly j y :=
  (binPoly_strictMono hj).monotoneOn hx (le_trans hx hxy) hxy

lemma binPoly_lt_of_lt {j : ℕ} (hj : 1 ≤ j) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    binPoly j x < binPoly j y :=
  binPoly_strictMono hj hx (le_trans hx (le_of_lt hxy)) hxy

/-- Sign of `F_j(u)` on `(-1, 0]` for `j ≥ 1`: `F_j(u) ≤ 0` (Lemma 3.2, telescoping step). -/
theorem binPoly_neg_interval_nonpos {j : ℕ} (hj : 1 ≤ j) {u : ℝ} (hu1 : -1 < u) (hu0 : u ≤ 0) :
    binPoly j u ≤ 0 := by
  unfold binPoly
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  cases j with
  | zero => omega
  | succ k =>
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    have hprod : 0 ≤ ∏ i ∈ Finset.range k, (u + ((i + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_nonneg fun i _ => ?_
      push_cast
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hprod hu0

/-! ### Derivative, Rolle factorization, and Lemma 4.3 -/

lemma hasDerivAt_binPoly (j : ℕ) (x : ℝ) : HasDerivAt (binPoly j) (binPolyDeriv j x) x := by
  have hfun : binPoly j = fun y => (binPolyP j).eval y := funext (binPoly_eq_eval j)
  rw [hfun]
  exact (binPolyP j).hasDerivAt x

lemma hasDerivAt_prod_linear (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∏ i ∈ Finset.range m, (y + (i : ℝ)))
      (∑ i ∈ Finset.range m, ∏ k ∈ (Finset.range m).erase i, (x + (k : ℝ))) x := by
  induction m with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ m ih =>
    have hfun : (fun y : ℝ => ∏ i ∈ Finset.range (m + 1), (y + (i : ℝ))) =
        fun y : ℝ => (∏ i ∈ Finset.range m, (y + (i : ℝ))) * (y + (m : ℝ)) := by
      funext y; exact Finset.prod_range_succ _ _
    rw [hfun]
    have hlast : HasDerivAt (fun y : ℝ => y + (m : ℝ)) 1 x := by
      simpa using (hasDerivAt_id x).add_const (m : ℝ)
    convert ih.mul hlast using 1
    rw [Finset.sum_range_succ, mul_one]
    have herase_last : (Finset.range (m + 1)).erase m = Finset.range m := by
      ext k; simp only [Finset.mem_erase, Finset.mem_range]; omega
    rw [herase_last, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    have herase_i : (Finset.range (m + 1)).erase i = insert m ((Finset.range m).erase i) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
    have hnm : m ∉ (Finset.range m).erase i := by simp
    rw [herase_i, Finset.prod_insert hnm, mul_comm]

lemma binPolyDeriv_sum_formula (m : ℕ) (x : ℝ) :
    binPolyDeriv m x =
      (∑ i ∈ Finset.range m, ∏ k ∈ (Finset.range m).erase i, (x + (k : ℝ))) /
        (Nat.factorial m : ℝ) := by
  have hd1 : HasDerivAt (binPoly m) (binPolyDeriv m x) x := hasDerivAt_binPoly m x
  have hd2 : HasDerivAt (binPoly m)
      ((∑ i ∈ Finset.range m, ∏ k ∈ (Finset.range m).erase i, (x + (k : ℝ))) /
        (Nat.factorial m : ℝ)) x :=
    (hasDerivAt_prod_linear m x).div_const (Nat.factorial m : ℝ)
  exact hd1.unique hd2

lemma binPolyDeriv_div_binPoly (m : ℕ) {x : ℝ} (hx : 0 < x) :
    binPolyDeriv m x / binPoly m x = ∑ i ∈ Finset.range m, (x + (i : ℝ))⁻¹ := by
  rw [binPolyDeriv_sum_formula]
  unfold binPoly
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ hfac, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hxi : x + (i : ℝ) ≠ 0 := by positivity
  have hsplit : ∏ k ∈ Finset.range m, (x + (k : ℝ)) =
      (x + (i : ℝ)) * ∏ k ∈ (Finset.range m).erase i, (x + (k : ℝ)) :=
    (Finset.mul_prod_erase (Finset.range m) (fun k => x + (k : ℝ)) hi).symm
  rw [hsplit]
  have herase : (∏ k ∈ (Finset.range m).erase i, (x + (k : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => by positivity
  field_simp [hxi, herase]

lemma binPolyDeriv_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    0 < binPolyDeriv m x := by
  rw [binPolyDeriv_sum_formula]
  apply div_pos _ (by positivity)
  have hmem : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hterm_pos : 0 < ∏ k ∈ (Finset.range m).erase 0, (x + (k : ℝ)) := by
    refine Finset.prod_pos fun k hk => ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    linarith
  have hnonneg : ∀ i ∈ Finset.range m, 0 ≤ ∏ k ∈ (Finset.range m).erase i, (x + (k : ℝ)) :=
    fun i _ => Finset.prod_nonneg fun k _ => by positivity
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hmem)

lemma binPolyP_natDegree_leadingCoeff (m : ℕ) :
    (binPolyP m).natDegree = m ∧ (binPolyP m).leadingCoeff = ((Nat.factorial m : ℝ)⁻¹) := by
  unfold binPolyP
  have hc : ((Nat.factorial m : ℝ)⁻¹) ≠ 0 := by positivity
  have hmonic : (∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C (i : ℝ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (i : ℝ)
  have hdeg : (∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C (i : ℝ))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.range m)
        (f := fun i : ℕ => Polynomial.X + Polynomial.C (i : ℝ))
        (fun i _ => Polynomial.monic_X_add_C (i : ℝ))]
    calc ∑ i ∈ Finset.range m, (Polynomial.X + Polynomial.C (i : ℝ)).natDegree
        = ∑ _i ∈ Finset.range m, 1 := Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_add_C (i : ℝ)
      _ = m := by simp
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_C_mul hc, hdeg]
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]

/-- Exact Rolle-interlacing factorization of `F_m'`: there exist `m - 1` strictly negative roots
`ρ : Fin (m - 1) → ℝ` such that `F_m'(x) = (1/(m-1)!) ∏_i (x - ρ_i)` (Lemma 4.3). -/
lemma binPolyDeriv_neg_roots_factorization {m : ℕ} (hm : 1 ≤ m) :
    ∃ ρ : Fin (m - 1) → ℝ, (∀ i, ρ i < 0) ∧
      ∀ x : ℝ, binPolyDeriv m x =
        ((Nat.factorial (m - 1) : ℝ)⁻¹) * ∏ i : Fin (m - 1), (x - ρ i) := by
  have hroot_exists : ∀ i : Fin (m - 1), ∃ r ∈ Set.Ioo (-(i.1 + 1 : ℝ)) (-(i.1 : ℝ)),
      binPolyDeriv m r = 0 := by
    intro i
    have hlt : -(i.1 + 1 : ℝ) < -(i.1 : ℝ) := by linarith
    have hcont : ContinuousOn (binPoly m) (Set.Icc (-(i.1 + 1 : ℝ)) (-(i.1 : ℝ))) :=
      (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_binPoly m y).continuousAt).continuousOn
    have hderiv : ∀ y ∈ Set.Ioo (-(i.1 + 1 : ℝ)) (-(i.1 : ℝ)),
        HasDerivAt (binPoly m) (binPolyDeriv m y) y := fun y _ => hasDerivAt_binPoly m y
    have hval1 : binPoly m (-(i.1 + 1 : ℝ)) = 0 := by
      unfold binPoly
      have hmem : i.1 + 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      rw [Finset.prod_eq_zero hmem (by push_cast; ring)]
      simp
    have hval2 : binPoly m (-(i.1 : ℝ)) = 0 := by
      unfold binPoly
      have hmem : i.1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      rw [Finset.prod_eq_zero hmem (by ring)]
      simp
    exact exists_hasDerivAt_eq_zero hlt hcont (by rw [hval1, hval2]) hderiv
  choose ρ hρ_mem hρ_zero using hroot_exists
  refine ⟨ρ, fun i => lt_of_lt_of_le (hρ_mem i).2 (by simp), ?_⟩
  have hρ_inj : Function.Injective ρ := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (i.1 + 1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      have h2 := (hρ_mem i).1
      have h3 := (hρ_mem j).2
      linarith
    · have h1 : (j.1 + 1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      have h2 := (hρ_mem j).1
      have h3 := (hρ_mem i).2
      linarith
  set Q : Polynomial ℝ := Polynomial.derivative (binPolyP m)
  set Pprod : Polynomial ℝ := ∏ i : Fin (m - 1), (Polynomial.X - Polynomial.C (ρ i))
  have hPprod_monic : Pprod.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (ρ i)
  have hPprod_deg : Pprod.natDegree = m - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (ρ i))]
    simp
  have hdvd : Pprod ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C hρ_inj hij
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (hρ_zero i)
  have hQ_deg_lc : Q.natDegree = m - 1 ∧ Q.leadingCoeff = ((Nat.factorial (m - 1) : ℝ)⁻¹) := by
    obtain ⟨hdeg, hlc⟩ := binPolyP_natDegree_leadingCoeff m
    have hle : Q.natDegree ≤ m - 1 := by
      calc Q.natDegree ≤ (binPolyP m).natDegree - 1 := Polynomial.natDegree_derivative_le _
        _ = m - 1 := by rw [hdeg]
    have hc_lead : (binPolyP m).coeff m = (binPolyP m).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
    have hcoeff_ne : Q.coeff (m - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative]
      have hsub : m - 1 + 1 = m := by omega
      rw [hsub, hc_lead, hlc]
      positivity
    have hge : m - 1 ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have hQdeg : Q.natDegree = m - 1 := by omega
    have hQlc : Q.leadingCoeff = ((Nat.factorial (m - 1) : ℝ)⁻¹) := by
      rw [Polynomial.leadingCoeff, hQdeg, Polynomial.coeff_derivative]
      have hsub : m - 1 + 1 = m := by omega
      rw [hsub, hc_lead, hlc]
      cases m with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        have hkf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
        field_simp [hk, hkf]
    exact ⟨hQdeg, hQlc⟩
  rcases hdvd with ⟨R, hQR⟩
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have := hQ_deg_lc.2
    rw [h0, Polynomial.leadingCoeff_zero] at this
    exact (inv_ne_zero (by positivity)) this.symm
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQR; exact hQ_ne hQR
  have hPprod_ne : Pprod ≠ 0 := hPprod_monic.ne_zero
  have hR_deg : R.natDegree = 0 := by
    have hsum : Q.natDegree = Pprod.natDegree + R.natDegree := by
      rw [hQR, Polynomial.natDegree_mul hPprod_ne hR_ne]
    omega
  have hR_eq : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
  have hR_coeff : R.coeff 0 = ((Nat.factorial (m - 1) : ℝ)⁻¹) := by
    have := hQ_deg_lc.2
    rw [hQR, Polynomial.leadingCoeff_mul, hPprod_monic.leadingCoeff, one_mul,
        Polynomial.leadingCoeff, hR_deg] at this
    exact this
  intro x
  have hQ_eq : Q = Polynomial.C ((Nat.factorial (m - 1) : ℝ)⁻¹) * Pprod := by
    rw [hQR, hR_eq, hR_coeff, mul_comm]
  change Q.eval x = _
  rw [hQ_eq, eval_mul, eval_C]
  congr 1
  unfold Pprod
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- Log-concavity of `F_m'` on `[0, ∞)`: for `0 ≤ u₁ ≤ u₂` and `0 ≤ h₀`,
`F_m'(u₁) F_m'(u₂ + h₀) ≤ F_m'(u₁ + h₀) F_m'(u₂)` (Lemma 4.3 and Theorem 4.1). -/
theorem binPolyDeriv_logConcave {m : ℕ} (hm : 1 ≤ m) {u₁ u₂ h₀ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hh : 0 ≤ h₀) :
    binPolyDeriv m u₁ * binPolyDeriv m (u₂ + h₀) ≤
      binPolyDeriv m (u₁ + h₀) * binPolyDeriv m u₂ := by
  obtain ⟨ρ, hρ_neg, hfac⟩ := binPolyDeriv_neg_roots_factorization hm
  rw [hfac u₁, hfac (u₂ + h₀), hfac (u₁ + h₀), hfac u₂]
  set c : ℝ := (Nat.factorial (m - 1) : ℝ)⁻¹
  have hc : 0 ≤ c * c := by positivity
  have h1 : c * (∏ i : Fin (m - 1), (u₁ - ρ i)) * (c * ∏ i : Fin (m - 1), (u₂ + h₀ - ρ i)) =
      (c * c) * ∏ i : Fin (m - 1), ((u₁ - ρ i) * (u₂ + h₀ - ρ i)) := by
    rw [Finset.prod_mul_distrib]; ring
  have h2 : c * (∏ i : Fin (m - 1), (u₁ + h₀ - ρ i)) * (c * ∏ i : Fin (m - 1), (u₂ - ρ i)) =
      (c * c) * ∏ i : Fin (m - 1), ((u₁ + h₀ - ρ i) * (u₂ - ρ i)) := by
    rw [Finset.prod_mul_distrib]; ring
  rw [h1, h2]
  apply mul_le_mul_of_nonneg_left _ hc
  refine real_prod_le_prod Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)
  · have hri := hρ_neg i
    exact mul_nonneg (by linarith) (by linarith)
  · nlinarith

lemma binPolyDeriv_mono {m : ℕ} (hm : 1 ≤ m) :
    MonotoneOn (binPolyDeriv m) (Set.Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨ρ, hρ_neg, hfac⟩ := binPolyDeriv_neg_roots_factorization hm
  rw [hfac x, hfac y]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine real_prod_le_prod Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)
  · have := hρ_neg i; have := Set.mem_Ici.mp hx; linarith
  · linarith

lemma binPolyDeriv_mono_le {m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    binPolyDeriv m x ≤ binPolyDeriv m y :=
  binPolyDeriv_mono hm hx (le_trans hx hxy) hxy

/-- Antitonicity of `f'(F_m(x)) = 1 + F_m'(x+1)/F_m'(x)` on `[0, ∞)` (Lemma 4.3). -/
theorem profFSlope_antitone {m : ℕ} (hm : 1 ≤ m) :
    AntitoneOn (profFSlope m) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold profFSlope
  have hdx : 0 < binPolyDeriv m x := binPolyDeriv_pos hm (Set.mem_Ici.mp hx)
  have hdy : 0 < binPolyDeriv m y := binPolyDeriv_pos hm (Set.mem_Ici.mp hy)
  have hlc := binPolyDeriv_logConcave hm (Set.mem_Ici.mp hx) hxy (by norm_num : (0 : ℝ) ≤ 1)
  have hdiv : binPolyDeriv m (y + 1) / binPolyDeriv m y ≤
      binPolyDeriv m (x + 1) / binPolyDeriv m x := by
    rw [div_le_div_iff₀ hdy hdx]
    linarith
  linarith

/-- Concavity tangent inequality for `f`: for all `x, y ≥ 0`,
`f(F_m(x)) - f(F_m(y)) ≤ f'(F_m(y)) * (F_m(x) - F_m(y))` (Lemma 4.3 and Theorem 4.1, eq. (12)). -/
theorem profF_concave_tangent {m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    profF m x - profF m y ≤ profFSlope m y * (binPoly m x - binPoly m y) := by
  set lam : ℝ := binPolyDeriv m (y + 1) / binPolyDeriv m y
  set g : ℝ → ℝ := fun t => binPoly m (t + 1) - lam * binPoly m t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (binPolyDeriv m (t + 1) - lam * binPolyDeriv m t) t := by
    intro t
    have h1 : HasDerivAt (fun s => binPoly m (s + 1)) (binPolyDeriv m (t + 1)) t := by
      simpa [Function.comp_def] using (hasDerivAt_binPoly m (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
    exact h1.sub ((hasDerivAt_binPoly m t).const_mul lam)
  have hgy : g x ≤ g y := by
    rcases le_total x y with hxy | hyx
    · have hmono : MonotoneOn g (Set.Icc x y) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
        · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hg_deriv t).deriv]
          have ht0 : 0 ≤ t := by linarith [ht.1]
          have hty : t ≤ y := le_of_lt ht.2
          have hslope := profFSlope_antitone hm ht0 hy hty
          unfold profFSlope at hslope
          have hdt : 0 < binPolyDeriv m t := binPolyDeriv_pos hm ht0
          have hle : lam ≤ binPolyDeriv m (t + 1) / binPolyDeriv m t := by linarith
          have := (le_div_iff₀ hdt).mp hle
          linarith
      exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    · have hanti : AntitoneOn g (Set.Icc y x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc y x) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
        · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hg_deriv t).deriv]
          have hyt : y ≤ t := le_of_lt ht.1
          have ht0 : 0 ≤ t := by linarith
          have hslope := profFSlope_antitone hm hy ht0 hyt
          unfold profFSlope at hslope
          have hdt : 0 < binPolyDeriv m t := binPolyDeriv_pos hm ht0
          have hle : binPolyDeriv m (t + 1) / binPolyDeriv m t ≤ lam := by linarith
          have := (div_le_iff₀ hdt).mp hle
          linarith
      exact hanti ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
  unfold profF profFSlope
  change binPoly m (x + 1) - lam * binPoly m x ≤ binPoly m (y + 1) - lam * binPoly m y at hgy
  change binPoly m x + binPoly m (x + 1) - (binPoly m y + binPoly m (y + 1)) ≤
    (1 + lam) * (binPoly m x - binPoly m y)
  linarith

/-- Strict monotonicity of `x ↦ f'(F_m(x)) F_{m+1}(x)` on `(0, ∞)` (Lemma 4.3). -/
theorem weighted_deriv_strictMono {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun x => profFSlope m x * binPoly (m + 1) x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hy0 : 0 < y := Set.mem_Ioi.mp hy
  have hrewrite : ∀ t : ℝ, 0 < t →
      profFSlope m t * binPoly (m + 1) t =
        binPoly (m + 1) t +
          ((t + (m : ℝ)) / ((m : ℝ) + 1)) * (binPoly m t / binPolyDeriv m t) *
            binPolyDeriv m (t + 1) := by
    intro t ht
    unfold profFSlope
    rw [add_mul, one_mul, binPoly_succ]
    have hdt : binPolyDeriv m t ≠ 0 := ne_of_gt (binPolyDeriv_pos hm (le_of_lt ht))
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hdt, hm1]
  dsimp only
  rw [hrewrite x hx0, hrewrite y hy0]
  have hF1 : binPoly (m + 1) x < binPoly (m + 1) y :=
    binPoly_strictMono (by omega) (le_of_lt hx0) (le_of_lt hy0) hxy
  have hratio_lt : binPolyDeriv m y / binPoly m y < binPolyDeriv m x / binPoly m x := by
    rw [binPolyDeriv_div_binPoly m hx0, binPolyDeriv_div_binPoly m hy0]
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun i _ => ?_
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hinv_le : binPoly m x / binPolyDeriv m x ≤ binPoly m y / binPolyDeriv m y := by
    have h1 : 0 < binPolyDeriv m y / binPoly m y :=
      div_pos (binPolyDeriv_pos hm (le_of_lt hy0)) (binPoly_pos m hy0)
    have h2 : (binPolyDeriv m x / binPoly m x)⁻¹ ≤ (binPolyDeriv m y / binPoly m y)⁻¹ :=
      inv_anti₀ h1 (le_of_lt hratio_lt)
    simpa [inv_div] using h2
  have hfac1 : (x + (m : ℝ)) / ((m : ℝ) + 1) ≤ (y + (m : ℝ)) / ((m : ℝ) + 1) := by
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hfac3 : binPolyDeriv m (x + 1) ≤ binPolyDeriv m (y + 1) :=
    binPolyDeriv_mono_le hm (by linarith) (by linarith)
  have hterm2 :
      ((x + (m : ℝ)) / ((m : ℝ) + 1)) * (binPoly m x / binPolyDeriv m x) *
          binPolyDeriv m (x + 1) ≤
        ((y + (m : ℝ)) / ((m : ℝ) + 1)) * (binPoly m y / binPolyDeriv m y) *
          binPolyDeriv m (y + 1) := by
    have ha0 : 0 ≤ (x + (m : ℝ)) / ((m : ℝ) + 1) := by positivity
    have hb0 : 0 ≤ binPoly m x / binPolyDeriv m x :=
      div_nonneg (binPoly_nonneg m (le_of_lt hx0)) (le_of_lt (binPolyDeriv_pos hm (le_of_lt hx0)))
    have hc0 : 0 ≤ binPolyDeriv m (x + 1) := le_of_lt (binPolyDeriv_pos hm (by linarith))
    have hab : ((x + (m : ℝ)) / ((m : ℝ) + 1)) * (binPoly m x / binPolyDeriv m x) ≤
        ((y + (m : ℝ)) / ((m : ℝ) + 1)) * (binPoly m y / binPolyDeriv m y) :=
      mul_le_mul hfac1 hinv_le hb0 (by positivity)
    exact mul_le_mul hab hfac3 hc0 (le_trans (mul_nonneg ha0 hb0) hab)
  linarith

lemma hasDerivAt_binPoly_shift (m : ℕ) (c x : ℝ) :
    HasDerivAt (fun s => binPoly m (s + c)) (binPolyDeriv m (x + c)) x := by
  have hc := (hasDerivAt_binPoly m (x + c)).comp x ((hasDerivAt_id x).add_const c)
  simpa [Function.comp_def, mul_one] using hc

/-- Convexity and monotonicity step of Theorem 4.1 (eq. (13)): if `0 ≤ x_s ≤ x_1 ≤ y_1` and
`y_1 - (x_1 - x_s) ≥ y_s ≥ 0`, then `φ_m(x_1) - φ_m(x_s) ≤ φ_m(y_1) - φ_m(y_s)`. -/
theorem profF_convex_diff_le {m : ℕ} (hm : 1 ≤ m) {x₁ xₛ y₁ yₛ : ℝ}
    (hxs : 0 ≤ xₛ) (hxs1 : xₛ ≤ x₁) (hx1y1 : x₁ ≤ y₁) (hys0 : 0 ≤ yₛ)
    (hstep : x₁ - xₛ ≤ y₁ - yₛ) :
    profF m x₁ - profF m xₛ ≤ profF m y₁ - profF m yₛ := by
  set Δ : ℝ := x₁ - xₛ
  set h : ℝ → ℝ := fun t =>
    (binPoly m t + binPoly m (t + 1)) - (binPoly m (t + (-Δ)) + binPoly m (t + (1 - Δ)))
  have hh_eq : ∀ t : ℝ, h t = profF m t - profF m (t - Δ) := fun t => by
    unfold h profF
    have h1 : t + (-Δ) = t - Δ := by ring
    have h2 : t + (1 - Δ) = t - Δ + 1 := by ring
    rw [h1, h2]
  have hh_deriv : ∀ t : ℝ, HasDerivAt h
      ((binPolyDeriv m t - binPolyDeriv m (t - Δ)) +
       (binPolyDeriv m (t + 1) - binPolyDeriv m (t - Δ + 1))) t := by
    intro t
    have h1 := (hasDerivAt_binPoly m t).add (hasDerivAt_binPoly_shift m 1 t)
    have h2 := (hasDerivAt_binPoly_shift m (-Δ) t).add (hasDerivAt_binPoly_shift m (1 - Δ) t)
    have hsub := h1.sub h2
    have hrew1 : t + (-Δ) = t - Δ := by ring
    have hrew2 : t + (1 - Δ) = t - Δ + 1 := by ring
    rw [hrew1, hrew2] at hsub
    have hring : (binPolyDeriv m t + binPolyDeriv m (t + 1)) -
        (binPolyDeriv m (t - Δ) + binPolyDeriv m (t - Δ + 1)) =
        (binPolyDeriv m t - binPolyDeriv m (t - Δ)) +
        (binPolyDeriv m (t + 1) - binPolyDeriv m (t - Δ + 1)) := by ring
    rwa [hring] at hsub
  have hmono : MonotoneOn h (Set.Icc x₁ y₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x₁ y₁) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
    · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t).deriv]
      have ht_lo : 0 ≤ t - Δ := by linarith [ht.1]
      have h1 : binPolyDeriv m (t - Δ) ≤ binPolyDeriv m t :=
        binPolyDeriv_mono_le hm ht_lo (by linarith)
      have h2 : binPolyDeriv m (t - Δ + 1) ≤ binPolyDeriv m (t + 1) :=
        binPolyDeriv_mono_le hm (by linarith) (by linarith)
      linarith
  have hstep1 : profF m x₁ - profF m xₛ ≤ profF m y₁ - profF m (y₁ - Δ) := by
    have hle := hmono ⟨le_rfl, hx1y1⟩ ⟨hx1y1, le_rfl⟩ hx1y1
    rw [hh_eq x₁, hh_eq y₁] at hle
    have hsub : x₁ - Δ = xₛ := by unfold Δ; ring
    rwa [hsub] at hle
  have hstep2 : profF m yₛ ≤ profF m (y₁ - Δ) := by
    have hyΔ : yₛ ≤ y₁ - Δ := by linarith
    have hF1 : binPoly m yₛ ≤ binPoly m (y₁ - Δ) := binPoly_mono_le hm hys0 hyΔ
    have hF2 : binPoly m (yₛ + 1) ≤ binPoly m (y₁ - Δ + 1) :=
      binPoly_mono_le hm (by linarith) (by linarith)
    unfold profF
    linarith
  linarith

/-! ### Reference Simplex Weights and Lemma 4.2 -/

/-- Reference simplex coordinate `y_t = k - t + 1` (Section 4). -/
def simplexCoord (k : ℕ) (t : ℤ) : ℝ :=
  ((k : ℤ) - t + 1 : ℤ)

/-- Reference profile `X_t = F_m(k - t + 1)` for `t ≤ k` and `0` for `t > k` (Section 4). -/
noncomputable def simplexX (m k : ℕ) (t : ℤ) : ℝ :=
  if t ≤ (k : ℤ) then binPoly m (simplexCoord k t) else 0

/-- Reference cumulative sum `Y_t = F_{m+1}(k - t + 1)` for `t ≤ k` and `0` for `t > k`
(Section 4). -/
noncomputable def simplexY (m k : ℕ) (t : ℤ) : ℝ :=
  if t ≤ (k : ℤ) then binPoly (m + 1) (simplexCoord k t) else 0

/-- Reference profile image `g_t = f(X_t) = X_t + X_{t-1}` (Section 4). -/
noncomputable def simplexG (m k : ℕ) (t : ℤ) : ℝ :=
  simplexX m k t + simplexX m k (t - 1)

/-- Reference positive weights `w_t = X_{t-1} - X_t` (Section 4). -/
noncomputable def refWeight (m k : ℕ) (t : ℤ) : ℝ :=
  simplexX m k (t - 1) - simplexX m k t

/-- Reference secant slope `d_t = (g_{t-1} - g_t) / w_t` (Section 4). -/
noncomputable def refSecant (m k : ℕ) (t : ℤ) : ℝ :=
  (simplexG m k (t - 1) - simplexG m k t) / refWeight m k t

/-- Reference first-variation coefficients `c_t^* = d_t Y_t + ∑_{s=1}^t (g_s - g_1)`
(Section 4, Lemma 4.2). -/
noncomputable def refVarCoeff (m k t : ℕ) : ℝ :=
  refSecant m k (t : ℤ) * simplexY m k (t : ℤ) +
    ∑ s ∈ Finset.Icc 1 t, (simplexG m k (s : ℤ) - simplexG m k 1)

lemma simplexCoord_sub_one (k : ℕ) (t : ℤ) :
    simplexCoord k (t - 1) = simplexCoord k t + 1 := by
  unfold simplexCoord; push_cast; ring

lemma simplexCoord_add_one (k : ℕ) (t : ℤ) :
    simplexCoord k (t + 1) = simplexCoord k t - 1 := by
  unfold simplexCoord; push_cast; ring

lemma simplexCoord_ge_one {k : ℕ} {t : ℤ} (ht : t ≤ (k : ℤ)) :
    (1 : ℝ) ≤ simplexCoord k t := by
  unfold simplexCoord
  have h : (1 : ℤ) ≤ (k : ℤ) - t + 1 := by omega
  exact_mod_cast h

lemma simplexCoord_antitone {k : ℕ} {s t : ℤ} (hst : s ≤ t) :
    simplexCoord k t ≤ simplexCoord k s := by
  unfold simplexCoord
  have h : (k : ℤ) - t + 1 ≤ (k : ℤ) - s + 1 := by omega
  exact_mod_cast h

lemma simplexY_sub_succ (m k : ℕ) (t : ℤ) :
    simplexY m k t - simplexY m k (t + 1) = simplexX m k t := by
  unfold simplexY simplexX
  by_cases h1 : t ≤ (k : ℤ)
  · by_cases h2 : t + 1 ≤ (k : ℤ)
    · simp only [h1, h2, ↓reduceIte, simplexCoord_add_one]
      exact binPoly_pascal m (simplexCoord k t)
    · have htk : t = (k : ℤ) := by omega
      subst htk
      simp only [le_refl, ↓reduceIte, h2, sub_zero]
      have hc : simplexCoord k (k : ℤ) = 1 := by unfold simplexCoord; push_cast; ring
      rw [hc]
      have h0 : binPoly (m + 1) 0 = 0 := binPoly_at_zero (by omega)
      have := binPoly_pascal m 1
      simpa [h0] using this
  · have h2 : ¬ t + 1 ≤ (k : ℤ) := by omega
    simp [h1, h2]

lemma simplexY_eq_sum (m k : ℕ) {t : ℕ} (ht : t ≤ k) :
    simplexY m k (t : ℤ) = ∑ s ∈ Finset.Icc t k, simplexX m k (s : ℤ) := by
  have htel : ∀ d : ℕ, d ≤ k →
      simplexY m k ((k - d : ℕ) : ℤ) = ∑ s ∈ Finset.Icc (k - d) k, simplexX m k (s : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton]
      have h := simplexY_sub_succ m k (k : ℤ)
      have h0 : simplexY m k ((k : ℤ) + 1) = 0 := by unfold simplexY; simp
      linarith
    | succ d ih =>
      intro hd
      have hd' : d ≤ k := by omega
      have hIcc : Finset.Icc (k - (d + 1)) k =
          insert (k - (d + 1)) (Finset.Icc (k - d) k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k - (d + 1) ∉ Finset.Icc (k - d) k := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnotmem, ← ih hd']
      have hstep := simplexY_sub_succ m k ((k - (d + 1) : ℕ) : ℤ)
      have hcast : ((k - (d + 1) : ℕ) : ℤ) + 1 = ((k - d : ℕ) : ℤ) := by omega
      rw [hcast] at hstep
      linarith
  have := htel (k - t) (Nat.sub_le k t)
  simpa [Nat.sub_sub_self ht] using this

lemma refWeight_pos {m k : ℕ} (hm : 1 ≤ m) {t : ℤ} (ht : t ≤ (k : ℤ)) :
    0 < refWeight m k t := by
  unfold refWeight simplexX
  have ht1 : t - 1 ≤ (k : ℤ) := by omega
  simp only [ht, ht1, ↓reduceIte, simplexCoord_sub_one]
  have hy : 1 ≤ simplexCoord k t := simplexCoord_ge_one ht
  have hlt := binPoly_lt_of_lt hm (by linarith : (0 : ℝ) ≤ simplexCoord k t)
    (by linarith : simplexCoord k t < simplexCoord k t + 1)
  linarith

lemma refSecant_formula {m k : ℕ} (hm : 1 ≤ m) {t : ℤ} (ht : t ≤ (k : ℤ)) :
    refSecant m k t = 2 + ((m : ℝ) - 1) / (simplexCoord k t + 1) := by
  unfold refSecant simplexG refWeight simplexX
  have ht1 : t - 1 ≤ (k : ℤ) := by omega
  have ht2 : t - 1 - 1 ≤ (k : ℤ) := by omega
  simp only [ht, ht1, ht2, ↓reduceIte]
  set y : ℝ := simplexCoord k t
  have hy1 : simplexCoord k (t - 1) = y + 1 := simplexCoord_sub_one k t
  have hy2 : simplexCoord k (t - 1 - 1) = y + 2 := by
    rw [simplexCoord_sub_one, hy1]; ring
  rw [hy1, hy2]
  have hp1 : binPoly m (y + 1) - binPoly m y = binPoly (m - 1) (y + 1) := by
    cases m with
    | zero => omega
    | succ m' =>
      simpa [add_sub_cancel_right] using binPoly_pascal m' (y + 1)
  have hp2 : binPoly m (y + 2) - binPoly m (y + 1) = binPoly (m - 1) (y + 2) := by
    cases m with
    | zero => omega
    | succ m' =>
      have := binPoly_pascal m' (y + 2)
      simpa [show y + 2 - 1 = y + 1 by ring] using this
  have hyge : 1 ≤ y := simplexCoord_ge_one ht
  have hypos : 0 < y + 1 := by linarith
  have hnum : (binPoly m (y + 1) + binPoly m (y + 2)) - (binPoly m y + binPoly m (y + 1)) =
      (binPoly m (y + 2) - binPoly m (y + 1)) + (binPoly m (y + 1) - binPoly m y) := by ring
  rw [hnum, hp1, hp2]
  have hratio : binPoly (m - 1) (y + 2) =
      binPoly (m - 1) (y + 1) * ((y + (m : ℝ)) / (y + 1)) := by
    unfold binPoly
    have hprod : (y + 1) * ∏ i ∈ Finset.range (m - 1), (y + 2 + (i : ℝ)) =
        (∏ i ∈ Finset.range (m - 1), (y + 1 + (i : ℝ))) * (y + (m : ℝ)) := by
      cases m with
      | zero => omega
      | succ m' =>
        simp only [Nat.add_sub_cancel]
        have hL : (y + 1) * ∏ i ∈ Finset.range m', (y + 2 + (i : ℝ)) =
            ∏ i ∈ Finset.range (m' + 1), (y + 1 + (i : ℝ)) := by
          rw [Finset.prod_range_succ']
          have hcongr : ∏ k ∈ Finset.range m', (y + 1 + ((k + 1 : ℕ) : ℝ)) =
              ∏ k ∈ Finset.range m', (y + 2 + (k : ℝ)) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            push_cast; ring
          rw [hcongr]; simp [mul_comm]
        have hR : ∏ i ∈ Finset.range (m' + 1), (y + 1 + (i : ℝ)) =
            (∏ i ∈ Finset.range m', (y + 1 + (i : ℝ))) * (y + 1 + (m' : ℝ)) :=
          Finset.prod_range_succ _ _
        have hcast : y + ((m' + 1 : ℕ) : ℝ) = y + 1 + (m' : ℝ) := by push_cast; ring
        rw [hcast, ← hR, ← hL]
    have hyne : y + 1 ≠ 0 := ne_of_gt hypos
    have hfac : (Nat.factorial (m - 1) : ℝ) ≠ 0 := by positivity
    field_simp [hyne, hfac]
    linarith
  have hbm1 : binPoly (m - 1) (y + 1) ≠ 0 := ne_of_gt (binPoly_pos (m - 1) hypos)
  have hyne : y + 1 ≠ 0 := ne_of_gt hypos
  rw [hratio]
  field_simp [hbm1, hyne]
  ring

/-- Key ratio inequality in Lemma 4.2:
`Y_1(X_{-1} - X_1) / (X_0 X_1) = (m/(m+1)) (1 + (k+m)/(k+1)) ≥ 1` for all `m, k ≥ 1`. -/
theorem refWeight_ratio_ge_one {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    simplexY m k 1 * (simplexX m k (-1) - simplexX m k 1) /
        (simplexX m k 0 * simplexX m k 1) =
      ((m : ℝ) / ((m : ℝ) + 1)) * (1 + ((k : ℝ) + (m : ℝ)) / ((k : ℝ) + 1)) ∧
    1 ≤ simplexY m k 1 * (simplexX m k (-1) - simplexX m k 1) /
        (simplexX m k 0 * simplexX m k 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hX1 : simplexX m k 1 = binPoly m (k : ℝ) := by
    unfold simplexX simplexCoord; simp [show (1 : ℤ) ≤ k by omega]
  have hX0 : simplexX m k 0 = binPoly m ((k : ℝ) + 1) := by
    unfold simplexX simplexCoord; simp
  have hXm1 : simplexX m k (-1) = binPoly m ((k : ℝ) + 2) := by
    unfold simplexX simplexCoord
    simp only [show (-1 : ℤ) ≤ (k : ℤ) by omega, ↓reduceIte]
    congr 1; push_cast; ring
  have hY1 : simplexY m k 1 = binPoly (m + 1) (k : ℝ) := by
    unfold simplexY simplexCoord; simp [show (1 : ℤ) ≤ k by omega]
  have hY1_rel : binPoly (m + 1) (k : ℝ) =
      ((k : ℝ) + (m : ℝ)) / ((m : ℝ) + 1) * binPoly m (k : ℝ) := by
    rw [binPoly_succ]; ring
  have hstep_ratio : ∀ x : ℝ, 0 < x →
      binPoly m (x + 1) = ((x + (m : ℝ)) / x) * binPoly m x := by
    intro x hx
    unfold binPoly
    have hprod : x * ∏ i ∈ Finset.range m, (x + 1 + (i : ℝ)) =
        (∏ i ∈ Finset.range m, (x + (i : ℝ))) * (x + (m : ℝ)) := by
      have h1 : x * ∏ i ∈ Finset.range m, (x + 1 + (i : ℝ)) =
          ∏ i ∈ Finset.range (m + 1), (x + (i : ℝ)) := by
        rw [Finset.prod_range_succ']
        have hc : ∏ i ∈ Finset.range m, (x + ((i + 1 : ℕ) : ℝ)) =
            ∏ i ∈ Finset.range m, (x + 1 + (i : ℝ)) := by
          refine Finset.prod_congr rfl fun i _ => ?_; push_cast; ring
        rw [hc]; simp [mul_comm]
      rw [h1, Finset.prod_range_succ]
    have hxne : x ≠ 0 := ne_of_gt hx
    have hfac : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    field_simp [hxne, hfac]
    linarith
  have hX0_rel : binPoly m ((k : ℝ) + 1) = (((k : ℝ) + (m : ℝ)) / (k : ℝ)) * binPoly m (k : ℝ) :=
    hstep_ratio (k : ℝ) hk_pos
  have hXm1_rel : binPoly m ((k : ℝ) + 2) =
      (((k : ℝ) + (m : ℝ) + 1) / ((k : ℝ) + 1)) * binPoly m ((k : ℝ) + 1) := by
    have := hstep_ratio ((k : ℝ) + 1) (by positivity)
    convert this using 2 <;> ring
  have hX1_ne : binPoly m (k : ℝ) ≠ 0 := ne_of_gt (binPoly_pos m hk_pos)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkm_ne : (k : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have heq : simplexY m k 1 * (simplexX m k (-1) - simplexX m k 1) /
      (simplexX m k 0 * simplexX m k 1) =
      ((m : ℝ) / ((m : ℝ) + 1)) * (1 + ((k : ℝ) + (m : ℝ)) / ((k : ℝ) + 1)) := by
    rw [hY1, hXm1, hX1, hX0, hY1_rel, hXm1_rel, hX0_rel]
    field_simp [hX1_ne, hm1_ne, hk1_ne, hkm_ne, hk_ne]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiff : ((m : ℝ) / ((m : ℝ) + 1)) * (1 + ((k : ℝ) + (m : ℝ)) / ((k : ℝ) + 1)) - 1 =
      (((m : ℝ) - 1) * ((k : ℝ) + (m : ℝ) + 1)) / (((m : ℝ) + 1) * ((k : ℝ) + 1)) := by
    field_simp [hm1_ne, hk1_ne]
    ring
  have hnn : 0 ≤ (((m : ℝ) - 1) * ((k : ℝ) + (m : ℝ) + 1)) /
      (((m : ℝ) + 1) * ((k : ℝ) + 1)) := by
    apply div_nonneg
    · exact mul_nonneg (by linarith) (by positivity)
    · positivity
  linarith

lemma simplexG_le_one {m k : ℕ} (hm : 1 ≤ m) {u : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ k) :
    simplexG m k (u : ℤ) ≤ simplexG m k 1 := by
  unfold simplexG simplexX
  simp only [show (u : ℤ) ≤ k by omega, show (u : ℤ) - 1 ≤ k by omega,
    show (1 : ℤ) ≤ k by omega, show (1 : ℤ) - 1 ≤ k by omega, ↓reduceIte]
  have ha : simplexCoord k (u : ℤ) ≤ simplexCoord k 1 := simplexCoord_antitone (by omega)
  have hb : simplexCoord k ((u : ℤ) - 1) ≤ simplexCoord k (1 - 1) := simplexCoord_antitone (by omega)
  have ha0 : 0 ≤ simplexCoord k (u : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one (by omega))
  have hb0 : 0 ≤ simplexCoord k ((u : ℤ) - 1) :=
    le_trans (by norm_num) (simplexCoord_ge_one (by omega))
  have hF1 := (binPoly_strictMono hm).monotoneOn ha0 (le_trans ha0 ha) ha
  have hF2 := (binPoly_strictMono hm).monotoneOn hb0 (le_trans hb0 hb) hb
  linarith

/-- Antitonicity of the reference variation coefficients `(c_t^*)_{1 ≤ t ≤ k}` (Lemma 4.2). -/
theorem refWeight_antitone {m k : ℕ} (hm : 1 ≤ m) {s t : ℕ}
    (hs1 : 1 ≤ s) (hst : s ≤ t) (htk : t ≤ k) :
    refVarCoeff m k t ≤ refVarCoeff m k s := by
  unfold refVarCoeff
  have h1 : refSecant m k (t : ℤ) * simplexY m k (t : ℤ) ≤
      refSecant m k (s : ℤ) * simplexY m k (s : ℤ) := by
    rw [refSecant_formula hm (by omega : (t : ℤ) ≤ k),
        refSecant_formula hm (by omega : (s : ℤ) ≤ k)]
    unfold simplexY
    simp only [show (t : ℤ) ≤ k by omega, show (s : ℤ) ≤ k by omega, ↓reduceIte]
    set yt : ℝ := simplexCoord k (t : ℤ)
    set ys : ℝ := simplexCoord k (s : ℤ)
    have hyt : 1 ≤ yt := simplexCoord_ge_one (by omega)
    have hle : yt ≤ ys := simplexCoord_antitone (by omega)
    have hF : binPoly (m + 1) yt ≤ binPoly (m + 1) ys :=
      binPoly_mono_le (by omega) (by linarith) hle
    have hQ : binPoly (m + 1) yt / (yt + 1) ≤ binPoly (m + 1) ys / (ys + 1) := by
      have hfactor : ∀ y : ℝ, 0 < y + 1 →
          binPoly (m + 1) y / (y + 1) =
            (y * ∏ i ∈ Finset.range (m - 1), (y + 2 + (i : ℝ))) /
              (Nat.factorial (m + 1) : ℝ) := by
        intro y hy
        unfold binPoly
        cases m with
        | zero => omega
        | succ m' =>
          simp only [Nat.add_sub_cancel]
          have hprod : ∏ i ∈ Finset.range (m' + 2), (y + (i : ℝ)) =
              y * (y + 1) * ∏ i ∈ Finset.range m', (y + 2 + (i : ℝ)) := by
            rw [Finset.prod_range_succ', Finset.prod_range_succ']
            simp only [Nat.cast_zero, add_zero]
            have hcongr : ∏ i ∈ Finset.range m', (y + ((i + 1 + 1 : ℕ) : ℝ)) =
                ∏ i ∈ Finset.range m', (y + 2 + (i : ℝ)) := by
              refine Finset.prod_congr rfl fun i _ => ?_; push_cast; ring
            rw [hcongr]; ring
          rw [hprod]
          have hyne : y + 1 ≠ 0 := ne_of_gt hy
          have hfac : (Nat.factorial (m' + 2) : ℝ) ≠ 0 := by positivity
          field_simp [hyne, hfac]
      rw [hfactor yt (by linarith), hfactor ys (by linarith)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul hle _ (Finset.prod_nonneg fun i _ => by positivity) (by linarith)
      exact real_prod_le_prod (Finset.range (m - 1)) _ _
        (fun i _ => by positivity) (fun i _ => by linarith)
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlin : (2 + ((m : ℝ) - 1) / (yt + 1)) * binPoly (m + 1) yt =
        2 * binPoly (m + 1) yt + ((m : ℝ) - 1) * (binPoly (m + 1) yt / (yt + 1)) := by ring
    have hlin2 : (2 + ((m : ℝ) - 1) / (ys + 1)) * binPoly (m + 1) ys =
        2 * binPoly (m + 1) ys + ((m : ℝ) - 1) * (binPoly (m + 1) ys / (ys + 1)) := by ring
    rw [hlin, hlin2]
    nlinarith
  have h2 : ∑ u ∈ Finset.Icc 1 t, (simplexG m k (u : ℤ) - simplexG m k 1) ≤
      ∑ u ∈ Finset.Icc 1 s, (simplexG m k (u : ℤ) - simplexG m k 1) := by
    have hsplit : Finset.Icc 1 t = Finset.Icc 1 s ∪ Finset.Icc (s + 1) t := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) t) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_Icc] at hu1 hu2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hnonpos : ∑ u ∈ Finset.Icc (s + 1) t, (simplexG m k (u : ℤ) - simplexG m k 1) ≤ 0 := by
      refine Finset.sum_nonpos fun u hu => ?_
      simp only [Finset.mem_Icc] at hu
      linarith [simplexG_le_one hm (by omega : 1 ≤ u) (by omega : u ≤ k)]
    linarith
  linarith

/-- Strict positivity of the weighted simplex first variation:
`∑_{t=1}^k w_t c_t^* > 0` for all `m, k ≥ 1` (Lemma 4.2, eq. (11)). -/
theorem refWeight_pos_sum {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    0 < ∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * refVarCoeff m k t := by
  have hwd : ∀ t ∈ Finset.Icc 1 k,
      refWeight m k (t : ℤ) * refSecant m k (t : ℤ) =
        simplexG m k ((t : ℤ) - 1) - simplexG m k (t : ℤ) := by
    intro t ht
    have htk : (t : ℤ) ≤ k := by simp only [Finset.mem_Icc] at ht; omega
    unfold refSecant
    exact mul_div_cancel₀ _ (ne_of_gt (refWeight_pos hm htk))
  have hterm1 : ∑ t ∈ Finset.Icc 1 k,
      refWeight m k (t : ℤ) * (refSecant m k (t : ℤ) * simplexY m k (t : ℤ)) =
      ∑ s ∈ Finset.Icc 1 k, simplexX m k (s : ℤ) * (simplexG m k 0 - simplexG m k (s : ℤ)) := by
    have h1 : ∑ t ∈ Finset.Icc 1 k,
        refWeight m k (t : ℤ) * (refSecant m k (t : ℤ) * simplexY m k (t : ℤ)) =
        ∑ t ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc t k,
          (simplexG m k ((t : ℤ) - 1) - simplexG m k (t : ℤ)) * simplexX m k (s : ℤ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← mul_assoc, hwd t ht, simplexY_eq_sum m k (Finset.mem_Icc.mp ht).2, Finset.mul_sum]
    rw [h1, sum_swap_Icc]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    have htel : ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n,
        (simplexG m k ((t : ℤ) - 1) - simplexG m k (t : ℤ)) =
        simplexG m k 0 - simplexG m k (n : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hIcc, Finset.sum_insert hnm, ih]
        have hcast : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        rw [hcast]; ring
    exact htel s
  have hterm2 : ∑ t ∈ Finset.Icc 1 k,
      refWeight m k (t : ℤ) * ∑ s ∈ Finset.Icc 1 t, (simplexG m k (s : ℤ) - simplexG m k 1) =
      ∑ s ∈ Finset.Icc 1 k,
        (simplexX m k ((s : ℤ) - 1) - simplexX m k (k : ℤ)) *
          (simplexG m k (s : ℤ) - simplexG m k 1) := by
    have h1 : ∑ t ∈ Finset.Icc 1 k,
        refWeight m k (t : ℤ) * ∑ s ∈ Finset.Icc 1 t, (simplexG m k (s : ℤ) - simplexG m k 1) =
        ∑ t ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 t,
          refWeight m k (t : ℤ) * (simplexG m k (s : ℤ) - simplexG m k 1) := by
      refine Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
    rw [h1, ← sum_swap_Icc]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← Finset.sum_mul]
    congr 1
    have htel : ∀ d : ℕ, s + d ≤ k →
        ∑ t ∈ Finset.Icc s (s + d), refWeight m k (t : ℤ) =
          simplexX m k ((s : ℤ) - 1) - simplexX m k ((s + d : ℕ) : ℤ) := by
      intro d
      induction d with
      | zero => intro _; simp [refWeight]
      | succ d ih =>
        intro hd
        have hIcc : Finset.Icc s (s + (d + 1)) = insert (s + (d + 1)) (Finset.Icc s (s + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : s + (d + 1) ∉ Finset.Icc s (s + d) := by simp
        rw [hIcc, Finset.sum_insert hnm, ih (by omega)]
        unfold refWeight
        have hcast : ((s + (d + 1) : ℕ) : ℤ) - 1 = ((s + d : ℕ) : ℤ) := by omega
        rw [hcast]; ring
    have hsk := (Finset.mem_Icc.mp hs).2
    have := htel (k - s) (by omega)
    simpa [Nat.add_sub_of_le hsk] using this
  have hsum_eq : ∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * refVarCoeff m k t =
      ∑ s ∈ Finset.Icc 1 k, simplexX m k (s : ℤ) * (simplexG m k 0 - simplexG m k (s : ℤ)) +
      ∑ s ∈ Finset.Icc 1 k,
        (simplexX m k ((s : ℤ) - 1) - simplexX m k (k : ℤ)) *
          (simplexG m k (s : ℤ) - simplexG m k 1) := by
    unfold refVarCoeff
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hterm1, hterm2]
  have hXk : simplexX m k (k : ℤ) = 1 := by
    unfold simplexX simplexCoord
    simp only [le_refl, ↓reduceIte]
    have : ((k : ℤ) - (k : ℤ) + 1 : ℤ) = 1 := by omega
    rw [this]
    simpa using binPoly_nat_eq_choose m 1 le_rfl
  have hdrop : ∑ s ∈ Finset.Icc 1 k,
      (simplexX m k (s : ℤ) * (simplexG m k 0 - simplexG m k (s : ℤ)) +
       simplexX m k ((s : ℤ) - 1) * (simplexG m k (s : ℤ) - simplexG m k 1)) ≤
      ∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * refVarCoeff m k t := by
    rw [hsum_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    simp only [Finset.mem_Icc] at hs
    have hgs := simplexG_le_one hm hs.1 hs.2
    rw [hXk]
    linarith
  have hsumX : ∑ s ∈ Finset.Icc 1 k, simplexX m k (s : ℤ) = simplexY m k 1 :=
    (simplexY_eq_sum m k hk).symm
  have hsumXprev : ∑ s ∈ Finset.Icc 1 k, simplexX m k ((s : ℤ) - 1) =
      simplexY m k 1 + simplexX m k 0 - simplexX m k (k : ℤ) := by
    have htel : ∀ n : ℕ, 1 ≤ n →
        ∑ s ∈ Finset.Icc 1 n, (simplexX m k ((s : ℤ) - 1) - simplexX m k (s : ℤ)) =
          simplexX m k 0 - simplexX m k (n : ℤ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n' =>
          have hIcc : Finset.Icc 1 (n' + 2) = insert (n' + 2) (Finset.Icc 1 (n' + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : n' + 2 ∉ Finset.Icc 1 (n' + 1) := by simp
          rw [hIcc, Finset.sum_insert hnm, ih (by omega)]
          have hcast : ((n' + 2 : ℕ) : ℤ) - 1 = ((n' + 1 : ℕ) : ℤ) := by omega
          rw [hcast]; ring
    have := htel k hk
    rw [Finset.sum_sub_distrib, hsumX] at this
    linarith
  have hsumSq : ∑ s ∈ Finset.Icc 1 k,
      (simplexX m k ((s : ℤ) - 1) - simplexX m k (s : ℤ)) * simplexG m k (s : ℤ) =
      simplexX m k 0 ^ 2 - simplexX m k (k : ℤ) ^ 2 := by
    have htel : ∀ n : ℕ, 1 ≤ n →
        ∑ s ∈ Finset.Icc 1 n,
          (simplexX m k ((s : ℤ) - 1) ^ 2 - simplexX m k (s : ℤ) ^ 2) =
          simplexX m k 0 ^ 2 - simplexX m k (n : ℤ) ^ 2 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n' =>
          have hIcc : Finset.Icc 1 (n' + 2) = insert (n' + 2) (Finset.Icc 1 (n' + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : n' + 2 ∉ Finset.Icc 1 (n' + 1) := by simp
          rw [hIcc, Finset.sum_insert hnm, ih (by omega)]
          have hcast : ((n' + 2 : ℕ) : ℤ) - 1 = ((n' + 1 : ℕ) : ℤ) := by omega
          rw [hcast]; ring
    have hrew : ∑ s ∈ Finset.Icc 1 k,
        (simplexX m k ((s : ℤ) - 1) - simplexX m k (s : ℤ)) * simplexG m k (s : ℤ) =
        ∑ s ∈ Finset.Icc 1 k,
          (simplexX m k ((s : ℤ) - 1) ^ 2 - simplexX m k (s : ℤ) ^ 2) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold simplexG; ring
    rw [hrew]
    exact htel k hk
  have hclosed : ∑ s ∈ Finset.Icc 1 k,
      (simplexX m k (s : ℤ) * (simplexG m k 0 - simplexG m k (s : ℤ)) +
       simplexX m k ((s : ℤ) - 1) * (simplexG m k (s : ℤ) - simplexG m k 1)) =
      simplexY m k 1 * (simplexX m k (-1) - simplexX m k 1) -
        (simplexX m k 0 - simplexX m k (k : ℤ)) * (simplexX m k 1 - simplexX m k (k : ℤ)) := by
    have hsplit : ∀ s : ℕ,
        simplexX m k (s : ℤ) * (simplexG m k 0 - simplexG m k (s : ℤ)) +
        simplexX m k ((s : ℤ) - 1) * (simplexG m k (s : ℤ) - simplexG m k 1) =
        simplexG m k 0 * simplexX m k (s : ℤ) -
        simplexG m k 1 * simplexX m k ((s : ℤ) - 1) +
        (simplexX m k ((s : ℤ) - 1) - simplexX m k (s : ℤ)) * simplexG m k (s : ℤ) := by
      intro s; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsumX, hsumXprev, hsumSq]
    unfold simplexG
    have h01 : ((0 : ℤ) - 1 : ℤ) = -1 := by norm_num
    have h11 : ((1 : ℤ) - 1 : ℤ) = 0 := by norm_num
    rw [h01, h11]
    ring
  have hX1_ge1 : 1 ≤ simplexX m k 1 := by
    unfold simplexX simplexCoord
    simp only [show (1 : ℤ) ≤ k by omega, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hbin1 : binPoly m 1 = 1 := by simpa using binPoly_nat_eq_choose m 1 le_rfl
    have hcoord : (((k : ℤ) - 1 + 1 : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
    rw [hcoord, ← hbin1]
    exact binPoly_mono_le hm (by norm_num) h1
  have hX0_ge1 : 1 ≤ simplexX m k 0 := by
    have hwp := refWeight_pos hm (show (1 : ℤ) ≤ k by omega)
    unfold refWeight at hwp
    norm_num at hwp
    linarith
  have hX0_pos : 0 < simplexX m k 0 := by linarith
  have hX1_pos : 0 < simplexX m k 1 := by linarith
  have hge := (refWeight_ratio_ge_one hm hk).2
  have hYmul : simplexX m k 0 * simplexX m k 1 ≤
      simplexY m k 1 * (simplexX m k (-1) - simplexX m k 1) := by
    have := (le_div_iff₀ (mul_pos hX0_pos hX1_pos)).mp hge
    linarith
  rw [hXk] at hclosed
  nlinarith

/-! ### Normalized Deficits, Chebyshev Inequality, and Theorem 4.1 -/

/-- Monotonicity of the normalized deficits `(F_m(y) - F_m(y - Δ)) / (F_m(y + 1) - F_m(y))`
in both `y` and `Δ` via Cauchy's mean value theorem and log-concavity of `F_m'` (Theorem 4.1). -/
theorem normalized_deficit_mono {m : ℕ} (hm : 1 ≤ m) {y y' Δ Δ' : ℝ}
    (hΔ : 0 < Δ) (hΔle : Δ ≤ Δ') (hΔy : Δ ≤ y) (hΔ'y' : Δ' ≤ y') (hyy' : y ≤ y') :
    (binPoly m y - binPoly m (y - Δ)) / (binPoly m (y + 1) - binPoly m y) ≤
      (binPoly m y' - binPoly m (y' - Δ')) / (binPoly m (y' + 1) - binPoly m y') := by
  have hden_y : 0 < binPoly m (y + 1) - binPoly m y :=
    sub_pos.mpr (binPoly_lt_of_lt hm (by linarith) (by linarith))
  have hden_y' : 0 < binPoly m (y' + 1) - binPoly m y' :=
    sub_pos.mpr (binPoly_lt_of_lt hm (by linarith) (by linarith))
  have hstepΔ : (binPoly m y' - binPoly m (y' - Δ)) / (binPoly m (y' + 1) - binPoly m y') ≤
      (binPoly m y' - binPoly m (y' - Δ')) / (binPoly m (y' + 1) - binPoly m y') := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hden_y')
    have hF : binPoly m (y' - Δ') ≤ binPoly m (y' - Δ) :=
      binPoly_mono_le hm (by linarith) (by linarith)
    linarith
  have hstepY : (binPoly m y - binPoly m (y - Δ)) / (binPoly m (y + 1) - binPoly m y) ≤
      (binPoly m y' - binPoly m (y' - Δ)) / (binPoly m (y' + 1) - binPoly m y') := by
    have hf1 : ∀ u ∈ Set.Ioo 0 Δ,
        HasDerivAt (fun t => binPoly m (y' - t)) (-binPolyDeriv m (y' - u)) u := by
      intro u _
      have := (hasDerivAt_binPoly m (y' - u)).comp u ((hasDerivAt_id u).const_sub y')
      simpa [Function.comp_def] using this
    have hg1 : ∀ u ∈ Set.Ioo 0 Δ,
        HasDerivAt (fun t => binPoly m (y - t)) (-binPolyDeriv m (y - u)) u := by
      intro u _
      have := (hasDerivAt_binPoly m (y - u)).comp u ((hasDerivAt_id u).const_sub y)
      simpa [Function.comp_def] using this
    have hc1 : ContinuousOn (fun t => binPoly m (y' - t)) (Set.Icc 0 Δ) :=
      (continuous_iff_continuousAt.mpr fun t =>
        ((hasDerivAt_binPoly m (y' - t)).comp t ((hasDerivAt_id t).const_sub y')).continuousAt).continuousOn
    have hc2 : ContinuousOn (fun t => binPoly m (y - t)) (Set.Icc 0 Δ) :=
      (continuous_iff_continuousAt.mpr fun t =>
        ((hasDerivAt_binPoly m (y - t)).comp t ((hasDerivAt_id t).const_sub y)).continuousAt).continuousOn
    obtain ⟨ξ, hξ, hEq1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (f := fun t => binPoly m (y' - t)) (f' := fun u => -binPolyDeriv m (y' - u))
      (g := fun t => binPoly m (y - t)) (g' := fun u => -binPolyDeriv m (y - u))
      hΔ hc1 hf1 hc2 hg1
    have hf2 : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t => binPoly m (y' + t)) (binPolyDeriv m (y' + v)) v := by
      intro v _
      simpa [Function.comp_def] using (hasDerivAt_binPoly m (y' + v)).comp v ((hasDerivAt_id v).const_add y')
    have hg2 : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t => binPoly m (y + t)) (binPolyDeriv m (y + v)) v := by
      intro v _
      simpa [Function.comp_def] using (hasDerivAt_binPoly m (y + v)).comp v ((hasDerivAt_id v).const_add y)
    have hc3 : ContinuousOn (fun t => binPoly m (y' + t)) (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t =>
        ((hasDerivAt_binPoly m (y' + t)).comp t ((hasDerivAt_id t).const_add y')).continuousAt).continuousOn
    have hc4 : ContinuousOn (fun t => binPoly m (y + t)) (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t =>
        ((hasDerivAt_binPoly m (y + t)).comp t ((hasDerivAt_id t).const_add y)).continuousAt).continuousOn
    obtain ⟨η, hη, hEq2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (f := fun t => binPoly m (y' + t)) (f' := fun v => binPolyDeriv m (y' + v))
      (g := fun t => binPoly m (y + t)) (g' := fun v => binPolyDeriv m (y + v))
      (by norm_num : (0 : ℝ) < 1) hc3 hf2 hc4 hg2
    simp only [sub_zero, add_zero] at hEq1 hEq2
    have hnum_y : 0 < binPoly m y - binPoly m (y - Δ) :=
      sub_pos.mpr (binPoly_lt_of_lt hm (by linarith) (by linarith))
    have hlc := binPolyDeriv_logConcave hm (u₁ := y - ξ) (u₂ := y + η) (h₀ := y' - y)
      (by linarith [hξ.2]) (by linarith [hξ.1, hη.1]) (by linarith)
    have hrew1 : y - ξ + (y' - y) = y' - ξ := by ring
    have hrew2 : y + η + (y' - y) = y' + η := by ring
    rw [hrew1, hrew2] at hlc
    have hdξ : 0 < binPolyDeriv m (y - ξ) := binPolyDeriv_pos hm (by linarith [hξ.2])
    have hdη : 0 < binPolyDeriv m (y + η) := binPolyDeriv_pos hm (by linarith [hη.1])
    have hEq1' : (binPoly m y - binPoly m (y - Δ)) * binPolyDeriv m (y' - ξ) =
        (binPoly m y' - binPoly m (y' - Δ)) * binPolyDeriv m (y - ξ) := by linarith
    rw [div_le_div_iff₀ hden_y hden_y']
    have hprod_pos : 0 < binPolyDeriv m (y - ξ) * binPolyDeriv m (y + η) := mul_pos hdξ hdη
    have hmul_le :
        (binPoly m y - binPoly m (y - Δ)) * (binPoly m (y' + 1) - binPoly m y') *
          (binPolyDeriv m (y - ξ) * binPolyDeriv m (y + η)) ≤
        (binPoly m y' - binPoly m (y' - Δ)) * (binPoly m (y + 1) - binPoly m y) *
          (binPolyDeriv m (y - ξ) * binPolyDeriv m (y + η)) := by
      calc (binPoly m y - binPoly m (y - Δ)) * (binPoly m (y' + 1) - binPoly m y') *
              (binPolyDeriv m (y - ξ) * binPolyDeriv m (y + η))
          = (binPoly m y - binPoly m (y - Δ)) *
              ((binPoly m (y' + 1) - binPoly m y') * binPolyDeriv m (y + η)) *
              binPolyDeriv m (y - ξ) := by ring
        _ = (binPoly m y - binPoly m (y - Δ)) *
              ((binPoly m (y + 1) - binPoly m y) * binPolyDeriv m (y' + η)) *
              binPolyDeriv m (y - ξ) := by rw [← hEq2]
        _ = (binPoly m y - binPoly m (y - Δ)) * (binPoly m (y + 1) - binPoly m y) *
              (binPolyDeriv m (y - ξ) * binPolyDeriv m (y' + η)) := by ring
        _ ≤ (binPoly m y - binPoly m (y - Δ)) * (binPoly m (y + 1) - binPoly m y) *
              (binPolyDeriv m (y' - ξ) * binPolyDeriv m (y + η)) :=
            mul_le_mul_of_nonneg_left hlc (mul_nonneg (le_of_lt hnum_y) (le_of_lt hden_y))
        _ = ((binPoly m y - binPoly m (y - Δ)) * binPolyDeriv m (y' - ξ)) *
              (binPoly m (y + 1) - binPoly m y) * binPolyDeriv m (y + η) := by ring
        _ = ((binPoly m y' - binPoly m (y' - Δ)) * binPolyDeriv m (y - ξ)) *
              (binPoly m (y + 1) - binPoly m y) * binPolyDeriv m (y + η) := by rw [hEq1']
        _ = (binPoly m y' - binPoly m (y' - Δ)) * (binPoly m (y + 1) - binPoly m y) *
              (binPolyDeriv m (y - ξ) * binPolyDeriv m (y + η)) := by ring
    exact le_of_mul_le_mul_right hmul_le hprod_pos
  exact le_trans hstepY hstepΔ

/-- Weighted Chebyshev sum inequality (Theorem 4.1): for nonnegative weights `w` and two
similarly ordered (both antitone) sequences `r, c` on `Icc 1 k`,
`(∑ w_t r_t)(∑ w_t c_t) ≤ (∑ w_t)(∑ w_t r_t c_t)`. -/
theorem chebyshev_weighted_sum_nonneg {k : ℕ} (w r c : ℕ → ℝ)
    (hw : ∀ t ∈ Finset.Icc 1 k, 0 ≤ w t)
    (hr : ∀ s ∈ Finset.Icc 1 k, ∀ t ∈ Finset.Icc 1 k, s ≤ t → r t ≤ r s)
    (hc : ∀ s ∈ Finset.Icc 1 k, ∀ t ∈ Finset.Icc 1 k, s ≤ t → c t ≤ c s) :
    (∑ t ∈ Finset.Icc 1 k, w t * r t) * (∑ t ∈ Finset.Icc 1 k, w t * c t) ≤
      (∑ t ∈ Finset.Icc 1 k, w t) * (∑ t ∈ Finset.Icc 1 k, w t * r t * c t) := by
  set I := Finset.Icc 1 k
  have hnonneg : 0 ≤ ∑ t ∈ I, ∑ s ∈ I, w t * w s * (r t - r s) * (c t - c s) := by
    refine Finset.sum_nonneg fun t ht => Finset.sum_nonneg fun s hs => ?_
    have hprod_w : 0 ≤ w t * w s := mul_nonneg (hw t ht) (hw s hs)
    rcases le_total t s with hts | hst
    · have h1 : 0 ≤ r t - r s := sub_nonneg.mpr (hr t ht s hs hts)
      have h2 : 0 ≤ c t - c s := sub_nonneg.mpr (hc t ht s hs hts)
      exact mul_nonneg (mul_nonneg hprod_w h1) h2
    · have h1 : r t - r s ≤ 0 := sub_nonpos.mpr (hr s hs t ht hst)
      have h2 : c t - c s ≤ 0 := sub_nonpos.mpr (hc s hs t ht hst)
      rw [mul_assoc]
      exact mul_nonneg hprod_w (mul_nonneg_of_nonpos_of_nonpos h1 h2)
  have hexpand : ∑ t ∈ I, ∑ s ∈ I, w t * w s * (r t - r s) * (c t - c s) =
      2 * ((∑ t ∈ I, w t) * (∑ t ∈ I, w t * r t * c t) -
           (∑ t ∈ I, w t * r t) * (∑ t ∈ I, w t * c t)) := by
    have hterm : ∀ t s : ℕ,
        w t * w s * (r t - r s) * (c t - c s) =
          (w t * r t * c t) * w s + w t * (w s * r s * c s) -
          (w t * r t) * (w s * c s) - (w t * c t) * (w s * r s) := by
      intro t s; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- Profile functional `B_N(a)` for a sequence `(x_t)_{t ≥ 1}` supported inside `{1, …, N}`
(Theorem 4.1, eq. (10)). -/
noncomputable def profileB (m N : ℕ) (n : ℝ) (x : ℕ → ℝ) : ℝ :=
  profF m (x 1) * (n - ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t)) +
    ∑ t ∈ Finset.Icc 1 N, profF m (x t) * ∑ s ∈ Finset.Icc t N, binPoly m (x s)

lemma simplex_weighted_sum {m k : ℕ} (_hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * simplexX m k (t : ℤ) = binPoly (m + 2) (k : ℝ) := by
  have h1 : ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * simplexX m k (t : ℤ) =
      ∑ t ∈ Finset.Icc 1 k, simplexY m k (t : ℤ) := by
    calc ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * simplexX m k (t : ℤ)
        = ∑ s ∈ Finset.Icc 1 k, ∑ _t ∈ Finset.Icc 1 s, simplexX m k (s : ℤ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [Finset.sum_const, Nat.card_Icc]
      _ = ∑ t ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc t k, simplexX m k (s : ℤ) :=
          (sum_swap_Icc k (fun _ s => simplexX m k (s : ℤ))).symm
      _ = ∑ t ∈ Finset.Icc 1 k, simplexY m k (t : ℤ) := by
          refine Finset.sum_congr rfl fun t ht =>
            (simplexY_eq_sum m k (Finset.mem_Icc.mp ht).2).symm
  rw [h1]
  have htel : ∀ d : ℕ, ∑ j ∈ Finset.Icc 1 d, binPoly (m + 1) (j : ℝ) = binPoly (m + 2) (d : ℝ) := by
    intro d
    induction d with
    | zero => simp [binPoly_at_zero (by omega : 1 ≤ m + 2)]
    | succ d ih =>
      have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : d + 1 ∉ Finset.Icc 1 d := by simp
      rw [hIcc, Finset.sum_insert hnm, ih]
      have hp := binPoly_pascal (m + 1) ((d + 1 : ℕ) : ℝ)
      have hsub : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
      rw [hsub] at hp
      linarith
  have hbij : ∑ t ∈ Finset.Icc 1 k, simplexY m k (t : ℤ) =
      ∑ j ∈ Finset.Icc 1 k, binPoly (m + 1) (j : ℝ) := by
    refine Finset.sum_bij (fun t _ => k - t + 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Icc] at ht1 ht2; omega
    · intro j hj; refine ⟨k - j + 1, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at hj ⊢; omega)
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      unfold simplexY simplexCoord
      simp only [show (t : ℤ) ≤ k by omega, ↓reduceIte]
      congr 1
      have : ((k - t + 1 : ℕ) : ℤ) = (k : ℤ) - t + 1 := by omega
      exact_mod_cast this.symm
  rw [hbij, htel k]

lemma profileB_simplex {m k N : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hN : k ≤ N) :
    profileB m N (binPoly (m + 2) (k : ℝ)) (fun t => max 0 (simplexCoord k (t : ℤ))) =
      binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1) := by
  have hXeq : ∀ t : ℕ, 1 ≤ t →
      binPoly m (max 0 (simplexCoord k (t : ℤ))) = simplexX m k (t : ℤ) := by
    intro t _
    unfold simplexX
    by_cases htk : (t : ℤ) ≤ k
    · simp only [htk, ↓reduceIte]
      have hnn : (0 : ℝ) ≤ simplexCoord k (t : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one htk)
      rw [max_eq_right hnn]
    · simp only [htk, ↓reduceIte]
      have hnp : simplexCoord k (t : ℤ) ≤ 0 := by
        unfold simplexCoord
        have : (k : ℤ) - t + 1 ≤ 0 := by omega
        exact_mod_cast this
      rw [max_eq_left hnp, binPoly_at_zero hm]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 k ∪ Finset.Icc (k + 1) N := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) N) := by
    rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_t : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (max 0 (simplexCoord k (t : ℤ))) =
      binPoly (m + 2) (k : ℝ) := by
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ t ∈ Finset.Icc (k + 1) N,
        (t : ℝ) * binPoly m (max 0 (simplexCoord k (t : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      simp only [Finset.mem_Icc] at ht
      rw [hXeq t (by omega)]; unfold simplexX; simp [show ¬ (t : ℤ) ≤ k by omega]
    rw [hzero, add_zero]
    have hcongr : ∑ t ∈ Finset.Icc 1 k,
        (t : ℝ) * binPoly m (max 0 (simplexCoord k (t : ℤ))) =
        ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * simplexX m k (t : ℤ) :=
      Finset.sum_congr rfl fun t ht => by rw [hXeq t (Finset.mem_Icc.mp ht).1]
    rw [hcongr, simplex_weighted_sum hk]
  unfold profileB
  rw [hsum_t, sub_self, mul_zero, zero_add, hsplit, Finset.sum_union hdisj]
  have htail0 : ∑ t ∈ Finset.Icc (k + 1) N,
      profF m (max 0 (simplexCoord k (t : ℤ))) *
        ∑ s ∈ Finset.Icc t N, binPoly m (max 0 (simplexCoord k (s : ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [Finset.mem_Icc] at ht
    have hinner : ∑ s ∈ Finset.Icc t N, binPoly m (max 0 (simplexCoord k (s : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      simp only [Finset.mem_Icc] at hs
      rw [hXeq s (by omega)]; unfold simplexX; simp [show ¬ (s : ℤ) ≤ k by omega]
    rw [hinner, mul_zero]
  rw [htail0, add_zero]
  have htel : ∀ t ∈ Finset.Icc 1 k,
      profF m (max 0 (simplexCoord k (t : ℤ))) *
        ∑ s ∈ Finset.Icc t N, binPoly m (max 0 (simplexCoord k (s : ℤ))) =
      simplexY m k ((t : ℤ) - 1) * simplexY m k (t : ℤ) -
        simplexY m k (t : ℤ) * simplexY m k ((t : ℤ) + 1) := by
    intro t ht
    simp only [Finset.mem_Icc] at ht
    have hprof : profF m (max 0 (simplexCoord k (t : ℤ))) =
        simplexY m k ((t : ℤ) - 1) - simplexY m k ((t : ℤ) + 1) := by
      have hy0 : (0 : ℝ) ≤ simplexCoord k (t : ℤ) :=
        le_trans (by norm_num) (simplexCoord_ge_one (by omega))
      rw [max_eq_right hy0]
      unfold profF
      have ha : binPoly m (simplexCoord k (t : ℤ)) = simplexX m k (t : ℤ) := by
        unfold simplexX; simp [show (t : ℤ) ≤ k by omega]
      have hb : binPoly m (simplexCoord k (t : ℤ) + 1) = simplexX m k ((t : ℤ) - 1) := by
        unfold simplexX; rw [← simplexCoord_sub_one]; simp [show (t : ℤ) - 1 ≤ k by omega]
      rw [ha, hb]
      have h1 := simplexY_sub_succ m k (t : ℤ)
      have h2 := simplexY_sub_succ m k ((t : ℤ) - 1)
      have hcast : (t : ℤ) - 1 + 1 = (t : ℤ) := by omega
      rw [hcast] at h2
      linarith
    have hinner : ∑ s ∈ Finset.Icc t N, binPoly m (max 0 (simplexCoord k (s : ℤ))) =
        simplexY m k (t : ℤ) := by
      have hsp : Finset.Icc t N = Finset.Icc t k ∪ Finset.Icc (k + 1) N := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdj : Disjoint (Finset.Icc t k) (Finset.Icc (k + 1) N) := by
        rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]
      have hz : ∑ s ∈ Finset.Icc (k + 1) N, binPoly m (max 0 (simplexCoord k (s : ℤ))) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        simp only [Finset.mem_Icc] at hs
        rw [hXeq s (by omega)]; unfold simplexX; simp [show ¬ (s : ℤ) ≤ k by omega]
      rw [hz, add_zero]
      have hc : ∑ s ∈ Finset.Icc t k, binPoly m (max 0 (simplexCoord k (s : ℤ))) =
          ∑ s ∈ Finset.Icc t k, simplexX m k (s : ℤ) :=
        Finset.sum_congr rfl fun s hs => hXeq s (by simp only [Finset.mem_Icc] at hs; omega)
      rw [hc, ← simplexY_eq_sum m k ht.2]
    rw [hprof, hinner]; ring
  rw [Finset.sum_congr rfl htel]
  have hsum_tel : ∀ d : ℕ, 1 ≤ d →
      ∑ t ∈ Finset.Icc 1 d,
        (simplexY m k ((t : ℤ) - 1) * simplexY m k (t : ℤ) -
         simplexY m k (t : ℤ) * simplexY m k ((t : ℤ) + 1)) =
      simplexY m k 0 * simplexY m k 1 -
        simplexY m k (d : ℤ) * simplexY m k ((d : ℤ) + 1) := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      cases d with
      | zero => simp
      | succ d' =>
        have hIcc : Finset.Icc 1 (d' + 2) = insert (d' + 2) (Finset.Icc 1 (d' + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : d' + 2 ∉ Finset.Icc 1 (d' + 1) := by simp
        rw [hIcc, Finset.sum_insert hnm, ih (by omega)]
        have hcast1 : ((d' + 2 : ℕ) : ℤ) - 1 = ((d' + 1 : ℕ) : ℤ) := by omega
        have hcast2 : ((d' + 1 : ℕ) : ℤ) + 1 = ((d' + 2 : ℕ) : ℤ) := by omega
        rw [hcast1, hcast2]; ring
  rw [hsum_tel k hk]
  have hYk1 : simplexY m k ((k : ℤ) + 1) = 0 := by unfold simplexY; simp
  have hY0 : simplexY m k 0 = binPoly (m + 1) ((k : ℝ) + 1) := by
    unfold simplexY simplexCoord; simp
  have hY1 : simplexY m k 1 = binPoly (m + 1) (k : ℝ) := by
    unfold simplexY simplexCoord; simp [show (1 : ℤ) ≤ k by omega]
  rw [hYk1, mul_zero, sub_zero, hY0, hY1, mul_comm]

/-- **Theorem 4.1 (Sharp Profile Inequality, eq. (10)):**
Let `m, k ≥ 1` and `n = F_{m+2}(k)`. For any sequence `(x_t)_{t ≥ 1}` of nonnegative reals
vanishing for `t > N` (`N ≥ k`) satisfying the unit-step constraint `0 ≤ x_t - x_{t+1} ≤ 1`
and `∑_{t=1}^N t F_m(x_t) ≤ n`, we have
`B(a) ≤ F_{m+1}(k) F_{m+1}(k+1)`,
with equality if and only if `x_t = max 0 (k - t + 1)` for all `1 ≤ t ≤ N`. -/
theorem briancon_profile_inequality {m k N : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hN : k ≤ N)
    (x : ℕ → ℝ)
    (hx_nonneg : ∀ t, 1 ≤ t → 0 ≤ x t)
    (hx_antitone : ∀ t, 1 ≤ t → x (t + 1) ≤ x t)
    (hx_step : ∀ t, 1 ≤ t → x t - x (t + 1) ≤ 1)
    (_hx_zero : ∀ t, N < t → x t = 0)
    (hsum_le : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t) ≤ binPoly (m + 2) (k : ℝ)) :
    profileB m N (binPoly (m + 2) (k : ℝ)) x ≤
      binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1) ∧
    (profileB m N (binPoly (m + 2) (k : ℝ)) x =
        binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1) ↔
      ∀ t ∈ Finset.Icc 1 N, x t = max 0 (simplexCoord k (t : ℤ))) := by
  set n : ℝ := binPoly (m + 2) (k : ℝ)
  set RHS : ℝ := binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1)
  set xRef : ℕ → ℝ := fun t => max 0 (simplexCoord k (t : ℤ))
  have hBref : profileB m N n xRef = RHS := profileB_simplex hm hk hN
  have hsplitk : Finset.Icc 1 N = Finset.Icc 1 k ∪ Finset.Icc (k + 1) N := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjk : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) N) := by
    rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hx_lower : ∀ t : ℕ, 1 ≤ t → x 1 - ((t : ℝ) - 1) ≤ x t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero => simp
      | succ t' =>
        have h1 := ih (by omega)
        have h2 := hx_step (t' + 1) (by omega)
        push_cast at h1 ⊢
        linarith
  have hsum_ref_N : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (xRef t) = n := by
    rw [hsplitk, Finset.sum_union hdisjk]
    have hz : ∑ t ∈ Finset.Icc (k + 1) N, (t : ℝ) * binPoly m (xRef t) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      simp only [Finset.mem_Icc] at ht
      have hnp : simplexCoord k (t : ℤ) ≤ 0 := by
        unfold simplexCoord; exact_mod_cast (by omega : (k : ℤ) - t + 1 ≤ 0)
      unfold xRef; rw [max_eq_left hnp, binPoly_at_zero hm, mul_zero]
    rw [hz, add_zero]
    have hc : ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * binPoly m (xRef t) =
        ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * simplexX m k (t : ℤ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_Icc] at ht
      have hnn : 0 ≤ simplexCoord k (t : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one (by omega))
      unfold xRef simplexX; rw [max_eq_right hnn]; simp [show (t : ℤ) ≤ k by omega]
    rw [hc, simplex_weighted_sum hk]
  by_cases hx1k : (k : ℝ) ≤ x 1
  · -- Case A: x 1 ≥ k forces x = xRef on Icc 1 N
    have hge : ∀ t ∈ Finset.Icc 1 N, xRef t ≤ x t := by
      intro t ht
      simp only [Finset.mem_Icc] at ht
      by_cases htk : t ≤ k
      · have h1 := hx_lower t ht.1
        have hcoord : simplexCoord k (t : ℤ) = (k : ℝ) - ((t : ℝ) - 1) := by
          unfold simplexCoord; push_cast; ring
        have hnn : 0 ≤ simplexCoord k (t : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one (by omega))
        unfold xRef; rw [max_eq_right hnn, hcoord]; linarith
      · have hnp : simplexCoord k (t : ℤ) ≤ 0 := by
          unfold simplexCoord; exact_mod_cast (by omega : (k : ℤ) - t + 1 ≤ 0)
        unfold xRef; rw [max_eq_left hnp]; exact hx_nonneg t ht.1
    have hterm_ge : ∀ t ∈ Finset.Icc 1 N,
        (t : ℝ) * binPoly m (xRef t) ≤ (t : ℝ) * binPoly m (x t) := fun t ht =>
      mul_le_mul_of_nonneg_left
        (binPoly_mono_le hm (le_max_left _ _) (hge t ht)) (by positivity)
    have hsum_eq : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (xRef t) =
        ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t) :=
      le_antisymm (Finset.sum_le_sum hterm_ge) (by linarith)
    have hx_eq_ref : ∀ t ∈ Finset.Icc 1 N, x t = xRef t := by
      intro t ht
      have hteq : (t : ℝ) * binPoly m (xRef t) = (t : ℝ) * binPoly m (x t) := by
        by_contra hne
        have hlt : (t : ℝ) * binPoly m (xRef t) < (t : ℝ) * binPoly m (x t) :=
          lt_of_le_of_ne (hterm_ge t ht) hne
        have hsum_lt := Finset.sum_lt_sum hterm_ge ⟨t, ht, hlt⟩
        linarith
      have htpos : (0 : ℝ) < (t : ℝ) := by
        have := (Finset.mem_Icc.mp ht).1; exact_mod_cast (by omega : 0 < t)
      have hFeq : binPoly m (xRef t) = binPoly m (x t) := mul_left_cancel₀ (ne_of_gt htpos) hteq
      exact (binPoly_strictMono hm).injOn (hx_nonneg t (Finset.mem_Icc.mp ht).1)
        (le_max_left (0 : ℝ) _) hFeq.symm
    have hBeq : profileB m N n x = RHS := by
      rw [← hBref]
      unfold profileB
      rw [hx_eq_ref 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
      congr 1
      · congr 1
        congr 1
        exact Finset.sum_congr rfl fun t ht => by rw [hx_eq_ref t ht]
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [hx_eq_ref t ht]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        exact by rw [hx_eq_ref s (by simp only [Finset.mem_Icc] at ht hs ⊢; omega)]
    exact ⟨le_of_eq hBeq, ⟨fun _ => hx_eq_ref, fun _ => hBeq⟩⟩
  · -- Case B: x 1 < k forces strict inequality B(a) < RHS
    push Not at hx1k
    have hstrict : profileB m N n x < RHS := by
      set a : ℕ → ℝ := fun t => binPoly m (x t)
      set δ : ℕ → ℝ := fun t => a t - simplexX m k (t : ℤ)
      have hdiff_anti : ∀ s t : ℕ, 1 ≤ s → s ≤ t → t ≤ k →
          simplexCoord k (t : ℤ) - x t ≤ simplexCoord k (s : ℤ) - x s := by
        intro s t hs hst _
        have hstep_ind : ∀ d : ℕ,
            simplexCoord k ((s + d : ℕ) : ℤ) - x (s + d) ≤ simplexCoord k (s : ℤ) - x s := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have hst1 := hx_step (s + d) (by omega)
            have hadd : s + (d + 1) = (s + d) + 1 := by omega
            have hco : simplexCoord k ((s + (d + 1) : ℕ) : ℤ) =
                simplexCoord k ((s + d : ℕ) : ℤ) - 1 := by
              unfold simplexCoord; push_cast; ring
            rw [hadd] at hco ⊢
            linarith
        simpa [Nat.add_sub_of_le hst] using hstep_ind (t - s)
      set Sneg : Finset ℕ := (Finset.Icc 1 k).filter (fun t => x t < simplexCoord k (t : ℤ))
      have h1_mem : 1 ∈ Sneg := by
        simp only [Sneg, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨le_rfl, hk⟩, ?_⟩
        unfold simplexCoord; simpa using hx1k
      set h : ℕ := Sneg.max' ⟨1, h1_mem⟩
      have hh_mem : h ∈ Sneg := Finset.max'_mem Sneg ⟨1, h1_mem⟩
      have hh_range : 1 ≤ h ∧ h ≤ k := Finset.mem_Icc.mp (Finset.mem_filter.mp hh_mem).1
      have hδ_neg : ∀ t ∈ Finset.Icc 1 h, δ t < 0 := by
        intro t ht
        simp only [Finset.mem_Icc] at ht
        have hxy : x t < simplexCoord k (t : ℤ) := by
          have h1 := (Finset.mem_filter.mp hh_mem).2
          have h2 := hdiff_anti t h ht.1 ht.2 hh_range.2
          linarith
        have hXt : simplexX m k (t : ℤ) = binPoly m (simplexCoord k (t : ℤ)) := by
          unfold simplexX; simp [show (t : ℤ) ≤ k by omega]
        have hy0 : 0 ≤ simplexCoord k (t : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one (by omega))
        have hlt := binPoly_strictMono hm (hx_nonneg t ht.1) hy0 hxy
        unfold δ a; linarith
      have hδ_nonneg : ∀ t ∈ Finset.Icc (h + 1) N, 0 ≤ δ t := by
        intro t ht
        simp only [Finset.mem_Icc] at ht
        by_cases htk : t ≤ k
        · have hnot : t ∉ Sneg := fun hm' => by
            have := Finset.le_max' Sneg t hm'; omega
          have hge : simplexCoord k (t : ℤ) ≤ x t := by
            by_contra hlt; push Not at hlt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, htk⟩, hlt⟩)
          have hXt : simplexX m k (t : ℤ) = binPoly m (simplexCoord k (t : ℤ)) := by
            unfold simplexX; simp [show (t : ℤ) ≤ k by omega]
          have hy0 : 0 ≤ simplexCoord k (t : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one (by omega))
          have hF := (binPoly_strictMono hm).monotoneOn hy0 (hx_nonneg t (by omega)) hge
          unfold δ a; linarith
        · have hXt : simplexX m k (t : ℤ) = 0 := by
            unfold simplexX; simp [show ¬ (t : ℤ) ≤ k by omega]
          have ha0 : 0 ≤ a t := binPoly_nonneg m (hx_nonneg t (by omega))
          unfold δ; linarith
      have hsumX_N : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * simplexX m k (t : ℤ) = n := by
        rw [hsplitk, Finset.sum_union hdisjk]
        have hz : ∑ t ∈ Finset.Icc (k + 1) N, (t : ℝ) * simplexX m k (t : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          simp only [Finset.mem_Icc] at ht
          unfold simplexX; simp [show ¬ (t : ℤ) ≤ k by omega]
        rw [hz, add_zero, simplex_weighted_sum hk]
      have hsum_tδ : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * δ t ≤ 0 := by
        have hsub : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * δ t =
            (∑ t ∈ Finset.Icc 1 N, (t : ℝ) * a t) - ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * simplexX m k (t : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by unfold δ; ring
        rw [hsub, hsumX_N]; linarith
      have hsum_δ_neg : ∑ t ∈ Finset.Icc 1 N, δ t < 0 := by
        have hsp : Finset.Icc 1 N = Finset.Icc 1 h ∪ Finset.Icc (h + 1) N := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) N) := by
          rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hid : ((h : ℝ) + 1) * ∑ t ∈ Finset.Icc 1 N, δ t =
            (∑ t ∈ Finset.Icc 1 N, (t : ℝ) * δ t) +
            (∑ t ∈ Finset.Icc 1 h, ((h : ℝ) + 1 - (t : ℝ)) * δ t) -
            (∑ t ∈ Finset.Icc (h + 1) N, ((t : ℝ) - (h : ℝ) - 1) * δ t) := by
          rw [Finset.mul_sum, hsp, Finset.sum_union hdj, Finset.sum_union hdj]
          have ha : ∑ t ∈ Finset.Icc 1 h, ((h : ℝ) + 1) * δ t =
              (∑ t ∈ Finset.Icc 1 h, (t : ℝ) * δ t) +
              (∑ t ∈ Finset.Icc 1 h, ((h : ℝ) + 1 - (t : ℝ)) * δ t) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
          have hb : ∑ t ∈ Finset.Icc (h + 1) N, ((h : ℝ) + 1) * δ t =
              (∑ t ∈ Finset.Icc (h + 1) N, (t : ℝ) * δ t) -
              (∑ t ∈ Finset.Icc (h + 1) N, ((t : ℝ) - (h : ℝ) - 1) * δ t) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
          linarith
        have hpart1 : ∑ t ∈ Finset.Icc 1 h, ((h : ℝ) + 1 - (t : ℝ)) * δ t < 0 := by
          have hle0 : ∀ t ∈ Finset.Icc 1 h, ((h : ℝ) + 1 - (t : ℝ)) * δ t ≤ 0 := fun t ht => by
            have h1 : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt (hδ_neg t ht))
          have h1lt : ((h : ℝ) + 1 - ((1 : ℕ) : ℝ)) * δ 1 < 0 := by
            have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
            have h1 : (h : ℝ) + 1 - ((1 : ℕ) : ℝ) = (h : ℝ) := by simp
            rw [h1]
            exact mul_neg_of_pos_of_neg hhpos (hδ_neg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hh_range.1⟩))
          have hsum_lt : ∑ t ∈ Finset.Icc 1 h, ((h : ℝ) + 1 - (t : ℝ)) * δ t <
              ∑ _t ∈ Finset.Icc 1 h, (0 : ℝ) :=
            Finset.sum_lt_sum hle0 ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hh_range.1⟩, h1lt⟩
          simpa using hsum_lt
        have hpart2 : 0 ≤ ∑ t ∈ Finset.Icc (h + 1) N, ((t : ℝ) - (h : ℝ) - 1) * δ t := by
          refine Finset.sum_nonneg fun t ht => ?_
          have h1 : (h : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
          exact mul_nonneg (by linarith) (hδ_nonneg t ht)
        have hprod_neg : ((h : ℝ) + 1) * ∑ t ∈ Finset.Icc 1 N, δ t < 0 := by linarith
        have hh1pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
        nlinarith
      have hB_diff : profileB m N n x - RHS =
          ∑ t ∈ Finset.Icc 1 k, (profF m (x t) - simplexG m k (t : ℤ)) * simplexY m k (t : ℤ) +
          ∑ t ∈ Finset.Icc 1 N, δ t * ∑ s ∈ Finset.Icc 1 t, (profF m (x s) - profF m (x 1)) := by
        have hRHS_sum : RHS = ∑ t ∈ Finset.Icc 1 k, simplexG m k (t : ℤ) * simplexY m k (t : ℤ) := by
          rw [← hBref]
          unfold profileB
          rw [hsum_ref_N, sub_self, mul_zero, zero_add, hsplitk, Finset.sum_union hdisjk]
          have hz : ∑ t ∈ Finset.Icc (k + 1) N,
              profF m (xRef t) * ∑ s ∈ Finset.Icc t N, binPoly m (xRef s) = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            simp only [Finset.mem_Icc] at ht
            have hi : ∑ s ∈ Finset.Icc t N, binPoly m (xRef s) = 0 := by
              refine Finset.sum_eq_zero fun s hs => ?_
              simp only [Finset.mem_Icc] at hs
              have hnp : simplexCoord k (s : ℤ) ≤ 0 := by
                unfold simplexCoord; exact_mod_cast (by omega : (k : ℤ) - s + 1 ≤ 0)
              unfold xRef; rw [max_eq_left hnp, binPoly_at_zero hm]
            rw [hi, mul_zero]
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun t ht => ?_
          simp only [Finset.mem_Icc] at ht
          have hnn : 0 ≤ simplexCoord k (t : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one (by omega))
          have hp : profF m (xRef t) = simplexG m k (t : ℤ) := by
            unfold xRef profF simplexG simplexX
            rw [max_eq_right hnn, ← simplexCoord_sub_one]
            simp [show (t : ℤ) ≤ k by omega, show (t : ℤ) - 1 ≤ k by omega]
          have hi : ∑ s ∈ Finset.Icc t N, binPoly m (xRef s) = simplexY m k (t : ℤ) := by
            have hsp2 : Finset.Icc t N = Finset.Icc t k ∪ Finset.Icc (k + 1) N := by
              ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdj2 : Disjoint (Finset.Icc t k) (Finset.Icc (k + 1) N) := by
              rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            rw [hsp2, Finset.sum_union hdj2]
            have hz2 : ∑ s ∈ Finset.Icc (k + 1) N, binPoly m (xRef s) = 0 := by
              refine Finset.sum_eq_zero fun s hs => ?_
              simp only [Finset.mem_Icc] at hs
              have hnp : simplexCoord k (s : ℤ) ≤ 0 := by
                unfold simplexCoord; exact_mod_cast (by omega : (k : ℤ) - s + 1 ≤ 0)
              unfold xRef; rw [max_eq_left hnp, binPoly_at_zero hm]
            rw [hz2, add_zero]
            have hc2 : ∑ s ∈ Finset.Icc t k, binPoly m (xRef s) =
                ∑ s ∈ Finset.Icc t k, simplexX m k (s : ℤ) := by
              refine Finset.sum_congr rfl fun s hs => ?_
              simp only [Finset.mem_Icc] at hs
              have hnn2 : 0 ≤ simplexCoord k (s : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one (by omega))
              unfold xRef simplexX; rw [max_eq_right hnn2]; simp [show (s : ℤ) ≤ k by omega]
            rw [hc2, ← simplexY_eq_sum m k ht.2]
          rw [hp, hi]
        have hU_Y : ∀ s ∈ Finset.Icc 1 N,
            (∑ t ∈ Finset.Icc s N, a t) - simplexY m k (s : ℤ) = ∑ t ∈ Finset.Icc s N, δ t := by
          intro s hs
          simp only [Finset.mem_Icc] at hs
          have hYs : simplexY m k (s : ℤ) = ∑ t ∈ Finset.Icc s N, simplexX m k (t : ℤ) := by
            by_cases hsk : s ≤ k
            · have hsp2 : Finset.Icc s N = Finset.Icc s k ∪ Finset.Icc (k + 1) N := by
                ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
              have hdj2 : Disjoint (Finset.Icc s k) (Finset.Icc (k + 1) N) := by
                rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
              rw [hsp2, Finset.sum_union hdj2]
              have hz2 : ∑ t ∈ Finset.Icc (k + 1) N, simplexX m k (t : ℤ) = 0 := by
                refine Finset.sum_eq_zero fun t ht => ?_
                simp only [Finset.mem_Icc] at ht
                unfold simplexX; simp [show ¬ (t : ℤ) ≤ k by omega]
              rw [hz2, add_zero, ← simplexY_eq_sum m k hsk]
            · have h1 : simplexY m k (s : ℤ) = 0 := by
                unfold simplexY; simp [show ¬ (s : ℤ) ≤ k by omega]
              have h2 : ∑ t ∈ Finset.Icc s N, simplexX m k (t : ℤ) = 0 := by
                refine Finset.sum_eq_zero fun t ht => ?_
                simp only [Finset.mem_Icc] at ht
                unfold simplexX; simp [show ¬ (t : ℤ) ≤ k by omega]
              rw [h1, h2]
          rw [hYs, ← Finset.sum_sub_distrib]
        have hdouble : ∑ s ∈ Finset.Icc 1 N, profF m (x s) * ∑ t ∈ Finset.Icc s N, δ t =
            ∑ t ∈ Finset.Icc 1 N, δ t * ∑ s ∈ Finset.Icc 1 t, profF m (x s) := by
          calc ∑ s ∈ Finset.Icc 1 N, profF m (x s) * ∑ t ∈ Finset.Icc s N, δ t
              = ∑ s ∈ Finset.Icc 1 N, ∑ t ∈ Finset.Icc s N, profF m (x s) * δ t := by
                refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
            _ = ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 t, profF m (x s) * δ t :=
                sum_swap_Icc N (fun s t => profF m (x s) * δ t)
            _ = ∑ t ∈ Finset.Icc 1 N, δ t * ∑ s ∈ Finset.Icc 1 t, profF m (x s) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => mul_comm _ _
        have hsum_tδ_eq : n - ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * a t =
            - ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * δ t := by
          have hsub : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * δ t =
              (∑ t ∈ Finset.Icc 1 N, (t : ℝ) * a t) - n := by
            rw [← hsumX_N, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => by unfold δ; ring
          linarith
        have hprof_Y : ∑ s ∈ Finset.Icc 1 N, profF m (x s) * simplexY m k (s : ℤ) =
            ∑ s ∈ Finset.Icc 1 k, profF m (x s) * simplexY m k (s : ℤ) := by
          rw [hsplitk, Finset.sum_union hdisjk]
          have hz : ∑ s ∈ Finset.Icc (k + 1) N, profF m (x s) * simplexY m k (s : ℤ) = 0 := by
            refine Finset.sum_eq_zero fun s hs => ?_
            simp only [Finset.mem_Icc] at hs
            unfold simplexY; simp [show ¬ (s : ℤ) ≤ k by omega]
          rw [hz, add_zero]
        have hsplitB : ∑ s ∈ Finset.Icc 1 N, profF m (x s) * ∑ t ∈ Finset.Icc s N, a t =
            (∑ s ∈ Finset.Icc 1 k, profF m (x s) * simplexY m k (s : ℤ)) +
            ∑ t ∈ Finset.Icc 1 N, δ t * ∑ s ∈ Finset.Icc 1 t, profF m (x s) := by
          rw [← hprof_Y, ← hdouble, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [← mul_add, ← hU_Y s hs]; ring
        have hsub2 : ∑ t ∈ Finset.Icc 1 N, δ t * ∑ s ∈ Finset.Icc 1 t, (profF m (x s) - profF m (x 1)) =
            (∑ t ∈ Finset.Icc 1 N, δ t * ∑ s ∈ Finset.Icc 1 t, profF m (x s)) -
            profF m (x 1) * ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * δ t := by
          have h1 : ∀ t ∈ Finset.Icc 1 N,
              δ t * ∑ s ∈ Finset.Icc 1 t, (profF m (x s) - profF m (x 1)) =
              δ t * (∑ s ∈ Finset.Icc 1 t, profF m (x s)) - profF m (x 1) * ((t : ℝ) * δ t) := by
            intro t _
            rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
            have hcard : t + 1 - 1 = t := by omega
            rw [hcard, nsmul_eq_mul]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        unfold profileB
        change profF m (x 1) * (n - ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * a t) +
          (∑ s ∈ Finset.Icc 1 N, profF m (x s) * ∑ t ∈ Finset.Icc s N, a t) - RHS = _
        rw [hsum_tδ_eq, hsplitB, hRHS_sum, hsub2]
        have hdiff1 : ∑ t ∈ Finset.Icc 1 k, (profF m (x t) - simplexG m k (t : ℤ)) * simplexY m k (t : ℤ) =
            (∑ t ∈ Finset.Icc 1 k, profF m (x t) * simplexY m k (t : ℤ)) -
            (∑ t ∈ Finset.Icc 1 k, simplexG m k (t : ℤ) * simplexY m k (t : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hdiff1]
        ring
      set c : ℕ → ℝ := fun t =>
        (if t ≤ k then profFSlope m (simplexCoord k (t : ℤ)) * simplexY m k (t : ℤ) else 0) +
          ∑ s ∈ Finset.Icc 1 t, (profF m (x s) - profF m (x 1))
      have hvar : profileB m N n x - RHS ≤ ∑ t ∈ Finset.Icc 1 N, c t * δ t := by
        rw [hB_diff]
        have hconc : ∑ t ∈ Finset.Icc 1 k, (profF m (x t) - simplexG m k (t : ℤ)) * simplexY m k (t : ℤ) ≤
            ∑ t ∈ Finset.Icc 1 k,
              (profFSlope m (simplexCoord k (t : ℤ)) * simplexY m k (t : ℤ)) * δ t := by
          refine Finset.sum_le_sum fun t ht => ?_
          simp only [Finset.mem_Icc] at ht
          have hypos : 0 < simplexCoord k (t : ℤ) := lt_of_lt_of_le (by norm_num) (simplexCoord_ge_one (by omega))
          have hYnn : 0 ≤ simplexY m k (t : ℤ) := by
            unfold simplexY; simp only [show (t : ℤ) ≤ k by omega, ↓reduceIte]
            exact binPoly_nonneg (m + 1) (le_of_lt hypos)
          have hg : simplexG m k (t : ℤ) = profF m (simplexCoord k (t : ℤ)) := by
            unfold simplexG profF simplexX
            rw [← simplexCoord_sub_one]
            simp [show (t : ℤ) ≤ k by omega, show (t : ℤ) - 1 ≤ k by omega]
          have hX : simplexX m k (t : ℤ) = binPoly m (simplexCoord k (t : ℤ)) := by
            unfold simplexX; simp [show (t : ℤ) ≤ k by omega]
          have htgt := profF_concave_tangent hm (hx_nonneg t ht.1) (le_of_lt hypos)
          rw [hg]
          have hδ_eq : δ t = binPoly m (x t) - binPoly m (simplexCoord k (t : ℤ)) := by
            unfold δ a; rw [hX]
          rw [hδ_eq]
          nlinarith
        have hsum_c : ∑ t ∈ Finset.Icc 1 N, c t * δ t =
            (∑ t ∈ Finset.Icc 1 k,
              (profFSlope m (simplexCoord k (t : ℤ)) * simplexY m k (t : ℤ)) * δ t) +
            ∑ t ∈ Finset.Icc 1 N, δ t * ∑ s ∈ Finset.Icc 1 t, (profF m (x s) - profF m (x 1)) := by
          have hrew : ∀ t : ℕ, c t * δ t =
              (if t ≤ k then profFSlope m (simplexCoord k (t : ℤ)) * simplexY m k (t : ℤ) else 0) * δ t +
              δ t * ∑ s ∈ Finset.Icc 1 t, (profF m (x s) - profF m (x 1)) := fun t => by
            unfold c; ring
          simp_rw [hrew, Finset.sum_add_distrib]
          congr 1
          rw [hsplitk, Finset.sum_union hdisjk]
          have hz : ∑ t ∈ Finset.Icc (k + 1) N,
              (if t ≤ k then profFSlope m (simplexCoord k (t : ℤ)) * simplexY m k (t : ℤ) else 0) * δ t = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            simp only [Finset.mem_Icc] at ht
            simp [show ¬ t ≤ k by omega]
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun t ht => ?_
          simp [(Finset.mem_Icc.mp ht).2]
        linarith
      have hx_le_x1 : ∀ s : ℕ, 1 ≤ s → x s ≤ x 1 := by
        intro s hs
        induction s with
        | zero => omega
        | succ s ih =>
          cases s with
          | zero => exact le_rfl
          | succ s' => exact le_trans (hx_antitone (s' + 1) (by omega)) (ih (by omega))
      have hprof_le_1 : ∀ s : ℕ, 1 ≤ s → profF m (x s) ≤ profF m (x 1) := by
        intro s hs
        unfold profF
        have h1 : binPoly m (x s) ≤ binPoly m (x 1) :=
          binPoly_mono_le hm (hx_nonneg s hs) (hx_le_x1 s hs)
        have h2 : binPoly m (x s + 1) ≤ binPoly m (x 1 + 1) :=
          binPoly_mono_le hm (by linarith [hx_nonneg s hs]) (by linarith [hx_le_x1 s hs])
        linarith
      have hc_anti : ∀ s t : ℕ, 1 ≤ s → s ≤ t → c t ≤ c s := by
        intro s t hs hst
        have hfirst : (if t ≤ k then profFSlope m (simplexCoord k (t : ℤ)) * simplexY m k (t : ℤ) else 0) ≤
            (if s ≤ k then profFSlope m (simplexCoord k (s : ℤ)) * simplexY m k (s : ℤ) else 0) := by
          by_cases htk : t ≤ k
          · have hsk : s ≤ k := by omega
            simp only [htk, hsk, ↓reduceIte]
            unfold simplexY
            simp only [show (t : ℤ) ≤ k by omega, show (s : ℤ) ≤ k by omega, ↓reduceIte]
            have hyt : 0 < simplexCoord k (t : ℤ) := lt_of_lt_of_le (by norm_num) (simplexCoord_ge_one (by omega))
            have hys : 0 < simplexCoord k (s : ℤ) := lt_of_lt_of_le (by norm_num) (simplexCoord_ge_one (by omega))
            exact (weighted_deriv_strictMono hm).monotoneOn hyt hys (simplexCoord_antitone (by omega))
          · simp only [htk, ↓reduceIte]
            by_cases hsk : s ≤ k
            · simp only [hsk, ↓reduceIte]
              have hys : 0 < simplexCoord k (s : ℤ) := lt_of_lt_of_le (by norm_num) (simplexCoord_ge_one (by omega))
              have hsl : 0 ≤ profFSlope m (simplexCoord k (s : ℤ)) := by
                unfold profFSlope
                have h1 := binPolyDeriv_pos hm (le_of_lt hys)
                have h2 := binPolyDeriv_pos hm (by linarith : 0 ≤ simplexCoord k (s : ℤ) + 1)
                positivity
              have hY : 0 ≤ simplexY m k (s : ℤ) := by
                unfold simplexY; simp only [show (s : ℤ) ≤ k by omega, ↓reduceIte]
                exact binPoly_nonneg (m + 1) (le_of_lt hys)
              exact mul_nonneg hsl hY
            · simp [hsk]
        have hsecond : ∑ u ∈ Finset.Icc 1 t, (profF m (x u) - profF m (x 1)) ≤
            ∑ u ∈ Finset.Icc 1 s, (profF m (x u) - profF m (x 1)) := by
          have hsp : Finset.Icc 1 t = Finset.Icc 1 s ∪ Finset.Icc (s + 1) t := by
            ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdj : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) t) := by
            rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hsp, Finset.sum_union hdj]
          have hnp : ∑ u ∈ Finset.Icc (s + 1) t, (profF m (x u) - profF m (x 1)) ≤ 0 :=
            Finset.sum_nonpos fun u hu => sub_nonpos.mpr (hprof_le_1 u (by simp only [Finset.mem_Icc] at hu; omega))
          linarith
        unfold c; linarith
      have hc1_pos : 0 < c 1 := by
        unfold c
        simp only [hk, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton, sub_self, add_zero]
        have hy1 : 0 < simplexCoord k 1 := lt_of_lt_of_le (by norm_num) (simplexCoord_ge_one (by omega))
        have hsl : 0 < profFSlope m (simplexCoord k 1) := by
          unfold profFSlope
          have h1 := binPolyDeriv_pos hm (le_of_lt hy1)
          have h2 := binPolyDeriv_pos hm (by linarith : 0 ≤ simplexCoord k 1 + 1)
          positivity
        have hY1 : 0 < simplexY m k 1 := by
          unfold simplexY; simp only [show (1 : ℤ) ≤ k by omega, ↓reduceIte]
          exact binPoly_pos (m + 1) hy1
        exact mul_pos hsl hY1
      by_cases hch : 0 ≤ c h
      · -- Case 1: c h ≥ 0
        have hct_le : ∀ t ∈ Finset.Icc 1 N, c t * δ t ≤ c h * δ t := by
          intro t ht
          simp only [Finset.mem_Icc] at ht
          by_cases hth : t ≤ h
          · have h1 := hc_anti t h ht.1 hth
            have h2 := hδ_neg t (Finset.mem_Icc.mpr ⟨ht.1, hth⟩)
            nlinarith
          · have h1 := hc_anti h t hh_range.1 (by omega)
            have h2 := hδ_nonneg t (Finset.mem_Icc.mpr ⟨by omega, ht.2⟩)
            nlinarith
        rcases eq_or_lt_of_le hch with hch0 | hch_pos
        · have hsum_neg : ∑ t ∈ Finset.Icc 1 N, c t * δ t < 0 := by
            have h1_mem' : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
            have hlt0 := Finset.sum_lt_sum (fun t ht => by
              have := hct_le t ht; rw [← hch0, zero_mul] at this; exact this)
              ⟨1, h1_mem', mul_neg_of_pos_of_neg hc1_pos
                (hδ_neg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hh_range.1⟩))⟩
            simpa using hlt0
          linarith
        · have hsum_le' : ∑ t ∈ Finset.Icc 1 N, c t * δ t ≤ c h * ∑ t ∈ Finset.Icc 1 N, δ t := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hct_le
          have hneg : c h * ∑ t ∈ Finset.Icc 1 N, δ t < 0 := mul_neg_of_pos_of_neg hch_pos hsum_δ_neg
          linarith
      · -- Case 2: c h < 0
        push Not at hch
        have hdiscard : ∑ t ∈ Finset.Icc 1 N, c t * δ t ≤ ∑ t ∈ Finset.Icc 1 h, c t * δ t := by
          have hsp : Finset.Icc 1 N = Finset.Icc 1 h ∪ Finset.Icc (h + 1) N := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) N) := by
            rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hsp, Finset.sum_union hdj]
          have htail : ∑ t ∈ Finset.Icc (h + 1) N, c t * δ t ≤ 0 := by
            refine Finset.sum_nonpos fun t ht => ?_
            have hct : c t ≤ c h := hc_anti h t hh_range.1 (by simp only [Finset.mem_Icc] at ht; omega)
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hδ_nonneg t ht)
          linarith
        have hct_ge : ∀ t ∈ Finset.Icc 1 h, refVarCoeff m k t ≤ c t := by
          intro t ht
          simp only [Finset.mem_Icc] at ht
          have htk : t ≤ k := by omega
          unfold refVarCoeff c
          simp only [htk, ↓reduceIte]
          have hslope : refSecant m k (t : ℤ) ≤ profFSlope m (simplexCoord k (t : ℤ)) := by
            have hy0 : 0 ≤ simplexCoord k (t : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one (by omega))
            have htgt := profF_concave_tangent hm (x := simplexCoord k (t : ℤ) + 1)
              (y := simplexCoord k (t : ℤ)) (by linarith) hy0
            have hwpos : 0 < refWeight m k (t : ℤ) := refWeight_pos hm (by omega)
            have hnum : simplexG m k ((t : ℤ) - 1) - simplexG m k (t : ℤ) =
                profF m (simplexCoord k (t : ℤ) + 1) - profF m (simplexCoord k (t : ℤ)) := by
              unfold simplexG profF simplexX
              have h1 : simplexCoord k ((t : ℤ) - 1) = simplexCoord k (t : ℤ) + 1 :=
                simplexCoord_sub_one k (t : ℤ)
              have h2 : simplexCoord k ((t : ℤ) - 1 - 1) = simplexCoord k (t : ℤ) + 2 := by
                rw [simplexCoord_sub_one, h1]; ring
              simp only [show (t : ℤ) ≤ k by omega, show (t : ℤ) - 1 ≤ k by omega,
                show (t : ℤ) - 1 - 1 ≤ k by omega, ↓reduceIte, h1, h2]
              have h3 : simplexCoord k (t : ℤ) + 1 + 1 = simplexCoord k (t : ℤ) + 2 := by ring
              rw [h3]
            have hden : refWeight m k (t : ℤ) =
                binPoly m (simplexCoord k (t : ℤ) + 1) - binPoly m (simplexCoord k (t : ℤ)) := by
              unfold refWeight simplexX
              rw [simplexCoord_sub_one]
              simp [show (t : ℤ) ≤ k by omega, show (t : ℤ) - 1 ≤ k by omega]
            unfold refSecant
            rw [div_le_iff₀ hwpos, hnum, hden]
            exact htgt
          have hYnn : 0 ≤ simplexY m k (t : ℤ) := by
            unfold simplexY; simp only [show (t : ℤ) ≤ k by omega, ↓reduceIte]
            exact binPoly_nonneg (m + 1) (le_trans (by norm_num) (simplexCoord_ge_one (by omega)))
          have hpart1 : refSecant m k (t : ℤ) * simplexY m k (t : ℤ) ≤
              profFSlope m (simplexCoord k (t : ℤ)) * simplexY m k (t : ℤ) :=
            mul_le_mul_of_nonneg_right hslope hYnn
          have hpart2 : ∑ s ∈ Finset.Icc 1 t, (simplexG m k (s : ℤ) - simplexG m k 1) ≤
              ∑ s ∈ Finset.Icc 1 t, (profF m (x s) - profF m (x 1)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            simp only [Finset.mem_Icc] at hs
            have hgs : simplexG m k (s : ℤ) = profF m (simplexCoord k (s : ℤ)) := by
              unfold simplexG profF simplexX
              rw [← simplexCoord_sub_one]
              simp [show (s : ℤ) ≤ k by omega, show (s : ℤ) - 1 ≤ k by omega]
            have hg1 : simplexG m k 1 = profF m (simplexCoord k 1) := by
              unfold simplexG profF simplexX
              rw [← simplexCoord_sub_one]
              simp [show (1 : ℤ) ≤ k by omega]
            rw [hgs, hg1]
            have hstep_s : x 1 - x s ≤ simplexCoord k 1 - simplexCoord k (s : ℤ) := by
              have h1 := hx_lower s hs.1
              have h2 : simplexCoord k 1 - simplexCoord k (s : ℤ) = (s : ℝ) - 1 := by
                unfold simplexCoord; push_cast; ring
              linarith
            have hconv := profF_convex_diff_le hm (hx_nonneg s hs.1) (hx_le_x1 s hs.1)
              (by unfold simplexCoord; simpa using le_of_lt hx1k)
              (le_trans (by norm_num) (simplexCoord_ge_one (by omega)))
              hstep_s
            linarith
          linarith
        set r : ℕ → ℝ := fun t => if t ≤ h then (-δ t) / refWeight m k (t : ℤ) else 0
        have hr_anti : ∀ s ∈ Finset.Icc 1 k, ∀ t ∈ Finset.Icc 1 k, s ≤ t → r t ≤ r s := by
          intro s hs t ht hst
          simp only [Finset.mem_Icc] at hs ht
          by_cases hth : t ≤ h
          · have hsh : s ≤ h := by omega
            simp only [r, hth, hsh, ↓reduceIte]
            have hyt : simplexCoord k (t : ℤ) ≤ simplexCoord k (s : ℤ) := simplexCoord_antitone (by omega)
            have hΔt_pos : 0 < simplexCoord k (t : ℤ) - x t := by
              have h1 := (Finset.mem_filter.mp hh_mem).2
              have h2 := hdiff_anti t h ht.1 hth hh_range.2
              linarith
            have hΔle : simplexCoord k (t : ℤ) - x t ≤ simplexCoord k (s : ℤ) - x s :=
              hdiff_anti s t hs.1 hst ht.2
            have hrew : ∀ u : ℕ, 1 ≤ u → u ≤ k →
                (-δ u) / refWeight m k (u : ℤ) =
                  (binPoly m (simplexCoord k (u : ℤ)) -
                    binPoly m (simplexCoord k (u : ℤ) - (simplexCoord k (u : ℤ) - x u))) /
                  (binPoly m (simplexCoord k (u : ℤ) + 1) - binPoly m (simplexCoord k (u : ℤ))) := by
              intro u _ huk
              unfold δ a refWeight simplexX
              rw [simplexCoord_sub_one]
              simp only [show (u : ℤ) ≤ k by omega, show (u : ℤ) - 1 ≤ k by omega, ↓reduceIte]
              congr 1; ring_nf
            rw [hrew t ht.1 ht.2, hrew s hs.1 hs.2]
            exact normalized_deficit_mono hm hΔt_pos hΔle
              (by linarith [hx_nonneg t ht.1]) (by linarith [hx_nonneg s hs.1]) hyt
          · simp only [r, hth, ↓reduceIte]
            by_cases hsh : s ≤ h
            · simp only [hsh, ↓reduceIte]
              exact div_nonneg (by linarith [hδ_neg s (Finset.mem_Icc.mpr ⟨hs.1, hsh⟩)])
                (le_of_lt (refWeight_pos hm (by omega)))
            · simp [hsh]
        have hbound_cheb : ∑ t ∈ Finset.Icc 1 h, c t * δ t ≤
            - ∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * r t * refVarCoeff m k t := by
          have h1 : ∑ t ∈ Finset.Icc 1 h, c t * δ t ≤
              ∑ t ∈ Finset.Icc 1 h, refVarCoeff m k t * δ t := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hneg := hδ_neg t ht
            have hge := hct_ge t ht
            nlinarith
          have h2 : ∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * r t * refVarCoeff m k t =
              - ∑ t ∈ Finset.Icc 1 h, refVarCoeff m k t * δ t := by
            have hsp : Finset.Icc 1 k = Finset.Icc 1 h ∪ Finset.Icc (h + 1) k := by
              ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) k) := by
              rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            rw [hsp, Finset.sum_union hdj]
            have hz : ∑ t ∈ Finset.Icc (h + 1) k,
                refWeight m k (t : ℤ) * r t * refVarCoeff m k t = 0 := by
              refine Finset.sum_eq_zero fun t ht => ?_
              simp only [Finset.mem_Icc] at ht
              simp [r, show ¬ t ≤ h by omega]
            rw [hz, add_zero, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun t ht => ?_
            simp only [Finset.mem_Icc] at ht
            simp only [r, ht.2, ↓reduceIte]
            have hwne : refWeight m k (t : ℤ) ≠ 0 := ne_of_gt (refWeight_pos hm (by omega))
            field_simp [hwne]
          linarith
        have hcheb := chebyshev_weighted_sum_nonneg
          (w := fun t => refWeight m k (t : ℤ)) (r := r) (c := refVarCoeff m k)
          (fun t ht => le_of_lt (refWeight_pos hm (by simp only [Finset.mem_Icc] at ht; omega)))
          hr_anti
          (fun s hs t ht hst => refWeight_antitone hm (Finset.mem_Icc.mp hs).1 hst (Finset.mem_Icc.mp ht).2)
        have hW_pos : 0 < ∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) :=
          Finset.sum_pos (fun t ht => refWeight_pos hm (by simp only [Finset.mem_Icc] at ht; omega))
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
        have hWR_pos : 0 < ∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * r t := by
          refine Finset.sum_pos' (fun t ht => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
          · have hw := le_of_lt (refWeight_pos hm (k := k) (t := (t : ℤ)) (by simp only [Finset.mem_Icc] at ht; omega))
            by_cases hth : t ≤ h
            · simp only [r, hth, ↓reduceIte]
              exact mul_nonneg hw (div_nonneg (by linarith [hδ_neg t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, hth⟩)]) hw)
            · simp [r, hth]
          · simp only [r, hh_range.1, ↓reduceIte, Nat.cast_one]
            have hw := refWeight_pos hm (k := k) (t := (1 : ℤ)) (by omega)
            rw [mul_div_cancel₀ _ (ne_of_gt hw)]
            linarith [hδ_neg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hh_range.1⟩)]
        have hWC_pos : 0 < ∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * refVarCoeff m k t :=
          refWeight_pos_sum hm hk
        have hWRC_pos : 0 < ∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * r t * refVarCoeff m k t := by
          have hprod : 0 < (∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * r t) *
              (∑ t ∈ Finset.Icc 1 k, refWeight m k (t : ℤ) * refVarCoeff m k t) :=
            mul_pos hWR_pos hWC_pos
          nlinarith
        linarith
    refine ⟨le_of_lt hstrict, ⟨fun heq => absurd heq (ne_of_lt hstrict), fun hxeq => ?_⟩⟩
    have h1 := hxeq 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    unfold simplexCoord at h1
    have hnn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have h1' : x 1 = (k : ℝ) := by simpa [max_eq_right hnn] using h1
    linarith

/-! ### Strict Per-Unit-Length Bounds and Low-Dimensional Checks (Section 5) -/

/-- Strict per-unit-length bound for smaller lengths `0 < n' < F_{m+2}(k)` (Section 5,
Proof of Theorem A): `B_{n'}(a) / n' ≤ B_n(a) / n < F_{m+1}(k) F_{m+1}(k+1) / F_{m+2}(k)`. -/
theorem per_unit_length_strict_bound {m k N : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hN : k ≤ N)
    {n' : ℝ} (hn'_pos : 0 < n') (hn'_lt : n' < binPoly (m + 2) (k : ℝ))
    (x : ℕ → ℝ)
    (hx_nonneg : ∀ t, 1 ≤ t → 0 ≤ x t)
    (hx_antitone : ∀ t, 1 ≤ t → x (t + 1) ≤ x t)
    (hx_step : ∀ t, 1 ≤ t → x t - x (t + 1) ≤ 1)
    (hx_zero : ∀ t, N < t → x t = 0)
    (hsum_le : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t) ≤ n') :
    profileB m N n' x / n' <
      (binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1)) / binPoly (m + 2) (k : ℝ) := by
  set n : ℝ := binPoly (m + 2) (k : ℝ)
  have hn_pos : 0 < n := binPoly_pos (m + 2) (by exact_mod_cast (by omega : 0 < k))
  have hx_le_x1 : ∀ t : ℕ, 1 ≤ t → x t ≤ x 1 := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero => exact le_rfl
      | succ t' => exact le_trans (hx_antitone (t' + 1) (by omega)) (ih (by omega))
  have hprof_le : ∀ t : ℕ, 1 ≤ t → profF m (x t) ≤ profF m (x 1) := by
    intro t ht
    unfold profF
    have h1 : binPoly m (x t) ≤ binPoly m (x 1) :=
      binPoly_mono_le hm (hx_nonneg t ht) (hx_le_x1 t ht)
    have h2 : binPoly m (x t + 1) ≤ binPoly m (x 1 + 1) :=
      binPoly_mono_le hm (by linarith [hx_nonneg t ht]) (by linarith [hx_le_x1 t ht])
    linarith
  have hUsum : ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc t N, binPoly m (x s) =
      ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t) := by
    rw [sum_swap_Icc N (fun _ s => binPoly m (x s))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finset.sum_const, Nat.card_Icc]
  have hBn'_le : profileB m N n' x ≤ profF m (x 1) * n' := by
    unfold profileB
    have h1 : ∑ t ∈ Finset.Icc 1 N, profF m (x t) * ∑ s ∈ Finset.Icc t N, binPoly m (x s) ≤
        ∑ t ∈ Finset.Icc 1 N, profF m (x 1) * ∑ s ∈ Finset.Icc t N, binPoly m (x s) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hU_nn : 0 ≤ ∑ s ∈ Finset.Icc t N, binPoly m (x s) :=
        Finset.sum_nonneg fun s hs => binPoly_nonneg m (hx_nonneg s (by simp only [Finset.mem_Icc] at ht hs; omega))
      exact mul_le_mul_of_nonneg_right (hprof_le t (Finset.mem_Icc.mp ht).1) hU_nn
    rw [← Finset.mul_sum, hUsum] at h1
    linarith
  have hB_rel : profileB m N n x = profileB m N n' x + (n - n') * profF m (x 1) := by
    unfold profileB; ring
  have hratio_le : profileB m N n' x / n' ≤ profileB m N n x / n := by
    rw [div_le_div_iff₀ hn'_pos hn_pos, hB_rel]
    nlinarith
  have hprof := briancon_profile_inequality hm hk hN x hx_nonneg hx_antitone hx_step hx_zero
    (le_trans hsum_le (le_of_lt hn'_lt))
  have hstrict : profileB m N n x < binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1) := by
    rcases lt_or_eq_of_le hprof.1 with hlt | heq
    · exact hlt
    · exfalso
      have hxeq := hprof.2.mp heq
      have hsum_eq : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t) = n := by
        have hsp : Finset.Icc 1 N = Finset.Icc 1 k ∪ Finset.Icc (k + 1) N := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) N) := by
          rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsp, Finset.sum_union hdj]
        have hz : ∑ t ∈ Finset.Icc (k + 1) N, (t : ℝ) * binPoly m (x t) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have ht' : t ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc] at ht ⊢; omega
          rw [hxeq t ht']
          have hnp : simplexCoord k (t : ℤ) ≤ 0 := by
            unfold simplexCoord; simp only [Finset.mem_Icc] at ht
            exact_mod_cast (by omega : (k : ℤ) - t + 1 ≤ 0)
          rw [max_eq_left hnp, binPoly_at_zero hm, mul_zero]
        rw [hz, add_zero]
        have hc : ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * binPoly m (x t) =
            ∑ t ∈ Finset.Icc 1 k, (t : ℝ) * simplexX m k (t : ℤ) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' : t ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc] at ht ⊢; omega
          rw [hxeq t ht']
          simp only [Finset.mem_Icc] at ht
          have hnn : 0 ≤ simplexCoord k (t : ℤ) := le_trans (by norm_num) (simplexCoord_ge_one (by omega))
          unfold simplexX; rw [max_eq_right hnn]; simp [show (t : ℤ) ≤ k by omega]
        rw [hc, simplex_weighted_sum hk]
      linarith
  exact lt_of_le_of_lt hratio_le (div_lt_div_of_pos_right hstrict hn_pos)

/-- Strict monotonicity of the Briançon–Iarrobino tangent-per-unit-length ratio
`F_{r-1}(k) F_{r-1}(k+1) / F_r(k)` in `k ≥ 1` for every `r ≥ 3` (Theorem A, Section 5). -/
theorem per_unit_length_strictMono {r : ℕ} (hr : 3 ≤ r) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    binPoly (r - 1) (k₁ : ℝ) * binPoly (r - 1) ((k₁ : ℝ) + 1) / binPoly r (k₁ : ℝ) <
      binPoly (r - 1) (k₂ : ℝ) * binPoly (r - 1) ((k₂ : ℝ) + 1) / binPoly r (k₂ : ℝ) := by
  have hformula : ∀ k : ℕ, 1 ≤ k →
      binPoly (r - 1) (k : ℝ) * binPoly (r - 1) ((k : ℝ) + 1) / binPoly r (k : ℝ) =
        (r : ℝ) * binPoly (r - 1) ((k : ℝ) + 1) / ((k : ℝ) + ((r : ℝ) - 1)) := by
    intro k hk
    have hr_succ : binPoly r (k : ℝ) =
        binPoly (r - 1) (k : ℝ) * ((k : ℝ) + ((r - 1 : ℕ) : ℝ)) / (((r - 1 : ℕ) : ℝ) + 1) := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1]
      exact binPoly_succ (r - 1) (k : ℝ)
    rw [hr_succ]
    have hFne : binPoly (r - 1) (k : ℝ) ≠ 0 :=
      ne_of_gt (binPoly_pos (r - 1) (by exact_mod_cast (by omega : 0 < k)))
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
    rw [hcast]
    have hden1 : (r : ℝ) - 1 + 1 = (r : ℝ) := by ring
    rw [hden1]
    have hrne : (r : ℝ) ≠ 0 := by positivity
    have hkmne : (k : ℝ) + ((r : ℝ) - 1) ≠ 0 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    field_simp [hFne, hrne, hkmne]
  rw [hformula k₁ hk₁, hformula k₂ (by omega)]
  have hcancel : ∀ k : ℕ, 1 ≤ k →
      binPoly (r - 1) ((k : ℝ) + 1) / ((k : ℝ) + ((r : ℝ) - 1)) =
        (∏ i ∈ Finset.range (r - 2), ((k : ℝ) + 1 + (i : ℝ))) / (Nat.factorial (r - 1) : ℝ) := by
    intro k _
    unfold binPoly
    have hr2 : r - 1 = (r - 2) + 1 := by omega
    rw [hr2, Finset.prod_range_succ]
    have hlast : (k : ℝ) + 1 + ((r - 2 : ℕ) : ℝ) = (k : ℝ) + ((r : ℝ) - 1) := by
      have : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
      linarith
    rw [hlast]
    have hkmne : (k : ℝ) + ((r : ℝ) - 1) ≠ 0 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    have hfac : (Nat.factorial ((r - 2) + 1) : ℝ) ≠ 0 := by positivity
    field_simp [hkmne, hfac]
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  rw [mul_div_assoc, mul_div_assoc, hcancel k₁ hk₁, hcancel k₂ (by omega)]
  apply mul_lt_mul_of_pos_left _ hrpos
  apply div_lt_div_of_pos_right _ (by positivity)
  have hltR : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hlt
  exact real_prod_lt_prod (Finset.range (r - 2))
    (fun i => (k₁ : ℝ) + 1 + (i : ℝ)) (fun i => (k₂ : ℝ) + 1 + (i : ℝ))
    ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun i _ => by positivity)
    (fun i _ => by linarith)

/-- Exact low-dimensional evaluations of the Briançon–Iarrobino bound
`F_{r-1}(k) F_{r-1}(k+1)` at `(r, k) = (3, 1), (3, 2), (4, 2)` (Theorem A). -/
theorem briancon_small_cases :
    (binPoly 2 1 * binPoly 2 2 = 3 ∧ binPoly 3 1 = 1) ∧
    (binPoly 2 2 * binPoly 2 3 = 18 ∧ binPoly 3 2 = 4) ∧
    (binPoly 3 2 * binPoly 3 3 = 40 ∧ binPoly 4 2 = 5) := by
  have h21 : binPoly 2 1 = 1 := by simpa using binPoly_nat_eq_choose 2 1 (by norm_num)
  have h22 : binPoly 2 2 = 3 := by simpa using binPoly_nat_eq_choose 2 2 (by norm_num)
  have h23 : binPoly 2 3 = 6 := by
    have h := binPoly_nat_eq_choose 2 3 (by norm_num)
    have hc : Nat.choose 4 2 = 6 := by decide
    simpa [hc] using h
  have h31 : binPoly 3 1 = 1 := by simpa using binPoly_nat_eq_choose 3 1 (by norm_num)
  have h32 : binPoly 3 2 = 4 := by simpa using binPoly_nat_eq_choose 3 2 (by norm_num)
  have h33 : binPoly 3 3 = 10 := by
    have h := binPoly_nat_eq_choose 3 3 (by norm_num)
    have hc : Nat.choose 5 3 = 10 := by decide
    simpa [hc] using h
  have h42 : binPoly 4 2 = 5 := by simpa using binPoly_nat_eq_choose 4 2 (by norm_num)
  norm_num [h21, h22, h23, h31, h32, h33, h42]

end BrianconIarrobinoHallMassHankel
