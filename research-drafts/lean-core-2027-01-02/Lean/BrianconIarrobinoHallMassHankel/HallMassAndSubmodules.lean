import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Part II: Hall Mass of Line-Separated Modules and Submodule Counts (`HallMassAndSubmodules`)

This module formalizes the core algebraic, telescoping, and counting theorems of Part II
(Sections 6–8) of *The Briançon–Iarrobino Conjecture, Hall Mass of Line-Separated Modules,
and Hankel Moments of Gorenstein Hilbert Schemes*:

- Two-direction relation dimension algebra (Lemma 6.2, eq. (16)).
- Split-summand exact algebraic identity (Lemma 7.1, Step 2, including the `b₀ = 0` base case)
  and adapted-tuple exponent saving (Lemma 7.1, Step 1, eqs. (19)–(20)).
- Uniform positive lower bound `1/4 < ∏_{j=1}^m (1 - 2^{-j}) ≤ ∏_{j=1}^m (1 - q^{-j})`
  for all `q ≥ 2` and `m : ℕ` (Lemma 7.1, Step 1).
- Per-step lower bound, exact algebraic rewrite, and the **full machine-checked telescoping sum**
  `∑_{i=1}^m (b_i t_i + (A_{i-1} + E_i - b_i)_+ s_i) ≥ A_m^2` (Section 7, Proof of Theorem B).
- Profile count bound `(b + 1)^3 ≤ 2^{3b}` and `2^{n-1} ∏ (b_i + 1)^3 ≤ q^{4n}` (Section 7),
  and sharpness bound `#GL_a(𝔽_q) = ∏_{i=0}^{a-1} (q^a - q^i) ≤ q^{a^2}` (strict for `a ≥ 1`,
  equality at `a = 0`; Theorem B).
- Quadratic submodule maximization `aL - a^2 ≤ L^2 / 4`, lower-bound integer half-value
  `⌊L/2⌋(L - ⌊L/2⌋) ≥ L^2/4 - 1/4`, Gaussian binomial lower bound `binom(L, k₀)_q ≥ q^{k₀(L-k₀)}`,
  DVR Hom dimension bound `∑ min(e_j, d) ≤ ∑ e_j`, and the exact defect quadratic bound
  `(aL - a^2) + c(b - c) + a(b - c) ≤ (L + b)^2 / 4` (Theorem C(ii)–(iii), Section 8).
-/

open scoped BigOperators
open Finset

namespace BrianconIarrobinoHallMassHankel

/-- Two-direction relation intersection dimension algebra (Lemma 6.2, eq. (16)):
combining `dim R_p = dim R_η = dim C - μ`, `dim(C/(R_p + R_η)) ≤ g + μ - E_V - A_V`,
and `K_𝔽 ∩ L_0 = 0` (`dim L_0 = g`) yields `dim(K_𝔽 ∩ R_p ∩ R_η) ≤ dim C - μ - E_V - A_V`. -/
theorem two_lines_dim_bound {dimC μ g E_V A_V dimRp dimRη dimQuot dimCap dimKCap : ℤ}
    (hRp : dimRp = dimC - μ)
    (hRη : dimRη = dimC - μ)
    (hQuot : dimQuot ≤ g + μ - E_V - A_V)
    (hCap : dimCap = dimRp + dimRη - (dimC - dimQuot))
    (hKCap : dimKCap + g ≤ dimCap) :
    dimKCap ≤ dimC - μ - E_V - A_V := by
  omega

/-- Adapted-tuple exponent saving identity (Lemma 7.1, Step 1, eqs. (19)–(20)):
with `t = μ - h`, `h'(b - s) + (h - h')b - μ b = -(b t + h' s)`, and if
`h' ≥ max 0 (A_V + E_U - b)` and `s ≥ 0` then `b t + max 0 (A_V + E_U - b) s ≤ b t + h' s`. -/
theorem adapted_tuple_exponent_saving {b t s h h' μ A_V E_U : ℤ}
    (ht : t = μ - h) (hs : 0 ≤ s) (hh' : max 0 (A_V + E_U - b) ≤ h') :
    h' * (b - s) + (h - h') * b - μ * b = -(b * t + h' * s) ∧
    b * t + max 0 (A_V + E_U - b) * s ≤ b * t + h' * s := by
  refine ⟨?_, ?_⟩
  · subst ht; ring
  · nlinarith

/-- Split-summand exact algebraic identity and inequality (Lemma 7.1, Step 2):
for `b = b₀ + e`, `t = t₀ + e`, `s = s₀ + e`,
`b₀ t₀ + h' s₀ + e^2 + e(μ + b₀) = b t + h' s + e(μ - t₀ - h')`,
which is `≥ b t + h' s` whenever `0 ≤ e` and `h' ≤ μ - t₀`. -/
theorem split_summand_identity {b b₀ t t₀ s s₀ h' e μ : ℤ}
    (hb : b = b₀ + e) (ht : t = t₀ + e) (hs : s = s₀ + e)
    (he : 0 ≤ e) (hh' : h' ≤ μ - t₀) :
    b₀ * t₀ + h' * s₀ + e ^ 2 + e * (μ + b₀) = b * t + h' * s + e * (μ - t₀ - h') ∧
    b * t + h' * s ≤ b₀ * t₀ + h' * s₀ + e ^ 2 + e * (μ + b₀) := by
  have hid : b₀ * t₀ + h' * s₀ + e ^ 2 + e * (μ + b₀) = b * t + h' * s + e * (μ - t₀ - h') := by
    subst hb ht hs; ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ e * (μ - t₀ - h') := mul_nonneg he (by linarith)
  linarith

/-- Split-summand base case `b₀ = 0` (Lemma 7.1, Step 2): when `U_0 = V = 0`,
`b = t = s = e = E(U)` and `A(V) = 0`, the exponent reduces exactly to `e^2`. -/
theorem split_summand_zero_base (e : ℤ) :
    e * e + max 0 (0 + e - e) * e = e ^ 2 := by
  simp [sq]

/-- Uniform positive lower bound for the finite-field density product (Lemma 7.1, Step 1):
for every `q ≥ 2` and `m : ℕ`,
`1/4 < ∏_{j=1}^m (1 - 2^{-j}) ≤ ∏_{j=1}^m (1 - q^{-j})`. -/
theorem density_prod_pos_uniform {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    (1 : ℝ) / 4 < ∏ j ∈ Finset.range m, (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) ∧
    ∏ j ∈ Finset.range m, (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) ≤
      ∏ j ∈ Finset.range m, (1 - q ^ (-((j + 1 : ℕ) : ℤ))) := by
  have h2_bound : ∀ n : ℕ,
      (1 : ℝ) / 4 + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤
        ∏ j ∈ Finset.range n, (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
    intro n
    induction n with
    | zero =>
      norm_num
    | succ n ih =>
      cases n with
      | zero =>
        rw [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        norm_num
      | succ n' =>
        let n := n' + 1
        change (1 : ℝ) / 4 + (2 : ℝ) ^ (-((n + 1 + 1 : ℕ) : ℤ)) ≤
          ∏ j ∈ Finset.range (n + 1), (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))
        change (1 : ℝ) / 4 + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤
          ∏ j ∈ Finset.range n, (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) at ih
        rw [Finset.prod_range_succ]
        set p : ℝ := (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
        have hp_pos : 0 < p := by positivity
        have hp_le : p ≤ (1 : ℝ) / 4 := by
          unfold p
          have h2 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h4 : (2 : ℝ) ^ (-(2 : ℤ)) = (1 : ℝ) / 4 := by norm_num
          rw [h4] at h2
          exact h2
        have hfactor_nn : 0 ≤ 1 - p := by linarith
        have hstep : ((1 : ℝ) / 4 + p) * (1 - p) ≤
            (∏ j ∈ Finset.range n, (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))) * (1 - p) :=
          mul_le_mul_of_nonneg_right ih hfactor_nn
        have hnext : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) = p / 2 := by
          unfold p
          have hcast : -((n + 2 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) - 1 := by omega
          rw [hcast, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        have halg : (1 : ℝ) / 4 + p / 2 ≤ ((1 : ℝ) / 4 + p) * (1 - p) := by
          nlinarith
        exact le_trans (by rw [hnext]; exact halg) hstep
  have hgt : (1 : ℝ) / 4 < ∏ j ∈ Finset.range m, (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by positivity
    linarith [h2_bound m]
  refine ⟨hgt, ?_⟩
  clear hgt h2_bound
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hpow_le_half : ∀ j : ℕ, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ (1 : ℝ) / 2 := fun j => by
      have h1 : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-(1 : ℤ)) = (1 : ℝ) / 2 := by norm_num
      rw [h2] at h1
      exact h1
    have hnn1 : 0 ≤ ∏ j ∈ Finset.range m, (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) :=
      Finset.prod_nonneg fun j _ => by linarith [hpow_le_half j]
    have hnn2 : 0 ≤ 1 - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by linarith [hpow_le_half m]
    have hqpow : q ^ (-((m + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq _)
    exact mul_le_mul ih (by linarith) hnn2 (le_trans hnn1 ih)

/-- Per-step lower bound in the Proof of Theorem B (Section 7):
letting `B = min b (A_prev + E_curr)`, for `t ≥ 0`,
`B (t - s) + (A_prev + E_curr) s ≤ b t + max 0 (A_prev + E_curr - b) s`. -/
theorem hall_step_lower_bound {b t s A_prev E_curr : ℤ} (ht : 0 ≤ t) :
    min b (A_prev + E_curr) * (t - s) + (A_prev + E_curr) * s ≤
      b * t + max 0 (A_prev + E_curr - b) * s := by
  by_cases h : b ≤ A_prev + E_curr
  · rw [min_eq_left h, max_eq_right (by omega)]
    linarith
  · rw [min_eq_right (by omega), max_eq_left (by omega)]
    nlinarith

/-- Exact algebraic rewrite of the per-step Hall-mass term (Section 7, Proof of Theorem B). -/
theorem hall_step_rewrite (B A_prev A_curr E_prev E_curr : ℤ) :
    let t := A_curr - A_prev
    let s := E_curr - E_prev
    let ε_prev := E_prev - A_prev
    let ε_curr := E_curr - A_curr
    B * (t - s) + (A_prev + E_curr) * s =
      E_curr ^ 2 - E_prev ^ 2 - B * (ε_curr - ε_prev) - ε_prev * (E_curr - E_prev) := by
  dsimp only
  ring

/-- **Full machine-checked telescoping sum of Section 7 (Proof of Theorem B):**
Given `m : ℕ` and integer sequences `b, A, E : ℕ → ℤ` with `A 0 = E 0 = 0`, `A` nondecreasing,
`A i ≤ E i` for `i ≤ m`, and `b_i - E_i` nondecreasing for `1 ≤ i ≤ m`, the cumulative Hall
mass exponent satisfies
`A m ^ 2 ≤ ∑_{i=1}^m (b_i (A_i - A_{i-1}) + max 0 (A_{i-1} + E_i - b_i) (E_i - E_{i-1}))`. -/
theorem hall_mass_telescoping (m : ℕ) (b A E : ℕ → ℤ)
    (hA0 : A 0 = 0) (hE0 : E 0 = 0)
    (hA_mono : ∀ i, i < m → A i ≤ A (i + 1))
    (hAE : ∀ i, i ≤ m → A i ≤ E i)
    (hbE_mono : ∀ i, 1 ≤ i → i < m → b i - E i ≤ b (i + 1) - E (i + 1)) :
    A m ^ 2 ≤
      ∑ i ∈ Finset.range m,
        (b (i + 1) * (A (i + 1) - A i) +
          max 0 (A i + E (i + 1) - b (i + 1)) * (E (i + 1) - E i)) := by
  cases m with
  | zero =>
    simp [hA0]
  | succ m' =>
    set B : ℕ → ℤ := fun i => min (b i) (A (i - 1) + E i)
    set ε : ℕ → ℤ := fun i => E i - A i
    have hε0 : ε 0 = 0 := by simp [ε, hA0, hE0]
    have hε_nn : ∀ i, i ≤ m' + 1 → 0 ≤ ε i := fun i hi => by
      dsimp [ε]; linarith [hAE i hi]
    -- Step 1: lower bound each term using hall_step_lower_bound and hall_step_rewrite
    have hstep : ∑ i ∈ Finset.range (m' + 1),
        (E (i + 1) ^ 2 - E i ^ 2 - B (i + 1) * (ε (i + 1) - ε i) - ε i * (E (i + 1) - E i)) ≤
        ∑ i ∈ Finset.range (m' + 1),
          (b (i + 1) * (A (i + 1) - A i) +
            max 0 (A i + E (i + 1) - b (i + 1)) * (E (i + 1) - E i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < m' + 1 := Finset.mem_range.mp hi
      have hrew := hall_step_rewrite (B (i + 1)) (A i) (A (i + 1)) (E i) (E (i + 1))
      have hlb := hall_step_lower_bound (b := b (i + 1)) (t := A (i + 1) - A i)
        (s := E (i + 1) - E i) (A_prev := A i) (E_curr := E (i + 1))
        (by linarith [hA_mono i hi'])
      dsimp only [B, ε] at hrew ⊢
      have hsub : i + 1 - 1 = i := Nat.add_sub_cancel i 1
      rw [hsub] at hrew ⊢
      linarith
    -- Step 2: exact summation by parts for arbitrary k ≥ 1
    have hsbp : ∀ k : ℕ,
        ∑ i ∈ Finset.range (k + 1),
          (E (i + 1) ^ 2 - E i ^ 2 - B (i + 1) * (ε (i + 1) - ε i) - ε i * (E (i + 1) - E i)) =
        E (k + 1) ^ 2 - B (k + 1) * ε (k + 1) +
          ∑ i ∈ Finset.range k,
            ε (i + 1) * ((B (i + 2) - E (i + 2)) - (B (i + 1) - E (i + 1))) := by
      intro k
      induction k with
      | zero =>
        simp [hE0, hε0]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
    have hBE_mono : ∀ i ∈ Finset.range m',
        B (i + 1) - E (i + 1) ≤ B (i + 2) - E (i + 2) := by
      intro i hi
      have hi' : i < m' := Finset.mem_range.mp hi
      dsimp only [B]
      have h1 : i + 1 - 1 = i := Nat.add_sub_cancel i 1
      have h2 : i + 2 - 1 = i + 1 := Nat.add_sub_cancel (i + 1) 1
      rw [h1, h2]
      have hsub1 : min (b (i + 1)) (A i + E (i + 1)) - E (i + 1) = min (b (i + 1) - E (i + 1)) (A i) := by
        omega
      have hsub2 : min (b (i + 2)) (A (i + 1) + E (i + 2)) - E (i + 2) =
          min (b (i + 2) - E (i + 2)) (A (i + 1)) := by
        omega
      rw [hsub1, hsub2]
      exact min_le_min (hbE_mono (i + 1) (by omega) (by omega)) (hA_mono i (by omega))
    have hnonneg_sum : 0 ≤ ∑ i ∈ Finset.range m',
        ε (i + 1) * ((B (i + 2) - E (i + 2)) - (B (i + 1) - E (i + 1))) := by
      refine Finset.sum_nonneg fun i hi => ?_
      have hi' : i < m' := Finset.mem_range.mp hi
      exact mul_nonneg (hε_nn (i + 1) (by omega)) (sub_nonneg.mpr (hBE_mono i hi))
    have hBm_le : B (m' + 1) ≤ A (m' + 1) + E (m' + 1) := by
      dsimp only [B]
      have hsub : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
      rw [hsub]
      have h1 : min (b (m' + 1)) (A m' + E (m' + 1)) ≤ A m' + E (m' + 1) := min_le_right _ _
      have h2 : A m' ≤ A (m' + 1) := hA_mono m' (by omega)
      linarith
    have hfinal : A (m' + 1) ^ 2 ≤ E (m' + 1) ^ 2 - B (m' + 1) * ε (m' + 1) := by
      have hεm : 0 ≤ ε (m' + 1) := hε_nn (m' + 1) le_rfl
      have hprod : B (m' + 1) * ε (m' + 1) ≤ (A (m' + 1) + E (m' + 1)) * ε (m' + 1) :=
        mul_le_mul_of_nonneg_right hBm_le hεm
      dsimp only [ε] at hprod ⊢
      nlinarith
    rw [hsbp m'] at hstep
    linarith

/-- Profile count bound in the Proof of Theorem B (Section 7):
`(b + 1)^3 ≤ 2^{3b}` for every `b ≥ 1`, and for any composition `∑_{i < m} b_i = n` with
`b_i ≥ 1` and any `q ≥ 2`, `2^{n - 1} ∏_{i < m} (b_i + 1)^3 ≤ q^{4n}`. -/
theorem profile_count_bound {m n q : ℕ} (hq : 2 ≤ q) (b : ℕ → ℕ)
    (hb_pos : ∀ i ∈ Finset.range m, 1 ≤ b i)
    (hsum : ∑ i ∈ Finset.range m, b i = n) :
    2 ^ (n - 1) * ∏ i ∈ Finset.range m, (b i + 1) ^ 3 ≤ q ^ (4 * n) := by
  have hsingle : ∀ k : ℕ, 1 ≤ k → (k + 1) ^ 3 ≤ 2 ^ (3 * k) := by
    intro k hk
    have hlin : k + 1 ≤ 2 ^ k := by
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => norm_num
        | succ k' =>
          have h1 := ih (by omega)
          have h2 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
          omega
    calc (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left hlin 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul]; ring_nf
  have hprod : ∏ i ∈ Finset.range m, (b i + 1) ^ 3 ≤ 2 ^ (3 * n) := by
    calc ∏ i ∈ Finset.range m, (b i + 1) ^ 3
        ≤ ∏ i ∈ Finset.range m, 2 ^ (3 * b i) :=
          Finset.prod_le_prod fun i hi => hsingle (b i) (hb_pos i hi)
      _ = 2 ^ (∑ i ∈ Finset.range m, 3 * b i) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ (3 * n) := by rw [← Finset.mul_sum, hsum]
  calc 2 ^ (n - 1) * ∏ i ∈ Finset.range m, (b i + 1) ^ 3
      ≤ 2 ^ n * 2 ^ (3 * n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1)) hprod
    _ = 2 ^ (4 * n) := by rw [← pow_add]; congr 1; omega
    _ ≤ q ^ (4 * n) := Nat.pow_le_pow_left hq (4 * n)

/-- Cardinality upper bound for `#GL_a(𝔽_q)` (Section 7, Proof of Theorem B sharpness):
`∏_{i=0}^{a-1} (q^a - q^i) ≤ q^{a^2}`, with strict inequality for `a ≥ 1` and equality at `a = 0`. -/
theorem gl_card_le_pow_sq {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    ∏ i ∈ Finset.range a, (q ^ a - q ^ i) ≤ q ^ (a ^ 2) ∧
    (1 ≤ a → ∏ i ∈ Finset.range a, (q ^ a - q ^ i) < q ^ (a ^ 2)) := by
  have hpow : q ^ (a ^ 2) = ∏ _i ∈ Finset.range a, q ^ a := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, sq]
  refine ⟨?_, ?_⟩
  · rw [hpow]
    exact Finset.prod_le_prod fun i _ => Nat.sub_le _ _
  · intro ha
    rw [hpow]
    have hlt_factor : ∀ i ∈ Finset.range a, q ^ a - q ^ i < q ^ a := by
      intro i hi
      have hqi : 0 < q ^ i := Nat.pos_of_ne_zero (by positivity)
      have hqa : q ^ i < q ^ a := Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp hi)
      omega
    cases a with
    | zero => omega
    | succ a' =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hrest : ∏ i ∈ Finset.range a', (q ^ (a' + 1) - q ^ i) ≤
          ∏ _i ∈ Finset.range a', q ^ (a' + 1) :=
        Finset.prod_le_prod fun i _ => Nat.sub_le _ _
      have hlast : q ^ (a' + 1) - q ^ a' < q ^ (a' + 1) :=
        hlt_factor a' (Finset.mem_range.mpr (Nat.lt_succ_self a'))
      have hpos : 0 < ∏ _i ∈ Finset.range a', q ^ (a' + 1) :=
        Finset.prod_pos fun _ _ => Nat.pos_of_ne_zero (by positivity)
      have hstep1 : (∏ i ∈ Finset.range a', (q ^ (a' + 1) - q ^ i)) * (q ^ (a' + 1) - q ^ a') ≤
          (∏ _i ∈ Finset.range a', q ^ (a' + 1)) * (q ^ (a' + 1) - q ^ a') :=
        Nat.mul_le_mul_right _ hrest
      exact lt_of_le_of_lt hstep1 (Nat.mul_lt_mul_of_pos_left hlast hpos)

/-- Quadratic submodule maximization (Theorem C(ii), Section 8):
`a * L - a^2 ≤ L^2 / 4` (equality iff `a = L / 2`), and for integer `L`,
`⌊L/2⌋ * (L - ⌊L/2⌋) ≥ L^2 / 4 - 1/4`. -/
theorem submodule_quad_max (a L : ℝ) (M : ℕ) :
    (a * L - a ^ 2 ≤ L ^ 2 / 4 ∧ (a * L - a ^ 2 = L ^ 2 / 4 ↔ a = L / 2)) ∧
    ((M : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((M / 2 : ℕ) : ℝ) * ((M - M / 2 : ℕ) : ℝ)) := by
  refine ⟨⟨by nlinarith [sq_nonneg (a - L / 2)], ?_⟩, ?_⟩
  · constructor
    · intro h
      have hsq : (a - L / 2) ^ 2 = 0 := by nlinarith
      linarith [sq_eq_zero_iff.mp hsq]
    · intro h; subst h; ring
  · have hdiv : 2 * (M / 2) + M % 2 = M := Nat.div_add_mod' M 2 |> fun h => by omega
    have hrem : M % 2 = 0 ∨ M % 2 = 1 := by omega
    have hsub : ((M - M / 2 : ℕ) : ℝ) = (M : ℝ) - ((M / 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.cast_sub (Nat.div_le_self M 2)
    rw [hsub]
    rcases hrem with h0 | h1
    · have hM : (M : ℝ) = 2 * ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M = 2 * (M / 2))
      rw [hM]; nlinarith
    · have hM : (M : ℝ) = 2 * ((M / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : M = 2 * (M / 2) + 1)
      rw [hM]; nlinarith

/-- Gaussian binomial lower bound used in Theorem C(ii) (Section 8):
for `q ≥ 2` and `k₀ ≤ L`, `q^{k₀(L - k₀)} ≤ ∏_{i=0}^{k₀-1} (q^{L - i} - 1) / (q^{k₀ - i} - 1)`. -/
theorem gaussian_binom_lower_bound {q : ℝ} (hq : 2 ≤ q) {k₀ L : ℕ} (hkL : k₀ ≤ L) :
    q ^ (k₀ * (L - k₀)) ≤
      ∏ i ∈ Finset.range k₀, ((q ^ (L - i) - 1) / (q ^ (k₀ - i) - 1)) := by
  have hpow : q ^ (k₀ * (L - k₀)) = ∏ _i ∈ Finset.range k₀, q ^ (L - k₀) := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  rw [hpow]
  have hterm : ∀ i, i < k₀ → q ^ (L - k₀) ≤ (q ^ (L - i) - 1) / (q ^ (k₀ - i) - 1) := by
    intro i hik
    have hden_pos : 0 < q ^ (k₀ - i) - 1 := by
      have h1 : (1 : ℝ) < q ^ (k₀ - i) := one_lt_pow₀ (by linarith) (by omega)
      linarith
    rw [le_div_iff₀ hden_pos]
    have hmul : q ^ (L - k₀) * q ^ (k₀ - i) = q ^ (L - i) := by
      rw [← pow_add]; congr 1; omega
    have hge1 : 1 ≤ q ^ (L - k₀) := one_le_pow₀ (by linarith)
    linarith [show q ^ (L - k₀) * (q ^ (k₀ - i) - 1) = q ^ (L - i) - q ^ (L - k₀) by
      rw [mul_sub, mul_one, hmul]]
  have hind : ∀ m : ℕ, m ≤ k₀ →
      ∏ _i ∈ Finset.range m, q ^ (L - k₀) ≤
        ∏ i ∈ Finset.range m, ((q ^ (L - i) - 1) / (q ^ (k₀ - i) - 1)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 := ih (by omega)
      have h2 := hterm m (by omega)
      have hnn : 0 ≤ q ^ (L - k₀) := by positivity
      have hnnP : 0 ≤ ∏ _i ∈ Finset.range m, q ^ (L - k₀) := Finset.prod_nonneg fun _ _ => hnn
      exact mul_le_mul h1 h2 hnn (le_trans hnnP h1)
  exact hind k₀ le_rfl

/-- DVR `Hom` dimension bound in the Proof of Theorem C(ii) (Section 8):
for any finite list of cyclic summand lengths `e_j`, `∑ min(e_j, d) ≤ ∑ e_j`. -/
theorem hom_dvr_dim_le_length {ι : Type*} (s : Finset ι) (e : ι → ℕ) (d : ℕ) :
    ∑ j ∈ s, min (e j) d ≤ ∑ j ∈ s, e j :=
  Finset.sum_le_sum fun _ _ => min_le_left _ _

/-- Exact defect quadratic bound in Theorem C(iii) (Section 8):
for `0 ≤ c` and `a ≤ L`,
`(aL - a^2) + c(b - c) + a(b - c) = (a + c)(L + b - a - c) - c(L - a) ≤ (L + b)^2 / 4`. -/
theorem defect_quad_bound {a b c L : ℝ} (hc : 0 ≤ c) (haL : a ≤ L) :
    (a * L - a ^ 2) + c * (b - c) + a * (b - c) =
      (a + c) * (L + b - a - c) - c * (L - a) ∧
    (a * L - a ^ 2) + c * (b - c) + a * (b - c) ≤ (L + b) ^ 2 / 4 := by
  have hid : (a * L - a ^ 2) + c * (b - c) + a * (b - c) =
      (a + c) * (L + b - a - c) - c * (L - a) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : 0 ≤ c * (L - a) := mul_nonneg hc (by linarith)
  have h2 : (a + c) * (L + b - a - c) ≤ (L + b) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((a + c) - (L + b) / 2)]
  linarith

/-! ### Quantitative Hall-Mass, `GL_a(𝔽_q)` Reciprocal, and Line-Embedding Assembly (Theorems B–C) -/

/-- Exact cardinality `#GL_a(𝔽_q) = ∏_{i=0}^{a-1} (q^a - q^i)`. -/
def glCard (q a : ℕ) : ℕ :=
  ∏ i ∈ Finset.range a, (q ^ a - q ^ i)

/-- `#GL_a(𝔽_q) > 0` for every `q ≥ 2` and `a : ℕ`. -/
theorem glCard_pos {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : 0 < glCard q a := by
  unfold glCard
  refine Finset.prod_pos fun i hi => ?_
  have hlt : q ^ i < q ^ a := Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp hi)
  omega

/-- Exact density factorization `#GL_a(𝔽_q) = q^{a^2} ∏_{j=1}^a (1 - q^{-j})` over `ℝ`
(Section 7, Proof of Theorem B). -/
theorem glCard_eq_pow_mul_density {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    (glCard q a : ℝ) =
      (q : ℝ) ^ (a ^ 2) * ∏ j ∈ Finset.range a, (1 - (q : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  unfold glCard
  rw [Nat.cast_prod]
  have hpow : (q : ℝ) ^ (a ^ 2) = ∏ _i ∈ Finset.range a, (q : ℝ) ^ a := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, sq]
  have hreindex :
      ∏ j ∈ Finset.range a, (1 - (q : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) =
      ∏ i ∈ Finset.range a, (1 - (q : ℝ) ^ (-((a - i : ℕ) : ℤ))) := by
    refine Finset.prod_bij (fun j _ => a - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp hj₁
      have h2 := Finset.mem_range.mp hj₂
      omega
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      refine ⟨a - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsub : a - (a - 1 - j) = j + 1 := by omega
      rw [hsub]
  rw [hpow, hreindex, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i < a := Finset.mem_range.mp hi
  have hle : q ^ i ≤ q ^ a := Nat.pow_le_pow_right (by omega) (le_of_lt hi')
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, mul_sub, mul_one]
  congr 1
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  have hadd : i + (a - i) = a := Nat.add_sub_of_le (le_of_lt hi')
  have hne : (q : ℝ) ^ (a - i) ≠ 0 := by positivity
  rw [eq_div_iff hne, ← pow_add, hadd]

/-- Two-sided quantitative sharpness bounds for the Hall mass `1 / #GL_a(𝔽_q)` of the semisimple
module `𝔽_q^a` (Theorem B, Section 7):
`q^{-a^2} ≤ (#GL_a(𝔽_q))⁻¹ < 4 * q^{-a^2}`, with strict `<` on the left for every `a ≥ 1`. -/
theorem glCard_inv_bounds {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    (q : ℝ) ^ (-((a ^ 2 : ℕ) : ℤ)) ≤ (glCard q a : ℝ)⁻¹ ∧
    (1 ≤ a → (q : ℝ) ^ (-((a ^ 2 : ℕ) : ℤ)) < (glCard q a : ℝ)⁻¹) ∧
    (glCard q a : ℝ)⁻¹ < 4 * (q : ℝ) ^ (-((a ^ 2 : ℕ) : ℤ)) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpos_gl : (0 : ℝ) < (glCard q a : ℝ) := by exact_mod_cast glCard_pos hq a
  have hpos_pow : (0 : ℝ) < (q : ℝ) ^ (a ^ 2) := by positivity
  have hgl := gl_card_le_pow_sq hq a
  have hzpow : (q : ℝ) ^ (-((a ^ 2 : ℕ) : ℤ)) = ((q : ℝ) ^ (a ^ 2))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzpow]
  refine ⟨?_, ?_, ?_⟩
  · have hleR : (glCard q a : ℝ) ≤ (q : ℝ) ^ (a ^ 2) := by exact_mod_cast hgl.1
    exact (inv_le_inv₀ hpos_pow hpos_gl).mpr hleR
  · intro ha
    have hltR : (glCard q a : ℝ) < (q : ℝ) ^ (a ^ 2) := by exact_mod_cast hgl.2 ha
    exact (inv_lt_inv₀ hpos_pow hpos_gl).mpr hltR
  · have hdens := density_prod_pos_uniform hqR a
    have hdens_gt : (1 : ℝ) / 4 < ∏ j ∈ Finset.range a, (1 - (q : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) :=
      lt_of_lt_of_le hdens.1 hdens.2
    have hgl_gt : (q : ℝ) ^ (a ^ 2) / 4 < (glCard q a : ℝ) := by
      rw [glCard_eq_pow_mul_density hq a]
      nlinarith
    have hinv_lt : (glCard q a : ℝ)⁻¹ < ((q : ℝ) ^ (a ^ 2) / 4)⁻¹ :=
      (inv_lt_inv₀ hpos_gl (by positivity)).mpr hgl_gt
    have hrew : ((q : ℝ) ^ (a ^ 2) / 4)⁻¹ = 4 * ((q : ℝ) ^ (a ^ 2))⁻¹ := by
      field_simp
    rwa [hrew] at hinv_lt

/-- Inductive Hall-mass step-product bound and total profile-summed bound (Section 7, Proof of
Theorem B): combining step-by-step socle-extension mass ratios with `hall_mass_telescoping` and
`profile_count_bound` yields
`M m ≤ q^{C n - A_m^2}` and `(2^{n - 1} ∏ (b_i + 1)^3) * M m ≤ q^{(C + 4) n - A_m^2}`. -/
theorem hall_mass_step_product_bound {q m n : ℕ} (hq : 2 ≤ q) (C : ℤ)
    (bNat : ℕ → ℕ) (b A E : ℕ → ℤ) (M : ℕ → ℝ)
    (hb_pos : ∀ i ∈ Finset.range m, 1 ≤ bNat i)
    (hb_sum : ∑ i ∈ Finset.range m, bNat i = n)
    (hb_cast : ∀ i, i < m → b (i + 1) = (bNat i : ℤ))
    (hA0 : A 0 = 0) (hE0 : E 0 = 0)
    (hA_mono : ∀ i, i < m → A i ≤ A (i + 1))
    (hAE : ∀ i, i ≤ m → A i ≤ E i)
    (hbE_mono : ∀ i, 1 ≤ i → i < m → b i - E i ≤ b (i + 1) - E (i + 1))
    (hM0 : M 0 = 1)
    (hM_nn : ∀ i, i ≤ m → 0 ≤ M i)
    (hM_step : ∀ i, i < m →
      M (i + 1) ≤ M i * (q : ℝ) ^ (C * b (i + 1) -
        (b (i + 1) * (A (i + 1) - A i) +
          max 0 (A i + E (i + 1) - b (i + 1)) * (E (i + 1) - E i)))) :
    M m ≤ (q : ℝ) ^ (C * (n : ℤ) - A m ^ 2) ∧
    ((2 ^ (n - 1) * ∏ i ∈ Finset.range m, (bNat i + 1) ^ 3 : ℕ) : ℝ) * M m ≤
      (q : ℝ) ^ ((C + 4) * (n : ℤ) - A m ^ 2) := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqR_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR_pos
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  set stepExp : ℕ → ℤ := fun i =>
    b (i + 1) * (A (i + 1) - A i) +
      max 0 (A i + E (i + 1) - b (i + 1)) * (E (i + 1) - E i)
  have hind : ∀ k : ℕ, k ≤ m →
      M k ≤ (q : ℝ) ^ (∑ i ∈ Finset.range k, (C * b (i + 1) - stepExp i)) := by
    intro k
    induction k with
    | zero =>
      intro _; simp [hM0]
    | succ k ih =>
      intro hk
      have h1 := hM_step k (by omega)
      have h2 := ih (by omega)
      have hpow_nn : 0 ≤ (q : ℝ) ^ (C * b (k + 1) - stepExp k) := zpow_nonneg (le_of_lt hqR_pos) _
      have hmul : M k * (q : ℝ) ^ (C * b (k + 1) - stepExp k) ≤
          (q : ℝ) ^ (∑ i ∈ Finset.range k, (C * b (i + 1) - stepExp i)) *
            (q : ℝ) ^ (C * b (k + 1) - stepExp k) :=
        mul_le_mul_of_nonneg_right h2 hpow_nn
      rw [← zpow_add₀ hqR_ne, ← Finset.sum_range_succ] at hmul
      exact le_trans h1 hmul
  have hsum_b : ∑ i ∈ Finset.range m, b (i + 1) = (n : ℤ) := by
    have hcongr : ∑ i ∈ Finset.range m, b (i + 1) = ∑ i ∈ Finset.range m, (bNat i : ℤ) :=
      Finset.sum_congr rfl fun i hi => hb_cast i (Finset.mem_range.mp hi)
    rw [hcongr, ← Nat.cast_sum, hb_sum]
  have htel : A m ^ 2 ≤ ∑ i ∈ Finset.range m, stepExp i :=
    hall_mass_telescoping m b A E hA0 hE0 hA_mono hAE hbE_mono
  have hexp_le : ∑ i ∈ Finset.range m, (C * b (i + 1) - stepExp i) ≤ C * (n : ℤ) - A m ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_b]
    linarith
  have hMm : M m ≤ (q : ℝ) ^ (C * (n : ℤ) - A m ^ 2) :=
    le_trans (hind m le_rfl) (zpow_le_zpow_right₀ hqR_ge1 hexp_le)
  refine ⟨hMm, ?_⟩
  have hprof : ((2 ^ (n - 1) * ∏ i ∈ Finset.range m, (bNat i + 1) ^ 3 : ℕ) : ℝ) ≤
      (q : ℝ) ^ ((4 * n : ℕ) : ℤ) := by
    have hnat := profile_count_bound hq bNat hb_pos hb_sum
    have hR : ((2 ^ (n - 1) * ∏ i ∈ Finset.range m, (bNat i + 1) ^ 3 : ℕ) : ℝ) ≤ (q : ℝ) ^ (4 * n) := by
      exact_mod_cast hnat
    rw [zpow_natCast]
    exact hR
  have hmul_total :
      ((2 ^ (n - 1) * ∏ i ∈ Finset.range m, (bNat i + 1) ^ 3 : ℕ) : ℝ) * M m ≤
        (q : ℝ) ^ ((4 * n : ℕ) : ℤ) * (q : ℝ) ^ (C * (n : ℤ) - A m ^ 2) :=
    mul_le_mul hprof hMm (hM_nn m le_rfl) (zpow_nonneg (le_of_lt hqR_pos) _)
  rw [← zpow_add₀ hqR_ne] at hmul_total
  have hexp_eq : ((4 * n : ℕ) : ℤ) + (C * (n : ℤ) - A m ^ 2) = (C + 4) * (n : ℤ) - A m ^ 2 := by
    push_cast; ring
  rwa [hexp_eq] at hmul_total

/-- Summed DVR `Hom` dimension bound across `L` line embeddings (Theorem C(ii), Section 8):
for `L` line truncation lengths `d : Fin L → ℕ` and cyclic summand lengths `e : ι → ℕ` on `s`,
`∑_{ℓ=1}^L ∑_{j ∈ s} min(e_j, d_ℓ) ≤ L * ∑_{j ∈ s} e_j`. -/
theorem dvr_hom_line_embedding_bound {ι : Type*} (L : ℕ) (s : Finset ι)
    (e : ι → ℕ) (d : Fin L → ℕ) :
    ∑ ℓ : Fin L, ∑ j ∈ s, min (e j) (d ℓ) ≤ L * ∑ j ∈ s, e j := by
  calc ∑ ℓ : Fin L, ∑ j ∈ s, min (e j) (d ℓ)
      ≤ ∑ _ℓ : Fin L, ∑ j ∈ s, e j :=
        Finset.sum_le_sum fun ℓ _ => hom_dvr_dim_le_length s e (d ℓ)
    _ = L * ∑ j ∈ s, e j := by simp

/-- Per-class submodule-count step bound combining the DVR `Hom` bound `dimHom ≤ L * a` with the
Hall-mass bound `mass ≤ q^{C m - a^2}` (Theorem C(ii), Section 8). -/
theorem submodule_count_step_bound {q L a m dimHom : ℕ} {C : ℤ} {mass : ℝ}
    (hq : 2 ≤ q) (hdim : dimHom ≤ L * a)
    (hmass_nn : 0 ≤ mass) (hmass : mass ≤ (q : ℝ) ^ (C * (m : ℤ) - (a : ℤ) ^ 2)) :
    (q : ℝ) ^ (dimHom : ℤ) * mass ≤
      (q : ℝ) ^ ((a : ℤ) * (L : ℤ) - (a : ℤ) ^ 2 + C * (m : ℤ)) := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqR_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR_pos
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hdimZ : (dimHom : ℤ) ≤ (L : ℤ) * (a : ℤ) := by exact_mod_cast hdim
  have hpow : (q : ℝ) ^ (dimHom : ℤ) ≤ (q : ℝ) ^ ((L : ℤ) * (a : ℤ)) :=
    zpow_le_zpow_right₀ hqR_ge1 hdimZ
  have hmul := mul_le_mul hpow hmass hmass_nn (zpow_nonneg (le_of_lt hqR_pos) _)
  rw [← zpow_add₀ hqR_ne] at hmul
  have hexp : (L : ℤ) * (a : ℤ) + (C * (m : ℤ) - (a : ℤ) ^ 2) =
      (a : ℤ) * (L : ℤ) - (a : ℤ) ^ 2 + C * (m : ℤ) := by ring
  rwa [hexp] at hmul

end BrianconIarrobinoHallMassHankel
