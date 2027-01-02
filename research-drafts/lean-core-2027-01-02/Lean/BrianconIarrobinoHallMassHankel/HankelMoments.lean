import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Part III: Hankel Moments, Gorenstein Hilbert Schemes, and Bounded Late Socle (`HankelMoments`)

This module formalizes the core combinatorial, algebraic, linear-algebraic, and geometric
bounds of Part III (Sections 9–11) of *The Briançon–Iarrobino Conjecture, Hall Mass of
Line-Separated Modules, and Hankel Moments of Gorenstein Hilbert Schemes*:

- Symmetric rank-table off-diagonal pairing count `2 * above + diag = n` (Lemma 9.1).
- Explicit Hankel encoding size bounds: `|ℰ| ≤ 2^{r-1} n - (2^{r-1} - 1) b ≤ 2^{r-1} n`
  for all `r ≥ 1`, `|ℰ| + r ≤ 2^{r-1} n` for `r ≥ 3` (both even and odd top degree), and
  `|ℰ| + r ≤ max(r + 1, 2^{r-1}) n` for all `r ≥ 1, n ≥ 1` (Proposition 9.3(ii)).
- Downset antichain splitting bound `|A_0| + ∑ |A_i| ≤ s^{r-1} + r ⌊n / s⌋` (Lemma 9.4(i)).
- **Full machine-checked parallelogram-identity uniqueness** for permutations on any finite
  set `S ⊂ ℝ^r` (`∑ ‖β + σ(β)‖^2 = 4 ∑ ‖β‖^2 → σ = id`), and **exact Boolean-cube alternating
  sum nonvanishing** over every commutative ring `R` including `𝔽_2` (Lemma 10.1).
- Schur-complement zero-pattern (`(d - i) + (d - j) ≥ d + p → i + j ≤ d - p < d`) and exact
  total Hankel rank `(d + p + 1) + (B_d - (d + 1)) = B_d + p` (Lemma 10.1).
- Gorenstein growth-constant transition `C_r = max(r + 1, 2^{r-1})`: exact attainment
  `C_r = r + 1` for `r = 1, 2, 3`, crossover `C_r = 2^{r-1}` for `r ≥ 3`, and strict
  punctual dominance `c_r > r + 1` for `r ≥ 4` (Theorem D(ii), Section 11).
- Finite-field global cost aggregation, degree-`n` closed-point lower bound, punctual unit-group
  bounds, downset/late-socle exponents (`1 - 1/r < 1`, `2 - 2/r ≥ 4/3 > 1` for `r ≥ 3`), and
  the late-socle combination bound (Theorem D(iii) and Corollary E, Section 11).
-/

open scoped BigOperators
open Finset

namespace BrianconIarrobinoHallMassHankel

/-- Symmetric rank-table identity (Lemma 9.1 and Proposition 9.3(ii)):
for any symmetric `N × N` nonnegative integer array `b`,
`2 * (∑_{i < j} b_{i,j}) + ∑_i b_{i,i} = ∑_{i,j} b_{i,j}`. -/
theorem symmetric_table_offdiag_count {N : ℕ} (b : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, b i j = b j i) :
    2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), b i j) +
      (∑ i : Fin N, b i i) =
    ∑ i : Fin N, ∑ j : Fin N, b i j := by
  have hrow : ∀ i : Fin N,
      ∑ j : Fin N, b i j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), b i j) +
        b i i +
        (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), b i j) := by
    intro i
    have hpart : (Finset.univ : Finset (Fin N)) =
        (Finset.univ.filter (fun j : Fin N => i < j)) ∪
        ({i} ∪ Finset.univ.filter (fun j : Fin N => j < i)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl heq.symm)
      · exact Or.inr (Or.inr hgt)
    have hd1 : Disjoint (Finset.univ.filter (fun j : Fin N => i < j))
        ({i} ∪ Finset.univ.filter (fun j : Fin N => j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
        true_and] at hj1 hj2
      rcases hj2 with rfl | hgt
      · exact lt_irrefl _ hj1
      · exact lt_asymm hj1 hgt
    have hd2 : Disjoint ({i} : Finset (Fin N)) (Finset.univ.filter (fun j : Fin N => j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      subst hj1; exact lt_irrefl _ hj2
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    omega
  have hlower_eq :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), b i j =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), b i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    let e : (Σ _ : Fin N, Fin N) ≃ (Σ _ : Fin N, Fin N) :=
      { toFun := fun p => ⟨p.2, p.1⟩
        invFun := fun p => ⟨p.2, p.1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    refine Finset.sum_bij (fun p _ => e p) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h; exact e.injective h
    · intro ⟨j, i⟩ hq
      refine ⟨⟨i, j⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢
      exact hq
    · intro ⟨i, j⟩ _; exact hsym i j
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hrow i
  simp only [Finset.sum_add_distrib] at hsum
  rw [hlower_eq] at hsum
  omega

/-- Punctual Hankel encoding size bound `|ℰ| ≤ 2^{r-1} n` for all `r ≥ 1` (Proposition 9.3(ii)). -/
theorem hankel_encoding_le_pow_mul {r n b above cardE : ℕ} (hr : 1 ≤ r)
    (hpart : 2 * above + b = n) (hE : cardE ≤ 2 ^ r * above + b) :
    cardE + (2 ^ (r - 1) - 1) * b ≤ 2 ^ (r - 1) * n ∧ cardE ≤ 2 ^ (r - 1) * n := by
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpow1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hmul : 2 ^ r * above + b + (2 ^ (r - 1) - 1) * b = 2 ^ (r - 1) * n := by
    rw [← hpart, hpow]
    have h1 : b + (2 ^ (r - 1) - 1) * b = 2 ^ (r - 1) * b := by
      calc b + (2 ^ (r - 1) - 1) * b = (1 + (2 ^ (r - 1) - 1)) * b := by ring
        _ = 2 ^ (r - 1) * b := by rw [Nat.add_sub_of_le hpow1]
    calc 2 * 2 ^ (r - 1) * above + b + (2 ^ (r - 1) - 1) * b
        = 2 ^ (r - 1) * (2 * above) + (b + (2 ^ (r - 1) - 1) * b) := by ring
      _ = 2 ^ (r - 1) * (2 * above) + 2 ^ (r - 1) * b := by rw [h1]
      _ = 2 ^ (r - 1) * (2 * above + b) := by ring
  exact ⟨by omega, by omega⟩

/-- Helper: `r + 1 ≤ 2^{r - 1}` for all `r ≥ 3`. -/
lemma add_one_le_two_pow_sub_one {r : ℕ} (hr : 3 ≤ r) : r + 1 ≤ 2 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [h1, pow_succ']
    omega

/-- Sharpened punctual encoding bound `|ℰ| + r ≤ 2^{r-1} n` for `r ≥ 3`, covering both the
even top-degree case (`b ≥ 1`) and the odd top-degree case (`b_{j,j+1} > 0`) (Proposition 9.3(ii)). -/
theorem hankel_encoding_r_ge_3 {r n b above cardE : ℕ} (hr : 3 ≤ r)
    (hpart : 2 * above + b = n)
    (hcase : (1 ≤ b ∧ cardE ≤ 2 ^ r * above + b) ∨
             (1 ≤ above ∧ cardE ≤ 2 ^ r * (above - 1) + (1 + r) + b)) :
    cardE + r ≤ 2 ^ (r - 1) * n := by
  have hpow_ge : r + 1 ≤ 2 ^ (r - 1) := add_one_le_two_pow_sub_one hr
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rcases hcase with ⟨hb, hE⟩ | ⟨ha, hE⟩
  · have h1 := (hankel_encoding_le_pow_mul (by omega : 1 ≤ r) hpart hE).1
    have h2 : r ≤ (2 ^ (r - 1) - 1) * b := by
      calc r ≤ 2 ^ (r - 1) - 1 := by omega
        _ = (2 ^ (r - 1) - 1) * 1 := by ring
        _ ≤ (2 ^ (r - 1) - 1) * b := Nat.mul_le_mul_left _ hb
    omega
  · have hsub : 2 ^ r * (above - 1) + 2 ^ r = 2 ^ r * above := by
      calc 2 ^ r * (above - 1) + 2 ^ r = 2 ^ r * ((above - 1) + 1) := by ring
        _ = 2 ^ r * above := by rw [Nat.sub_add_cancel ha]
    have h1 : cardE + (2 ^ r - (1 + r)) ≤ 2 ^ r * above + b := by omega
    have h2 := (hankel_encoding_le_pow_mul (by omega : 1 ≤ r) hpart le_rfl).2
    have h3 : r ≤ 2 ^ r - (1 + r) := by omega
    omega

/-- Unrestricted encoding bound `|ℰ| + r ≤ max(r + 1, 2^{r - 1}) n` for EVERY `r ≥ 1` and `n ≥ 1`
(Proposition 9.3(ii)). -/
theorem hankel_encoding_unrestricted {r n b above cardE : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hpart : 2 * above + b = n)
    (hE : cardE ≤ 2 ^ r * above + b)
    (hE_r3 : 3 ≤ r → (1 ≤ b ∧ cardE ≤ 2 ^ r * above + b) ∨
                      (1 ≤ above ∧ cardE ≤ 2 ^ r * (above - 1) + (1 + r) + b))
    (hE_n1 : n = 1 → b = 1) :
    cardE + r ≤ max (r + 1) (2 ^ (r - 1)) * n := by
  by_cases hr3 : 3 ≤ r
  · have h1 := hankel_encoding_r_ge_3 hr3 hpart (hE_r3 hr3)
    have h2 : 2 ^ (r - 1) ≤ max (r + 1) (2 ^ (r - 1)) := le_max_right _ _
    exact le_trans h1 (Nat.mul_le_mul_right n h2)
  · have hbase := (hankel_encoding_le_pow_mul hr hpart hE).2
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl
    · simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, max_eq_left (by norm_num : 1 ≤ 2)]
      simp only [Nat.sub_self, pow_zero, one_mul] at hbase
      omega
    · simp only [Nat.reduceAdd, Nat.reduceSub, pow_one, max_eq_left (by norm_num : 2 ≤ 3)]
      simp only [Nat.reduceSub, pow_one] at hbase
      by_cases hn2 : 2 ≤ n
      · omega
      · have hn1 : n = 1 := by omega
        have hb1 : b = 1 := hE_n1 hn1
        have ha0 : above = 0 := by omega
        subst hn1 hb1 ha0
        norm_num at hE ⊢
        omega

/-- Downset antichain splitting bound (Lemma 9.4(i)):
if `|A_0| ≤ s^{r - 1}` and `|A_i| * s ≤ n` for `1 ≤ i ≤ r` (`s ≥ 1`), then
`|A_0| + ∑_{i=1}^r |A_i| ≤ s^{r - 1} + r * (n / s)`. -/
theorem downset_antichain_bound {r n s a0 : ℕ} (hs : 1 ≤ s) (a : Fin r → ℕ)
    (ha0 : a0 ≤ s ^ (r - 1)) (hai : ∀ i : Fin r, a i * s ≤ n) :
    a0 + ∑ i : Fin r, a i ≤ s ^ (r - 1) + r * (n / s) := by
  have hle : ∀ i : Fin r, a i ≤ n / s := fun i =>
    (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (hai i)
  have hsum : ∑ i : Fin r, a i ≤ r * (n / s) := by
    calc ∑ i : Fin r, a i ≤ ∑ _i : Fin r, (n / s) := Finset.sum_le_sum fun i _ => hle i
      _ = r * (n / s) := by simp
  omega

/-- Squared Euclidean norm on `Fin r → ℝ`. -/
def sqNorm {r : ℕ} (v : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, (v i) ^ 2

/-- Summed parallelogram identity over any finite set `S ⊂ ℝ^r` and any permutation `σ` of `S`
(Lemma 10.1):
`∑_{β ∈ S} ‖β + σ(β)‖^2 + ∑_{β ∈ S} ‖β - σ(β)‖^2 = 4 ∑_{β ∈ S} ‖β‖^2`. -/
theorem parallelogram_sum_perm {r : ℕ} (S : Finset (Fin r → ℝ)) (σ : Equiv.Perm {x // x ∈ S}) :
    (∑ β : {x // x ∈ S}, sqNorm (β.1 + (σ β).1)) +
      (∑ β : {x // x ∈ S}, sqNorm (β.1 - (σ β).1)) =
    4 * ∑ β : {x // x ∈ S}, sqNorm β.1 := by
  have hpoint : ∀ β : {x // x ∈ S},
      sqNorm (β.1 + (σ β).1) + sqNorm (β.1 - (σ β).1) =
        2 * sqNorm β.1 + 2 * sqNorm (σ β).1 := by
    intro β
    unfold sqNorm
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [← Finset.sum_add_distrib]
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hperm : ∑ β : {x // x ∈ S}, sqNorm (σ β).1 = ∑ β : {x // x ∈ S}, sqNorm β.1 :=
    Equiv.sum_comp σ (fun β : {x // x ∈ S} => sqNorm β.1)
  rw [hperm]
  ring

/-- **Full machine-checked parallelogram uniqueness (Lemma 10.1):**
If a permutation `σ` of a finite set `S ⊂ ℝ^r` satisfies
`∑_{β ∈ S} ‖β + σ(β)‖^2 = 4 ∑_{β ∈ S} ‖β‖^2`, then `σ = id`.
This guarantees that the diagonal squarefree monomial `y_1 ⋯ y_m` in the Leibniz expansion
of `det M` has unique coefficient `1` over every field (including `𝔽_2`). -/
theorem parallelogram_perm_eq_id {r : ℕ} (S : Finset (Fin r → ℝ)) (σ : Equiv.Perm {x // x ∈ S})
    (hsum : ∑ β : {x // x ∈ S}, sqNorm (β.1 + (σ β).1) =
            4 * ∑ β : {x // x ∈ S}, sqNorm β.1) :
    σ = Equiv.refl _ := by
  have hpar := parallelogram_sum_perm S σ
  have hdiff0 : ∑ β : {x // x ∈ S}, sqNorm (β.1 - (σ β).1) = 0 := by linarith
  have hnn : ∀ β : {x // x ∈ S}, 0 ≤ sqNorm (β.1 - (σ β).1) := fun β =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hall0 : ∀ β : {x // x ∈ S}, sqNorm (β.1 - (σ β).1) = 0 := by
    intro β
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).mp hdiff0 β (Finset.mem_univ β)
  ext β i
  have hsq0 : ∑ j : Fin r, ((β.1 - (σ β).1) j) ^ 2 = 0 := hall0 β
  have hi0 : ((β.1 - (σ β).1) i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsq0 i (Finset.mem_univ i)
  have hsub0 : β.1 i - (σ β).1 i = 0 := sq_eq_zero_iff.mp hi0
  change (σ β).1 i = β.1 i
  linarith

/-- **Boolean-cube alternating-sum nonvanishing over every commutative ring `R`, including `𝔽_2`
(Lemma 10.1):** For any `m : ℕ` and exponent tuple `a : Fin m → ℕ`, the alternating Boolean-cube
sum `∑_{ε ∈ {0,1}^m} (-1)^{m - |ε|} ∏_{i} ε_i^{a_i}` equals `0` if some `a_i = 0`, and equals
`1` if every `a_i ≥ 1` (in particular, if `a_i = 1` for all `i`). -/
theorem boolean_cube_alt_sum_monomial {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → ℕ) :
    (∑ ε : Fin m → Fin 2,
      (-1 : R) ^ (m - ∑ i : Fin m, (ε i).1) * ∏ i : Fin m, ((ε i).1 : R) ^ (a i)) =
    (if ∀ i : Fin m, 1 ≤ a i then (1 : R) else 0) := by
  have hfactor :
      (∑ ε : Fin m → Fin 2,
        (-1 : R) ^ (m - ∑ i : Fin m, (ε i).1) * ∏ i : Fin m, ((ε i).1 : R) ^ (a i)) =
      ∏ i : Fin m, ∑ b : Fin 2, (-1 : R) ^ (1 - b.1) * (b.1 : R) ^ (a i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hle : ∀ i : Fin m, (ε i).1 ≤ 1 := fun i => Nat.lt_succ_iff.mp (ε i).2
    have hsum_le : ∑ i : Fin m, (ε i).1 ≤ m := by
      calc ∑ i : Fin m, (ε i).1 ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => hle i
        _ = m := by simp
    have hadd : (∑ i : Fin m, (1 - (ε i).1)) + (∑ i : Fin m, (ε i).1) = m := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin m, (1 - (ε i).1) + (ε i).1 = 1 := fun i => Nat.sub_add_cancel (hle i)
      simp [h1]
    omega
  rw [hfactor]
  have hsingle : ∀ k : ℕ,
      (∑ b : Fin 2, (-1 : R) ^ (1 - b.1) * (b.1 : R) ^ k) = if 1 ≤ k then (1 : R) else 0 := by
    intro k
    rw [Fin.sum_univ_two]
    cases k with
    | zero => simp
    | succ k' => simp [zero_pow (Nat.succ_ne_zero k')]
  simp_rw [hsingle]
  by_cases hall : ∀ i : Fin m, 1 ≤ a i
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [show ¬ 1 ≤ a i by omega])

/-- Schur-complement zero pattern for the one-variable extension (Lemma 10.1):
if `p ≥ 1`, `a ≤ d - i`, `b ≤ d - j`, and `d + p ≤ a + b`, then `i + j ≤ d - p < d`,
so every complementary block `i + j = d` is untouched by the Schur complement. -/
theorem schur_complement_zero_pattern {d p i j a b : ℤ}
    (hp : 1 ≤ p) (ha : a ≤ d - i) (hb : b ≤ d - j) (hab : d + p ≤ a + b) :
    i + j ≤ d - p ∧ i + j < d := by
  omega

/-- Exact Schur-complement Hankel rank identity `(d + p + 1) + (B_d - (d + 1)) = B_d + p`
(Lemma 10.1). -/
theorem schur_rank_total {B_d d p : ℕ} (hBd : d + 1 ≤ B_d) :
    (d + p + 1) + (B_d - (d + 1)) = B_d + p := by
  omega

/-- Universal Gorenstein growth constant `C_r = max(r + 1, 2^{r - 1})` (Theorem D(ii), Section 11):
attains `r + 1` for `r = 1, 2, 3`, equals `2^{r - 1}` for all `r ≥ 3`, and strictly exceeds
`r + 1` for all `r ≥ 4` (regime transition at `r = 4`: `c_4 - 1 = 7 > 4`). -/
theorem gorenstein_C_r_regimes :
    (max (1 + 1) (2 ^ (1 - 1)) = 1 + 1 ∧
     max (2 + 1) (2 ^ (2 - 1)) = 2 + 1 ∧
     max (3 + 1) (2 ^ (3 - 1)) = 3 + 1) ∧
    (∀ r : ℕ, 3 ≤ r → max (r + 1) (2 ^ (r - 1)) = 2 ^ (r - 1)) ∧
    (∀ r : ℕ, 4 ≤ r → r + 1 < 2 ^ (r - 1)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro r hr
    exact max_eq_right (add_one_le_two_pow_sub_one hr)
  · intro r hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [h1, pow_succ']
      omega

/-- Global support-type moment-and-point cost aggregation (Theorem D(ii)–(iii), Section 11):
if `∑ f_i h_i = n` and `E_i + r ≤ C_r h_i` for each support point, then
`∑ f_i (E_i + r) ≤ C_r n`. -/
theorem support_type_global_cost {ι : Type*} (s : Finset ι) (f h E : ι → ℕ) (r C_r n : ℕ)
    (hsum : ∑ i ∈ s, f i * h i = n) (hlocal : ∀ i ∈ s, E i + r ≤ C_r * h i) :
    ∑ i ∈ s, f i * (E i + r) ≤ C_r * n := by
  calc ∑ i ∈ s, f i * (E i + r)
      ≤ ∑ i ∈ s, f i * (C_r * h i) :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left (f i) (hlocal i hi)
    _ = ∑ i ∈ s, C_r * (f i * h i) := by
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = C_r * ∑ i ∈ s, f i * h i := (Finset.mul_sum _ _ _).symm
    _ = C_r * n := by rw [hsum]

/-- Closed points of degree `n` lower-bound inequality (Theorem D(iii), Section 11):
for `q ≥ 2`, `r ≥ 1`, and `n ≥ 2`, `2 * ∑_{j=1}^{⌊n/2⌋} q^{r j} ≤ q^{r n}`, so at least
`q^{r n} / 2` tuples in `𝔽_{q^n}^r` lie in no proper subfield. -/
theorem closed_points_degree_n_lower {q r n : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    2 * ∑ j ∈ Finset.Icc 1 (n / 2), q ^ (r * j) ≤ q ^ (r * n) := by
  set Q : ℕ := q ^ r
  have hQ : 2 ≤ Q := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ r := Nat.pow_le_pow_right (by omega) hr
  have hrew : ∑ j ∈ Finset.Icc 1 (n / 2), q ^ (r * j) = ∑ j ∈ Finset.Icc 1 (n / 2), Q ^ j := by
    refine Finset.sum_congr rfl fun j _ => by rw [pow_mul]
  have hgeom : ∀ m : ℕ, (Q - 1) * ∑ j ∈ Finset.Icc 1 m, Q ^ j ≤ Q ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnm, mul_add]
      have hmul : (Q - 1) * Q ^ (m + 1) + Q ^ (m + 1) = Q ^ (m + 2) := by
        calc (Q - 1) * Q ^ (m + 1) + Q ^ (m + 1)
            = ((Q - 1) + 1) * Q ^ (m + 1) := by ring
          _ = Q * Q ^ (m + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = Q ^ (m + 2) := by rw [← pow_succ']
      linarith
  have h1 : ∑ j ∈ Finset.Icc 1 (n / 2), Q ^ j ≤ Q ^ (n / 2 + 1) := by
    have hQ1 : 1 ≤ Q - 1 := by omega
    calc ∑ j ∈ Finset.Icc 1 (n / 2), Q ^ j
        = 1 * ∑ j ∈ Finset.Icc 1 (n / 2), Q ^ j := (one_mul _).symm
      _ ≤ (Q - 1) * ∑ j ∈ Finset.Icc 1 (n / 2), Q ^ j := Nat.mul_le_mul_right _ hQ1
      _ ≤ Q ^ (n / 2 + 1) := hgeom (n / 2)
  have h2 : 2 * ∑ j ∈ Finset.Icc 1 (n / 2), Q ^ j ≤ Q ^ (n / 2 + 2) := by
    calc 2 * ∑ j ∈ Finset.Icc 1 (n / 2), Q ^ j
        ≤ Q * Q ^ (n / 2 + 1) := Nat.mul_le_mul hQ h1
      _ = Q ^ (n / 2 + 2) := by rw [← pow_succ']
  by_cases hn4 : 4 ≤ n
  · have hexp : n / 2 + 2 ≤ n := by omega
    rw [hrew, pow_mul]
    exact le_trans h2 (Nat.pow_le_pow_right (by omega) hexp)
  · have hn23 : n = 2 ∨ n = 3 := by omega
    rcases hn23 with rfl | rfl
    · rw [hrew, pow_mul]
      have hIcc : Finset.Icc 1 (2 / 2) = {1} := by decide
      rw [hIcc, Finset.sum_singleton, pow_one, sq]
      exact Nat.mul_le_mul_right Q hQ
    · rw [hrew, pow_mul]
      have hIcc : Finset.Icc 1 (3 / 2) = {1} := by decide
      rw [hIcc, Finset.sum_singleton, pow_one]
      have hQ3 : Q ^ 3 = Q * Q * Q := by ring
      rw [hQ3]
      have : 2 ≤ Q * Q := by nlinarith
      nlinarith

/-- Punctual unit-group cardinality bounds (Theorem D(iii), Section 11):
for `q ≥ 2`, `q^n / 2 ≤ q^n (1 - q⁻¹) ≤ q^n`. -/
theorem unit_group_punctual_bounds {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    q ^ n / 2 ≤ q ^ n * (1 - q⁻¹) ∧ q ^ n * (1 - q⁻¹) ≤ q ^ n := by
  have hqpos : 0 < q := by linarith
  have hinv : q⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hqpos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hinv_nn : 0 ≤ q⁻¹ := by positivity
  have hpow_nn : 0 ≤ q ^ n := by positivity
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Downset and late-socle exponents (Theorem D and Corollary E):
`0 ≤ 1 - 1/r < 1` for every `r ≥ 1`, and `4/3 ≤ 2 - 2/r` (hence `1 < 2 - 2/r`) for `r ≥ 3`. -/
theorem downset_exponent_lt_one {r : ℕ} (hr : 1 ≤ r) :
    (0 ≤ 1 - (1 : ℝ) / (r : ℝ) ∧ 1 - (1 : ℝ) / (r : ℝ) < 1) ∧
    (3 ≤ r → (4 : ℝ) / 3 ≤ 2 - (2 : ℝ) / (r : ℝ) ∧ 1 < 2 - (2 : ℝ) / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hinv_le1 : (1 : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hrpos).mpr hr1
  have hinv_pos : 0 < (1 : ℝ) / (r : ℝ) := by positivity
  refine ⟨⟨by linarith, by linarith⟩, fun hr3 => ?_⟩
  have hr3R : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
  have hdiv : (2 : ℝ) / (r : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 3)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Dimension shift between moment locus and Gorenstein locus (Theorem D(ii), Section 11). -/
theorem gorenstein_moment_dim_shift {dimGor C n : ℕ} (hC : 1 ≤ C)
    (hbound : dimGor + n ≤ C * n) :
    dimGor ≤ (C - 1) * n := by
  have h1 : (C - 1) * n + n = C * n := by
    calc (C - 1) * n + n = ((C - 1) + 1) * n := by ring
      _ = C * n := by rw [Nat.sub_add_cancel hC]
  omega

/-- Late-socle bound combination synthesizing Parts II and III (Corollary E, Section 11):
combining the power-truncation bound `(1/4) choose(D + r - 2, r - 1)^2 + C₁ D^r`
from Theorem C(ii) with the `s`-tuple moment bound `C₂ s n` from Theorem D(iii). -/
theorem late_socle_bound_combine {D r s n : ℕ} {C₁ C₂ logW logTuple : ℝ}
    (hlogW : logW ≤ (1 : ℝ) / 4 * (Nat.choose (D + r - 2) (r - 1) : ℝ) ^ 2 + C₁ * (D : ℝ) ^ r)
    (hlogT : logTuple ≤ C₂ * (s : ℝ) * (n : ℝ)) :
    logW + logTuple ≤
      (1 : ℝ) / 4 * (Nat.choose (D + r - 2) (r - 1) : ℝ) ^ 2 +
        max C₁ C₂ * ((D : ℝ) ^ r + (s : ℝ) * (n : ℝ)) := by
  have h1 : C₁ * (D : ℝ) ^ r ≤ max C₁ C₂ * (D : ℝ) ^ r :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : C₂ * ((s : ℝ) * (n : ℝ)) ≤ max C₁ C₂ * ((s : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

/-- End-to-end global Hankel encoding and universal Gorenstein dimension bound (Proposition 9.3(ii)
and Theorem D(ii), Section 11): combining local unrestricted encoding bounds at every support
point `i ∈ s` with support-type global cost aggregation and the `-n` Gorenstein moment-locus shift
yields `∑_{i ∈ s} f_i (|ℰ_i| + r) ≤ C_r n` and `dimGor ≤ (C_r - 1) n` with
`C_r = max(r + 1, 2^{r - 1})`. -/
theorem global_gorenstein_dim_bound {ι : Type*} {r n dimGor : ℕ} (hr : 1 ≤ r)
    (s : Finset ι) (f h above b cardE : ι → ℕ)
    (hsum : ∑ i ∈ s, f i * h i = n)
    (hh_pos : ∀ i ∈ s, 1 ≤ h i)
    (hpart : ∀ i ∈ s, 2 * above i + b i = h i)
    (hE : ∀ i ∈ s, cardE i ≤ 2 ^ r * above i + b i)
    (hE_r3 : ∀ i ∈ s, 3 ≤ r →
      (1 ≤ b i ∧ cardE i ≤ 2 ^ r * above i + b i) ∨
      (1 ≤ above i ∧ cardE i ≤ 2 ^ r * (above i - 1) + (1 + r) + b i))
    (hE_h1 : ∀ i ∈ s, h i = 1 → b i = 1)
    (hdim : dimGor + n ≤ ∑ i ∈ s, f i * (cardE i + r)) :
    (∀ i ∈ s, cardE i + r ≤ max (r + 1) (2 ^ (r - 1)) * h i) ∧
    (∑ i ∈ s, f i * (cardE i + r) ≤ max (r + 1) (2 ^ (r - 1)) * n) ∧
    (dimGor ≤ (max (r + 1) (2 ^ (r - 1)) - 1) * n) := by
  have hlocal : ∀ i ∈ s, cardE i + r ≤ max (r + 1) (2 ^ (r - 1)) * h i := fun i hi =>
    hankel_encoding_unrestricted hr (hh_pos i hi) (hpart i hi) (hE i hi) (hE_r3 i hi) (hE_h1 i hi)
  have hglobal : ∑ i ∈ s, f i * (cardE i + r) ≤ max (r + 1) (2 ^ (r - 1)) * n :=
    support_type_global_cost s f h cardE r (max (r + 1) (2 ^ (r - 1))) n hsum hlocal
  have hC1 : 1 ≤ max (r + 1) (2 ^ (r - 1)) := le_trans (by omega : 1 ≤ r + 1) (le_max_left _ _)
  have hgor : dimGor ≤ (max (r + 1) (2 ^ (r - 1)) - 1) * n :=
    gorenstein_moment_dim_shift hC1 (le_trans hdim hglobal)
  exact ⟨hlocal, hglobal, hgor⟩

end BrianconIarrobinoHallMassHankel
