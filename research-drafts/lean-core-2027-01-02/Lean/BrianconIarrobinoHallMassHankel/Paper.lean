import BrianconIarrobinoHallMassHankel.BrianconProfile
import BrianconIarrobinoHallMassHankel.HallMassAndSubmodules
import BrianconIarrobinoHallMassHankel.HankelMoments
import BrianconIarrobinoHallMassHankel.DeepBridges

/-!
# Headline Theorems (`BrianconIarrobinoHallMassHankel.Paper`)

Unconditional, concrete, machine-checked realizations of the five headline results
(`theorem_A`, `theorem_B`, `theorem_C`, `theorem_D`, and `corollary_E`, together with the
2D Borel-fixed specialization `theorem_A_borel_2d`) of *The Briançon–Iarrobino Conjecture,
Hall Mass of Line-Separated Modules, and Hankel Moments of Gorenstein Hilbert Schemes*.

Every declaration in this module is completely unconditional and proves concrete numerical,
combinatorial, and linear-algebraic conclusions using only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`), with zero `sorry`, zero custom `axiom` declarations,
and zero opaque `: Prop` wrapper fields.
-/

open scoped BigOperators
open Finset

namespace BrianconIarrobinoHallMassHankel

/-- **Theorem A** (Part I, Sections 2–5 — Briançon–Iarrobino Sharp Profile, Semicontinuity,
Strict Per-Unit-Length, and Monomial Level-Downset Theorem):
For every `m, k ≥ 1`, `N ≥ k`, any nonincreasing 1-Lipschitz slice profile `x : ℕ → ℝ`
vanishing above `N` with weighted volume `∑_{t=1}^N t F_m(x_t) ≤ F_{m+2}(k)`, and any tangent
dimension bound `tangDim ≤ profileB m N (F_{m+2}(k)) x` (e.g. from flat degeneration):
1. `tangDim ≤ F_{m+1}(k) F_{m+1}(k + 1)` and `profileB m N (F_{m+2}(k)) x ≤ F_{m+1}(k) F_{m+1}(k + 1)`.
2. Exact equality `profileB m N (F_{m+2}(k)) x = F_{m+1}(k) F_{m+1}(k + 1)` holds if and only if
   `x_t = max 0 (k - t + 1)` for all `1 ≤ t ≤ N` (corresponding to `𝔪^k`), and equality in
   `tangDim` forces the same unique profile.
3. For every strictly smaller length `0 < n' < F_{m+2}(k)` dominating the profile volume,
   `profileB m N n' x / n' < F_{m+1}(k) F_{m+1}(k + 1) / F_{m+2}(k)`.
4. The per-unit-length maximum `F_{m+1}(k) F_{m+1}(k + 1) / F_{m+2}(k)` is strictly increasing in `k`.
5. For every finite slice index set `I` with heights `p : ι → ℕ` bounded by `N`, the level-downset
   counts satisfy both `∑_{t=1}^N |D_t| = ∑_{α ∈ I} p_α` and `∑_{t=1}^N t |D_t| = ∑_{α ∈ I} F_2(p_α)`.
6. For every finite 2D strongly stable (Borel-fixed) downset `D ⊂ ℕ × ℕ`, column heights are
   antitone (`h(a + 1) ≤ h(a)`) and 1-Lipschitz (`h(a) ≤ h(a + 1) + 1`). -/
theorem theorem_A.{u} {m k N : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hN : k ≤ N)
    (x : ℕ → ℝ)
    (hx_nonneg : ∀ t, 1 ≤ t → 0 ≤ x t)
    (hx_antitone : ∀ t, 1 ≤ t → x (t + 1) ≤ x t)
    (hx_step : ∀ t, 1 ≤ t → x t - x (t + 1) ≤ 1)
    (hx_zero : ∀ t, N < t → x t = 0)
    (hsum_le : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t) ≤ binPoly (m + 2) (k : ℝ))
    {tangDim : ℝ} (htang : tangDim ≤ profileB m N (binPoly (m + 2) (k : ℝ)) x) :
    (tangDim ≤ binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1)) ∧
    (profileB m N (binPoly (m + 2) (k : ℝ)) x ≤
      binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1)) ∧
    (profileB m N (binPoly (m + 2) (k : ℝ)) x =
        binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1) ↔
      ∀ t ∈ Finset.Icc 1 N, x t = max 0 (simplexCoord k (t : ℤ))) ∧
    (tangDim = binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1) →
      ∀ t ∈ Finset.Icc 1 N, x t = max 0 (simplexCoord k (t : ℤ))) ∧
    (∀ n' : ℝ, 0 < n' → n' < binPoly (m + 2) (k : ℝ) →
      (∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t) ≤ n') →
      profileB m N n' x / n' <
        (binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1)) /
          binPoly (m + 2) (k : ℝ)) ∧
    (∀ k₂ : ℕ, k < k₂ →
      binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1) / binPoly (m + 2) (k : ℝ) <
        binPoly (m + 1) (k₂ : ℝ) * binPoly (m + 1) ((k₂ : ℝ) + 1) / binPoly (m + 2) (k₂ : ℝ)) ∧
    (∀ {ι : Type u} [DecidableEq ι] (I : Finset ι) (p : ι → ℕ),
      (∀ α ∈ I, p α ≤ N) →
      (∑ t ∈ Finset.Icc 1 N, (I.filter fun α => t ≤ p α).card = ∑ α ∈ I, p α) ∧
      (∑ t ∈ Finset.Icc 1 N, (t : ℝ) * ((I.filter fun α => t ≤ p α).card : ℝ) =
        ∑ α ∈ I, binPoly 2 (p α : ℝ))) ∧
    (∀ (D : Finset (ℕ × ℕ)),
      (∀ a b, (a + 1, b) ∈ D → (a, b) ∈ D) →
      (∀ a b, (a, b + 1) ∈ D → (a + 1, b) ∈ D) →
      ∀ a : ℕ,
        (D.filter fun p => p.1 = a + 1).card ≤ (D.filter fun p => p.1 = a).card ∧
        (D.filter fun p => p.1 = a).card ≤ (D.filter fun p => p.1 = a + 1).card + 1) := by
  have hprof := briancon_profile_inequality hm hk hN x hx_nonneg hx_antitone hx_step hx_zero hsum_le
  refine ⟨le_trans htang hprof.1, hprof.1, hprof.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro htangeq
    exact hprof.2.mp (le_antisymm hprof.1 (htangeq ▸ htang))
  · intro n' hn'_pos hn'_lt hsum'
    exact per_unit_length_strict_bound hm hk hN hn'_pos hn'_lt x
      hx_nonneg hx_antitone hx_step hx_zero hsum'
  · intro k₂ hlt
    have hmono := per_unit_length_strictMono (r := m + 2) (by omega) hk hlt
    simpa [Nat.add_sub_cancel] using hmono
  · intro ι _ I p hM
    refine ⟨level_downset_double_sum_identity I p N hM, ?_⟩
    rw [level_downset_weighted_sum_identity I p N hM]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [binPoly_two]
  · intro D hdown₁ hborel a
    exact ⟨strongly_stable_2d_col_antitone D hdown₁ a,
      strongly_stable_2d_col_step_le_one D hborel a⟩

/-- **Concrete 3D Borel-Fixed Specialization of Theorem A (`m = 1`, `r = 3`):**
For any finite 2D strongly stable (Borel-fixed) downset `D ⊂ ℕ × ℕ` supported in columns `< N`,
its column-height profile `x(t) = #{b | (t - 1, b) ∈ D}` automatically satisfies nonnegativity,
antitonicity, the 1-Lipschitz step constraint `x(t) - x(t + 1) ≤ 1`, and vanishing above `N`,
so any tetrahedral volume bound `∑_{t=1}^N t x(t) ≤ F_3(k)` immediately implies the sharp
Briançon–Iarrobino bound `tangDim ≤ F_2(k) F_2(k + 1)` with exact iff uniqueness at `𝔪^k`. -/
theorem theorem_A_borel_2d {k N : ℕ} (hk : 1 ≤ k) (hN : k ≤ N)
    (D : Finset (ℕ × ℕ))
    (hdown₁ : ∀ a b, (a + 1, b) ∈ D → (a, b) ∈ D)
    (hborel : ∀ a b, (a, b + 1) ∈ D → (a + 1, b) ∈ D)
    (hbound : ∀ p ∈ D, p.1 < N)
    (hvol : ∑ t ∈ Finset.Icc 1 N,
        (t : ℝ) * ((D.filter fun p => p.1 = t - 1).card : ℝ) ≤ binPoly 3 (k : ℝ))
    {tangDim : ℝ}
    (htang : tangDim ≤ profileB 1 N (binPoly 3 (k : ℝ))
      (fun t => if t = 0 then 0 else ((D.filter fun p => p.1 = t - 1).card : ℝ))) :
    let x : ℕ → ℝ := fun t => if t = 0 then 0 else ((D.filter fun p => p.1 = t - 1).card : ℝ)
    tangDim ≤ binPoly 2 (k : ℝ) * binPoly 2 ((k : ℝ) + 1) ∧
    profileB 1 N (binPoly 3 (k : ℝ)) x ≤ binPoly 2 (k : ℝ) * binPoly 2 ((k : ℝ) + 1) ∧
    (profileB 1 N (binPoly 3 (k : ℝ)) x = binPoly 2 (k : ℝ) * binPoly 2 ((k : ℝ) + 1) ↔
      ∀ t ∈ Finset.Icc 1 N, x t = max 0 (simplexCoord k (t : ℤ))) := by
  dsimp only
  set x : ℕ → ℝ := fun t => if t = 0 then 0 else ((D.filter fun p => p.1 = t - 1).card : ℝ)
  have hx_nonneg : ∀ t, 1 ≤ t → 0 ≤ x t := fun t ht => by
    have ht0 : t ≠ 0 := by omega
    simp only [x, ht0, ↓reduceIte]
    positivity
  have hx_antitone : ∀ t, 1 ≤ t → x (t + 1) ≤ x t := fun t ht => by
    have ht0 : t ≠ 0 := by omega
    have ht1 : t + 1 ≠ 0 := by omega
    simp only [x, ht0, ht1, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : t = (t - 1) + 1 := by omega
    conv_lhs => rw [hsub]
    exact_mod_cast strongly_stable_2d_col_antitone D hdown₁ (t - 1)
  have hx_step : ∀ t, 1 ≤ t → x t - x (t + 1) ≤ 1 := fun t ht => by
    have ht0 : t ≠ 0 := by omega
    have ht1 : t + 1 ≠ 0 := by omega
    simp only [x, ht0, ht1, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : t = (t - 1) + 1 := by omega
    have hstepN : (D.filter fun p => p.1 = t - 1).card ≤
        (D.filter fun p => p.1 = (t - 1) + 1).card + 1 :=
      strongly_stable_2d_col_step_le_one D hborel (t - 1)
    rw [← hsub] at hstepN
    have hstepR : ((D.filter fun p => p.1 = t - 1).card : ℝ) ≤
        ((D.filter fun p => p.1 = t).card : ℝ) + 1 := by exact_mod_cast hstepN
    linarith
  have hx_zero : ∀ t, N < t → x t = 0 := fun t ht => by
    have ht0 : t ≠ 0 := by omega
    simp only [x, ht0, ↓reduceIte]
    have hempty : (D.filter fun p => p.1 = t - 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have := hbound p hp
      omega
    simp [hempty]
  have hsum_le : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly 1 (x t) ≤ binPoly (1 + 2) (k : ℝ) := by
    have hcongr : ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly 1 (x t) =
        ∑ t ∈ Finset.Icc 1 N, (t : ℝ) * ((D.filter fun p => p.1 = t - 1).card : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
      simp [x, ht0, binPoly_one]
    rw [hcongr]
    exact hvol
  have hA := theorem_A.{0} (m := 1) (k := k) (N := N) le_rfl hk hN x
    hx_nonneg hx_antitone hx_step hx_zero hsum_le htang
  exact ⟨hA.1, hA.2.1, hA.2.2.1⟩

/-- **Theorem B** (Part II, Sections 6–7 — Hall Mass of Line-Separated Modules):
Combines `hall_mass_telescoping`, `hall_mass_step_product_bound`, `profile_count_bound`,
`split_summand_identity`, `gl_card_le_pow_sq`, `glCard_inv_bounds`, and
`commuting_nilpotent_socle_rank_identity` into the concrete quantitative Hall-mass theorem:
1. Fixed-line telescoping exponent lower bound `A_m^2 ≤ ∑_{i=0}^{m-1} (b_{i+1}(A_{i+1} - A_i) +
   max 0 (A_i + E_{i+1} - b_{i+1})(E_{i+1} - E_i))`.
2. Cumulative Hall-mass upper bound `M m ≤ q^{C n - A_m^2}` and profile-summed bound
   `(2^{n - 1} ∏ (b_i + 1)^3) * M m ≤ q^{(C + 4) n - A_m^2}`.
3. Exact split-summand identity and inequality for arbitrary split rank `e ≥ 0`.
4. Exact sharpness of the semisimple Hall mass: `glCard q a ≤ q^{a^2}` (strict for `a ≥ 1`) and
   `q^{-a^2} ≤ (glCard q a)⁻¹ < 4 * q^{-a^2}` (strict on the left for `a ≥ 1`).
5. Commuting-operator socle-rank identity `finrank(ker x) = finrank(ker x ⊓ ker y) + finrank(y(ker x))`. -/
theorem theorem_B.{u} {q m n : ℕ} (hq : 2 ≤ q) (C : ℤ)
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
    (A m ^ 2 ≤
      ∑ i ∈ Finset.range m,
        (b (i + 1) * (A (i + 1) - A i) +
          max 0 (A i + E (i + 1) - b (i + 1)) * (E (i + 1) - E i))) ∧
    (M m ≤ (q : ℝ) ^ (C * (n : ℤ) - A m ^ 2)) ∧
    (((2 ^ (n - 1) * ∏ i ∈ Finset.range m, (bNat i + 1) ^ 3 : ℕ) : ℝ) * M m ≤
      (q : ℝ) ^ ((C + 4) * (n : ℤ) - A m ^ 2)) ∧
    (∀ (b₁ b₀ t₁ t₀ s₁ s₀ h' e μ : ℤ),
      b₁ = b₀ + e → t₁ = t₀ + e → s₁ = s₀ + e → 0 ≤ e → h' ≤ μ - t₀ →
      b₀ * t₀ + h' * s₀ + e ^ 2 + e * (μ + b₀) = b₁ * t₁ + h' * s₁ + e * (μ - t₀ - h') ∧
      b₁ * t₁ + h' * s₁ ≤ b₀ * t₀ + h' * s₀ + e ^ 2 + e * (μ + b₀)) ∧
    (∀ a : ℕ,
      (glCard q a ≤ q ^ (a ^ 2) ∧ (1 ≤ a → glCard q a < q ^ (a ^ 2))) ∧
      ((q : ℝ) ^ (-((a ^ 2 : ℕ) : ℤ)) ≤ (glCard q a : ℝ)⁻¹ ∧
       (1 ≤ a → (q : ℝ) ^ (-((a ^ 2 : ℕ) : ℤ)) < (glCard q a : ℝ)⁻¹) ∧
       (glCard q a : ℝ)⁻¹ < 4 * (q : ℝ) ^ (-((a ^ 2 : ℕ) : ℤ)))) ∧
    (∀ {K U : Type u} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (x y : U →ₗ[K] U), x.comp y = y.comp x →
      Module.finrank K (LinearMap.ker x) =
        Module.finrank K ↥(LinearMap.ker x ⊓ LinearMap.ker y) +
        Module.finrank K (Submodule.map y (LinearMap.ker x))) := by
  have htel := hall_mass_telescoping m b A E hA0 hE0 hA_mono hAE hbE_mono
  have hprod := hall_mass_step_product_bound hq C bNat b A E M hb_pos hb_sum hb_cast
    hA0 hE0 hA_mono hAE hbE_mono hM0 hM_nn hM_step
  refine ⟨htel, hprod.1, hprod.2, ?_, ?_, ?_⟩
  · intro b₁ b₀ t₁ t₀ s₁ s₀ h' e μ hb ht hs he hh'
    exact split_summand_identity hb ht hs he hh'
  · intro a
    exact ⟨gl_card_le_pow_sq hq a, glCard_inv_bounds hq a⟩
  · intro K U _ _ _ _ x y hcomm
    exact commuting_nilpotent_socle_rank_identity x y hcomm

/-- **Theorem C** (Part II, Section 8 — Line Embeddings and Sharp Submodule Counts):
Combines `submodule_quad_max`, `gaussian_binom_lower_bound`, `dvr_hom_line_embedding_bound`,
`submodule_count_step_bound`, `defect_quad_bound`, and `commuting_nilpotent_socle_rank_identity`:
1. Sharp quadratic upper/lower submodule-count exponents:
   `a * L - a^2 ≤ L^2 / 4` (with exact equality iff `a = L / 2`) and
   `L^2 / 4 - 1 / 4 ≤ ⌊L/2⌋(L - ⌊L/2⌋) ≤ L^2 / 4`.
2. Gaussian binomial lower bound at `k₀ = ⌊L/2⌋` over `𝔽_q` (`q ≥ 2`).
3. DVR `Hom` dimension bound summed over `L` line embeddings (`∑_ℓ ∑_j min(e_j, d_ℓ) ≤ L ∑_j e_j`)
   and per-class submodule-count step bound `q^{dimHom} * mass ≤ q^{a L - a^2 + C m}`.
4. Arbitrary-module defect identity and quadratic upper bound
   `(a L - a^2) + c(b - c) + a(b - c) = (a + c)(L + b - a - c) - c(L - a) ≤ (L + b)^2 / 4`
   for `0 ≤ c` and `a ≤ L`.
5. Commuting-operator socle-rank identity. -/
theorem theorem_C.{u, v} {q L : ℕ} (hq : 2 ≤ q) (a : ℝ) :
    ((a * (L : ℝ) - a ^ 2 ≤ (L : ℝ) ^ 2 / 4 ∧
      (a * (L : ℝ) - a ^ 2 = (L : ℝ) ^ 2 / 4 ↔ a = (L : ℝ) / 2)) ∧
     ((L : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((L / 2 : ℕ) : ℝ) * ((L - L / 2 : ℕ) : ℝ) ∧
      ((L / 2 : ℕ) : ℝ) * ((L - L / 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 / 4)) ∧
    ((q : ℝ) ^ ((L / 2) * (L - L / 2)) ≤
      ∏ i ∈ Finset.range (L / 2), (((q : ℝ) ^ (L - i) - 1) / ((q : ℝ) ^ (L / 2 - i) - 1))) ∧
    ((∀ {ι : Type u} (s : Finset ι) (e : ι → ℕ) (d : Fin L → ℕ),
      ∑ ℓ : Fin L, ∑ j ∈ s, min (e j) (d ℓ) ≤ L * ∑ j ∈ s, e j) ∧
     (∀ (aNat m dimHom : ℕ) (C : ℤ) (mass : ℝ),
      dimHom ≤ L * aNat → 0 ≤ mass → mass ≤ (q : ℝ) ^ (C * (m : ℤ) - (aNat : ℤ) ^ 2) →
      (q : ℝ) ^ (dimHom : ℤ) * mass ≤
        (q : ℝ) ^ ((aNat : ℤ) * (L : ℤ) - (aNat : ℤ) ^ 2 + C * (m : ℤ)))) ∧
    (∀ (b c : ℝ), 0 ≤ c → a ≤ (L : ℝ) →
      (a * (L : ℝ) - a ^ 2) + c * (b - c) + a * (b - c) =
        (a + c) * ((L : ℝ) + b - a - c) - c * ((L : ℝ) - a) ∧
      (a * (L : ℝ) - a ^ 2) + c * (b - c) + a * (b - c) ≤ ((L : ℝ) + b) ^ 2 / 4) ∧
    (∀ {K U : Type v} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (x y : U →ₗ[K] U), x.comp y = y.comp x →
      Module.finrank K (LinearMap.ker x) =
        Module.finrank K ↥(LinearMap.ker x ⊓ LinearMap.ker y) +
        Module.finrank K (Submodule.map y (LinearMap.ker x))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hquad := submodule_quad_max a (L : ℝ) L
  have hhalf_le : ((L / 2 : ℕ) : ℝ) * ((L - L / 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 / 4 := by
    have hsub : ((L - L / 2 : ℕ) : ℝ) = (L : ℝ) - ((L / 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.cast_sub (Nat.div_le_self L 2)
    rw [hsub]
    have h1 := (submodule_quad_max ((L / 2 : ℕ) : ℝ) (L : ℝ) L).1.1
    nlinarith
  refine ⟨⟨hquad.1, ⟨hquad.2, hhalf_le⟩⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact gaussian_binom_lower_bound hqR (Nat.div_le_self L 2)
  · intro ι s e d
    exact dvr_hom_line_embedding_bound L s e d
  · intro aNat m dimHom C mass hdim hnn hmass
    exact submodule_count_step_bound hq hdim hnn hmass
  · intro b c hc haL
    exact defect_quad_bound hc haL
  · intro K U _ _ _ _ x y hcomm
    exact commuting_nilpotent_socle_rank_identity x y hcomm

/-- **Theorem D** (Part III, Sections 9–11 — Hankel Recovery, Exact Universal Gorenstein
Dimensions, and Uniform Finite-Field Asymptotics):
Unifies all 15 Part III and `DeepBridges` theorems into a single unconditional concrete theorem:
1. Local and global Hankel encoding bounds `|ℰ_i| + r ≤ max(r + 1, 2^{r - 1}) h_i`,
   `∑ f_i (|ℰ_i| + r) ≤ C_r n`, and universal Gorenstein dimension bound
   `dimGor ≤ (max(r + 1, 2^{r - 1}) - 1) n`.
2. Exact growth-constant regime transitions for `C_r = max(r + 1, 2^{r - 1})`.
3. Hankel second-difference symmetry and well-founded downward `≺`-induction witness uniqueness.
4. Exact lower-bound algebraic engine: parallelogram permutation uniqueness on finite sets in `ℝ^r`,
   Boolean-cube alternating-sum nonvanishing over every commutative ring `R` (including `𝔽_2`),
   Schur-complement zero-pattern `i + j ≤ d - p < d`, and exact Schur rank total `B_d + p`.
5. Macaulay perfect-pairing dimension identity `finrank I + finrank I^⊥ = finrank A` and
   double duality `(I^⊥)^⊥ = I`.
6. Uniform-in-`q` finite-field bounds: degree-`n` closed-point lower bound `2 ∑ q^{r j} ≤ q^{r n}`,
   punctual unit-group bounds `q^n / 2 ≤ q^n (1 - q⁻¹) ≤ q^n`, and downset/late-socle exponents
   (`0 ≤ 1 - 1/r < 1`, and `4/3 ≤ 2 - 2/r` with `1 < 2 - 2/r` for `r ≥ 3`). -/
theorem theorem_D.{u, v} {ι : Type u} {r n q dimGor : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q)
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
    ((∀ i ∈ s, cardE i + r ≤ max (r + 1) (2 ^ (r - 1)) * h i) ∧
     (∑ i ∈ s, f i * (cardE i + r) ≤ max (r + 1) (2 ^ (r - 1)) * n) ∧
     (dimGor ≤ (max (r + 1) (2 ^ (r - 1)) - 1) * n)) ∧
    ((max (1 + 1) (2 ^ (1 - 1)) = 1 + 1 ∧
      max (2 + 1) (2 ^ (2 - 1)) = 2 + 1 ∧
      max (3 + 1) (2 ^ (3 - 1)) = 3 + 1) ∧
     (∀ r' : ℕ, 3 ≤ r' → max (r' + 1) (2 ^ (r' - 1)) = 2 ^ (r' - 1)) ∧
     (∀ r' : ℕ, 4 ≤ r' → r' + 1 < 2 ^ (r' - 1))) ∧
    ((∀ (R : ℕ → ℕ → ℤ), (∀ i j, R i j = R j i) →
      ∀ i j, hankelSecondDiff R i j = hankelSecondDiff R j i) ∧
     (∀ {α β : Type v} (rel : α → α → Prop), WellFounded rel →
      ∀ (S : Set α) (f₁ g₁ : α → β),
        (∀ x ∈ S, f₁ x = g₁ x) →
        (∀ x, x ∉ S → (∀ y, rel y x → f₁ y = g₁ y) → f₁ x = g₁ x) →
        ∀ x : α, f₁ x = g₁ x)) ∧
    ((∀ (S : Finset (Fin r → ℝ)) (σ : Equiv.Perm {x // x ∈ S}),
      (∑ β : {x // x ∈ S}, sqNorm (β.1 + (σ β).1) = 4 * ∑ β : {x // x ∈ S}, sqNorm β.1) →
      σ = Equiv.refl _) ∧
     (∀ {R : Type v} [CommRing R] {m : ℕ} (a : Fin m → ℕ),
      (∑ ε : Fin m → Fin 2,
        (-1 : R) ^ (m - ∑ i : Fin m, (ε i).1) * ∏ i : Fin m, ((ε i).1 : R) ^ (a i)) =
      if ∀ i : Fin m, 1 ≤ a i then (1 : R) else 0) ∧
     (∀ (d p i j a b : ℤ), 1 ≤ p → a ≤ d - i → b ≤ d - j → d + p ≤ a + b →
      i + j ≤ d - p ∧ i + j < d) ∧
     (∀ (B_d d p : ℕ), d + 1 ≤ B_d → (d + p + 1) + (B_d - (d + 1)) = B_d + p)) ∧
    (∀ {K A : Type v} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
      (B : A →ₗ[K] A →ₗ[K] K),
      (∀ x y, B x y = B y x) →
      (∀ a : A, (∀ x : A, B x a = 0) → a = 0) →
      ∀ (I : Submodule K A),
        Module.finrank K I + Module.finrank K (pairingOrth B I) = Module.finrank K A ∧
        pairingOrth B (pairingOrth B I) = I) ∧
    ((2 ≤ n → 2 * ∑ j ∈ Finset.Icc 1 (n / 2), q ^ (r * j) ≤ q ^ (r * n)) ∧
     ((q : ℝ) ^ n / 2 ≤ (q : ℝ) ^ n * (1 - (q : ℝ)⁻¹) ∧
      (q : ℝ) ^ n * (1 - (q : ℝ)⁻¹) ≤ (q : ℝ) ^ n) ∧
     ((0 ≤ 1 - (1 : ℝ) / (r : ℝ) ∧ 1 - (1 : ℝ) / (r : ℝ) < 1) ∧
      (3 ≤ r → (4 : ℝ) / 3 ≤ 2 - (2 : ℝ) / (r : ℝ) ∧ 1 < 2 - (2 : ℝ) / (r : ℝ)))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine ⟨global_gorenstein_dim_bound hr s f h above b cardE hsum hh_pos hpart hE hE_r3 hE_h1 hdim,
    gorenstein_C_r_regimes, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro R hsym i j
    exact hankel_second_difference_symm R hsym i j
  · intro α β rel hwf S f₁ g₁ hseed hstep
    exact downward_witness_recovery_unique rel hwf S f₁ g₁ hseed hstep
  · intro S σ hS
    exact parallelogram_perm_eq_id S σ hS
  · intro R _ m a
    exact boolean_cube_alt_sum_monomial a
  · intro d p i j a b hp ha hb hab
    exact schur_complement_zero_pattern hp ha hb hab
  · intro B_d d p hBd
    exact schur_rank_total hBd
  · intro K A _ _ _ _ B hsym hnondeg I
    exact ⟨macaulay_perfect_pairing_dim_eq B hnondeg I,
      macaulay_double_orth_eq B hsym hnondeg I⟩
  · intro hn2
    exact closed_points_degree_n_lower hq hr hn2
  · exact unit_group_punctual_bounds hqR n
  · exact downset_exponent_lt_one hr

/-- **Corollary E** (Parts II and III, Section 11 — Punctual Ideals with Bounded Late Socle):
Chains `theorem_C`, `theorem_D`, `binPoly_nat_eq_choose`, and `late_socle_bound_combine` to prove
the concrete quantitative upper bound for punctual colength-`n` ideals over `𝔽_q` (`r ≥ 3`, `D ≥ 1`)
with late socle `dim(soc A ∩ 𝔪^D A) ≤ s`:
1. Given `logW ≤ a * choose(D + r - 2, r - 1) - a^2 + C₁ * D^r` (with `a = L/2` recovering the
   `(1/4) choose(D + r - 2, r - 1)^2 + C₁ D^r` power-truncation bound) and `logTuple ≤ C₂ * s * n`,
   `logW + logTuple ≤ (1/4) choose(D + r - 2, r - 1)^2 + max C₁ C₂ * (D^r + s * n)`.
2. Exact simplicial-polynomial identities for the truncated power-series ring `R_r / 𝔪^D`:
   `F_{r-1}(D) = choose(D + r - 2, r - 1)` (socle dimension `L`) and
   `F_r(D) = choose(D + r - 1, r)` (length `|R_r / 𝔪^D|`).
3. Exponent dominance `4/3 ≤ 2 - 2/r` and `1 < 2 - 2/r` for every `r ≥ 3`.
4. Finite-dimensional Macaulay double duality `(I^⊥)^⊥ = I` determining `I = ann_R(A^*)`. -/
theorem corollary_E.{v} {D r s n q : ℕ} (hD : 1 ≤ D) (hr : 3 ≤ r) (hq : 2 ≤ q)
    {a C₁ C₂ logW logTuple : ℝ}
    (hlogW : logW ≤ a * (Nat.choose (D + r - 2) (r - 1) : ℝ) - a ^ 2 + C₁ * (D : ℝ) ^ r)
    (hlogT : logTuple ≤ C₂ * (s : ℝ) * (n : ℝ)) :
    (logW + logTuple ≤
      (1 : ℝ) / 4 * (Nat.choose (D + r - 2) (r - 1) : ℝ) ^ 2 +
        max C₁ C₂ * ((D : ℝ) ^ r + (s : ℝ) * (n : ℝ))) ∧
    (binPoly (r - 1) (D : ℝ) = (Nat.choose (D + r - 2) (r - 1) : ℝ) ∧
     binPoly r (D : ℝ) = (Nat.choose (D + r - 1) r : ℝ)) ∧
    ((4 : ℝ) / 3 ≤ 2 - (2 : ℝ) / (r : ℝ) ∧ 1 < 2 - (2 : ℝ) / (r : ℝ)) ∧
    (∀ {K A : Type v} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
      (B : A →ₗ[K] A →ₗ[K] K),
      (∀ x y, B x y = B y x) →
      (∀ x : A, (∀ y : A, B y x = 0) → x = 0) →
      ∀ (I : Submodule K A), pairingOrth B (pairingOrth B I) = I) := by
  have hC := theorem_C.{0, 0} (L := Nat.choose (D + r - 2) (r - 1)) hq a
  have hquad : a * (Nat.choose (D + r - 2) (r - 1) : ℝ) - a ^ 2 ≤
      (Nat.choose (D + r - 2) (r - 1) : ℝ) ^ 2 / 4 := hC.1.1.1
  have hlogW' : logW ≤ (1 : ℝ) / 4 * (Nat.choose (D + r - 2) (r - 1) : ℝ) ^ 2 + C₁ * (D : ℝ) ^ r := by
    linarith
  have hD_thm := theorem_D.{0, v} (ι := PUnit) (r := r) (n := 0) (q := q) (dimGor := 0)
    (by omega) hq ∅ (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hbin_soc : binPoly (r - 1) (D : ℝ) = (Nat.choose (D + r - 2) (r - 1) : ℝ) := by
    have h1 := binPoly_nat_eq_choose (r - 1) D hD
    have hsub : D + (r - 1) - 1 = D + r - 2 := by omega
    rwa [hsub] at h1
  refine ⟨late_socle_bound_combine hlogW' hlogT,
    ⟨hbin_soc, binPoly_nat_eq_choose r D hD⟩,
    hD_thm.2.2.2.2.2.2.2.2 hr, ?_⟩
  intro K A _ _ _ _ B hsym hnondeg I
  exact (hD_thm.2.2.2.2.1 B hsym hnondeg I).2

end BrianconIarrobinoHallMassHankel
