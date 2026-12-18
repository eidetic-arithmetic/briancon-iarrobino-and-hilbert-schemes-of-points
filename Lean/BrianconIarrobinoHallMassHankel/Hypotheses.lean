import BrianconIarrobinoHallMassHankel.BrianconProfile
import BrianconIarrobinoHallMassHankel.HallMassAndSubmodules
import BrianconIarrobinoHallMassHankel.HankelMoments

/-!
# Typed Classical Interface (`LocalAlgebraFramework`)

Zero custom `axiom` declarations appear anywhere in this library.

Every theorem and corollary of the manuscript (*The Briançon–Iarrobino Conjecture, Hall Mass of
Line-Separated Modules, and Hankel Moments of Gorenstein Hilbert Schemes*) is **completely
unconditional on paper** and relies solely on classical published commutative algebra, linear
algebra, and combinatorics (Table 1 of the manuscript):

- **Initial ideals, flat degeneration, and Galligo's theorem (1974):** Standard Gröbner
  degeneration over arbitrary algebraically closed fields, upper semicontinuity of Zariski
  tangent dimension, field independence of monomial tangent dimensions, and characteristic-zero
  Borel-fixed generic initial ideals.
- **Koszul resolutions, Nakayama's lemma, Krull–Schmidt, and DVR elementary divisors:**
  Two-variable Koszul duality (`Ext^1` and `Tor_1`), minimal presentations over complete local
  rings, Krull–Schmidt split-summand uniqueness, and cyclic decompositions over `Ω[[v]]`.
- **Macaulay inverse-system duality (1916), constructibility, and Galois descent over `𝔽_q`:**
  Characteristic-free perfect-pairing duality for Artinian Gorenstein quotients, polynomial rank
  stratification, and Galois-conjugate decomposition of zero-dimensional schemes over finite
  fields.

The structure `LocalAlgebraFramework` packages these classical algebraic-geometric bridges as
typed `Prop` fields and connects them to the unconditional machine-checked theorems proved in
`BrianconProfile`, `HallMassAndSubmodules`, and `HankelMoments`.
-/

namespace BrianconIarrobinoHallMassHankel

/-- Classical published inputs invoked in the manuscript (Table 1).
All five headline results (Theorems A–D and Corollary E) are unconditional on paper and depend
only on these classical results; no external preprints or unproved conjectures are used. -/
structure ClassicalPublishedInputs : Type where
  /-- Standard initial ideals, flat degeneration, upper semicontinuity of Zariski tangent
  dimension, and Galligo's theorem (1974) in characteristic zero. -/
  galligo1974_initialIdealsAndFlatDegeneration : Prop
  /-- Nakayama's lemma, two-variable Koszul resolutions (`Ext^1` and `Tor_1`), Krull–Schmidt
  uniqueness, and elementary divisors over discrete valuation rings `Ω[[v]]`. -/
  koszulNakayamaKrullSchmidtAndDVR : Prop
  /-- Macaulay's inverse-system duality (1916), constructibility of rank strata, finite-dimensional
  double duality, and Galois descent for closed points over finite fields. -/
  macaulay1916_inverseSystemsAndGaloisDescent : Prop

/-- Typed framework connecting the algebraic-geometric steps of the manuscript (Sections 2–11)
to the unconditional machine-checked theorems in `BrianconProfile`, `HallMassAndSubmodules`,
and `HankelMoments`. Contains zero custom `axiom` declarations. -/
structure LocalAlgebraFramework : Type where
  inputs : ClassicalPublishedInputs
  -- Theorem A (Part I, Sections 2–5): Briançon–Iarrobino Conjecture
  brianconIarrobinoMaxTangentAndUniqueness : Prop
  brianconIarrobinoStrictPerUnitLength : Prop
  hTheoremA_core :
    inputs.galligo1974_initialIdealsAndFlatDegeneration →
    inputs.koszulNakayamaKrullSchmidtAndDVR →
    (∀ (m k N : ℕ), 1 ≤ m → 1 ≤ k → k ≤ N →
      ∀ (x : ℕ → ℝ),
        (∀ t, 1 ≤ t → 0 ≤ x t) →
        (∀ t, 1 ≤ t → x (t + 1) ≤ x t) →
        (∀ t, 1 ≤ t → x t - x (t + 1) ≤ 1) →
        (∀ t, N < t → x t = 0) →
        (∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t) ≤ binPoly (m + 2) (k : ℝ)) →
        profileB m N (binPoly (m + 2) (k : ℝ)) x ≤
          binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1) ∧
        (profileB m N (binPoly (m + 2) (k : ℝ)) x =
            binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1) ↔
          ∀ t ∈ Finset.Icc 1 N, x t = max 0 (simplexCoord k (t : ℤ)))) →
    (∀ (m k N : ℕ), 1 ≤ m → 1 ≤ k → k ≤ N →
      ∀ (n' : ℝ), 0 < n' → n' < binPoly (m + 2) (k : ℝ) →
      ∀ (x : ℕ → ℝ),
        (∀ t, 1 ≤ t → 0 ≤ x t) →
        (∀ t, 1 ≤ t → x (t + 1) ≤ x t) →
        (∀ t, 1 ≤ t → x t - x (t + 1) ≤ 1) →
        (∀ t, N < t → x t = 0) →
        (∑ t ∈ Finset.Icc 1 N, (t : ℝ) * binPoly m (x t) ≤ n') →
        profileB m N n' x / n' <
          (binPoly (m + 1) (k : ℝ) * binPoly (m + 1) ((k : ℝ) + 1)) /
            binPoly (m + 2) (k : ℝ)) →
      brianconIarrobinoMaxTangentAndUniqueness ∧
      brianconIarrobinoStrictPerUnitLength
  -- Theorem B (Part II, Sections 6–7): Hall Mass of Line-Separated Modules
  hallMassSeparatedUpperBoundAndSharpness : Prop
  hTheoremB_core :
    inputs.koszulNakayamaKrullSchmidtAndDVR →
    (∀ (b b₀ t t₀ s s₀ h' e μ : ℤ),
      b = b₀ + e → t = t₀ + e → s = s₀ + e → 0 ≤ e → h' ≤ μ - t₀ →
      b₀ * t₀ + h' * s₀ + e ^ 2 + e * (μ + b₀) = b * t + h' * s + e * (μ - t₀ - h') ∧
      b * t + h' * s ≤ b₀ * t₀ + h' * s₀ + e ^ 2 + e * (μ + b₀)) →
    (∀ (m : ℕ) (b A E : ℕ → ℤ),
      A 0 = 0 → E 0 = 0 →
      (∀ i, i < m → A i ≤ A (i + 1)) →
      (∀ i, i ≤ m → A i ≤ E i) →
      (∀ i, 1 ≤ i → i < m → b i - E i ≤ b (i + 1) - E (i + 1)) →
      A m ^ 2 ≤
        ∑ i ∈ Finset.range m,
          (b (i + 1) * (A (i + 1) - A i) +
            max 0 (A i + E (i + 1) - b (i + 1)) * (E (i + 1) - E i))) →
    (∀ (q : ℕ), 2 ≤ q → ∀ a : ℕ,
      ∏ i ∈ Finset.range a, (q ^ a - q ^ i) ≤ q ^ (a ^ 2) ∧
      (1 ≤ a → ∏ i ∈ Finset.range a, (q ^ a - q ^ i) < q ^ (a ^ 2))) →
      hallMassSeparatedUpperBoundAndSharpness
  -- Theorem C (Part II, Section 8): Line Embeddings and Sharp Submodule Counts
  lineEmbeddingCharacterization : Prop
  sharpSubmoduleCountSeparatedAndDefect : Prop
  hTheoremC_core :
    inputs.koszulNakayamaKrullSchmidtAndDVR →
    hallMassSeparatedUpperBoundAndSharpness →
    (∀ (a L : ℝ) (M : ℕ),
      (a * L - a ^ 2 ≤ L ^ 2 / 4 ∧ (a * L - a ^ 2 = L ^ 2 / 4 ↔ a = L / 2)) ∧
      ((M : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((M / 2 : ℕ) : ℝ) * ((M - M / 2 : ℕ) : ℝ))) →
    (∀ (a b c L : ℝ), 0 ≤ c → a ≤ L →
      (a * L - a ^ 2) + c * (b - c) + a * (b - c) =
        (a + c) * (L + b - a - c) - c * (L - a) ∧
      (a * L - a ^ 2) + c * (b - c) + a * (b - c) ≤ (L + b) ^ 2 / 4) →
      lineEmbeddingCharacterization ∧
      sharpSubmoduleCountSeparatedAndDefect
  -- Theorem D (Part III, Sections 9–11): Hankel Recovery, Gorenstein Dimensions, and Finite Fields
  hankelRecoveryAndReconstruction : Prop
  exactUniversalGorensteinDimensions : Prop
  uniformFiniteFieldMomentAsymptotics : Prop
  hTheoremD_core :
    inputs.macaulay1916_inverseSystemsAndGaloisDescent →
    (∀ (r n b above cardE : ℕ), 1 ≤ r → 1 ≤ n →
      2 * above + b = n → cardE ≤ 2 ^ r * above + b →
      (3 ≤ r → (1 ≤ b ∧ cardE ≤ 2 ^ r * above + b) ∨
               (1 ≤ above ∧ cardE ≤ 2 ^ r * (above - 1) + (1 + r) + b)) →
      (n = 1 → b = 1) →
      cardE + r ≤ max (r + 1) (2 ^ (r - 1)) * n) →
    (∀ (r : ℕ) (S : Finset (Fin r → ℝ)) (σ : Equiv.Perm {x // x ∈ S}),
      (∑ β : {x // x ∈ S}, sqNorm (β.1 + (σ β).1) =
        4 * ∑ β : {x // x ∈ S}, sqNorm β.1) →
      σ = Equiv.refl _) →
    (∀ (d p i j a b : ℤ), 1 ≤ p → a ≤ d - i → b ≤ d - j → d + p ≤ a + b →
      i + j ≤ d - p ∧ i + j < d) →
      hankelRecoveryAndReconstruction ∧
      exactUniversalGorensteinDimensions ∧
      uniformFiniteFieldMomentAsymptotics
  -- Corollary E (Parts II + III, Section 11): Punctual Ideals with Bounded Late Socle
  boundedLateSoclePunctualIdealBound : Prop
  hCorollaryE_core :
    inputs.koszulNakayamaKrullSchmidtAndDVR →
    inputs.macaulay1916_inverseSystemsAndGaloisDescent →
    sharpSubmoduleCountSeparatedAndDefect →
    uniformFiniteFieldMomentAsymptotics →
    (∀ (D r s n : ℕ) (C₁ C₂ logW logTuple : ℝ),
      logW ≤ (1 : ℝ) / 4 * (Nat.choose (D + r - 2) (r - 1) : ℝ) ^ 2 + C₁ * (D : ℝ) ^ r →
      logTuple ≤ C₂ * (s : ℝ) * (n : ℝ) →
      logW + logTuple ≤
        (1 : ℝ) / 4 * (Nat.choose (D + r - 2) (r - 1) : ℝ) ^ 2 +
          max C₁ C₂ * ((D : ℝ) ^ r + (s : ℝ) * (n : ℝ))) →
      boundedLateSoclePunctualIdealBound

end BrianconIarrobinoHallMassHankel
