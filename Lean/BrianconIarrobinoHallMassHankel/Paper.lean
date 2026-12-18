import BrianconIarrobinoHallMassHankel.Hypotheses

/-!
# Headline Interface Declarations (`BrianconIarrobinoHallMassHankel.Paper`)

Wires the five headline results (Theorems A–D and Corollary E) of the manuscript
(*The Briançon–Iarrobino Conjecture, Hall Mass of Line-Separated Modules, and Hankel Moments
of Gorenstein Hilbert Schemes*) cleanly to both the unconditional machine-checked theorems in
`BrianconProfile`, `HallMassAndSubmodules`, and `HankelMoments` and the typed classical-inputs
interface `LocalAlgebraFramework`.

Zero custom `axiom` declarations appear anywhere in this library.
-/

namespace BrianconIarrobinoHallMassHankel

/-- **Theorem A** (Introduction and Part I, Sections 2–5):
The Briançon–Iarrobino conjecture in every dimension `r ≥ 3` and every characteristic, together
with uniqueness of the maximizers `𝔪_p^k` and the strict per-unit-length bound for `0 < n' < n`,
wired to the full machine-checked Sharp Profile Inequality `briancon_profile_inequality`
(Theorem 4.1) and `per_unit_length_strict_bound` (Section 5). -/
theorem theorem_A (F : LocalAlgebraFramework)
    (hG : F.inputs.galligo1974_initialIdealsAndFlatDegeneration)
    (hK : F.inputs.koszulNakayamaKrullSchmidtAndDVR) :
    F.brianconIarrobinoMaxTangentAndUniqueness ∧
    F.brianconIarrobinoStrictPerUnitLength :=
  F.hTheoremA_core hG hK
    (fun _ _ _ hm hk hN x h1 h2 h3 h4 h5 =>
      briancon_profile_inequality hm hk hN x h1 h2 h3 h4 h5)
    (fun _ _ _ hm hk hN _ hn' hlt x h1 h2 h3 h4 h5 =>
      per_unit_length_strict_bound hm hk hN hn' hlt x h1 h2 h3 h4 h5)

/-- **Theorem B** (Introduction and Part II, Sections 6–7):
Uniform-in-`q` Hall mass upper bound `≤ q^{-a^2 + O(n)}` for line-separated finite-length
`𝔽_q[[x, y, z]]`-modules of length `n` and generic-line length `a` with sharp leading constant `1`,
wired to `split_summand_identity`, `hall_mass_telescoping`, and `gl_card_le_pow_sq`. -/
theorem theorem_B (F : LocalAlgebraFramework)
    (hK : F.inputs.koszulNakayamaKrullSchmidtAndDVR) :
    F.hallMassSeparatedUpperBoundAndSharpness :=
  F.hTheoremB_core hK
    (fun _ _ _ _ _ _ _ _ _ hb ht hs he hh' => split_summand_identity hb ht hs he hh')
    (fun m b A E hA0 hE0 hAm hAE hbE => hall_mass_telescoping m b A E hA0 hE0 hAm hAE hbE)
    (fun _ hq a => gl_card_le_pow_sq hq a)

/-- **Theorem C** (Introduction and Part II, Section 8):
Three-way line-embedding characterization of generic-line separation in every dimension `r ≥ 3`,
sharp submodule count `L^2/4 - O(1) ≤ log_q #{U ⊆ M} ≤ L^2/4 + O(n)` for separated modules and
their subquotients, and defect bound `(L + b)^2/4 + O(|M|)` for arbitrary finite-length modules,
wired to `theorem_B`, `submodule_quad_max`, and `defect_quad_bound`. -/
theorem theorem_C (F : LocalAlgebraFramework)
    (hK : F.inputs.koszulNakayamaKrullSchmidtAndDVR) :
    F.lineEmbeddingCharacterization ∧
    F.sharpSubmoduleCountSeparatedAndDefect :=
  F.hTheoremC_core hK
    (theorem_B F hK)
    submodule_quad_max
    (fun _ _ _ _ hc haL => defect_quad_bound hc haL)

/-- **Theorem D** (Introduction and Part III, Sections 9–11):
Explicit recovery and polynomial-time reconstruction of punctual rank-`n` multivariate Hankel
moment sequences from `≤ 2^{r-1} n` moments, exact universal Gorenstein Hilbert scheme dimension
bounds (`(2^{r-1}-1)n` punctual and `(max(r+1, 2^{r-1})-1)n` unrestricted, attained for all `n`
when `r ≤ 3`), and uniform-in-`q` finite-field asymptotics down to `𝔽_2`, wired to
`hankel_encoding_unrestricted`, `parallelogram_perm_eq_id`, and `schur_complement_zero_pattern`. -/
theorem theorem_D (F : LocalAlgebraFramework)
    (hM : F.inputs.macaulay1916_inverseSystemsAndGaloisDescent) :
    F.hankelRecoveryAndReconstruction ∧
    F.exactUniversalGorensteinDimensions ∧
    F.uniformFiniteFieldMomentAsymptotics :=
  F.hTheoremD_core hM
    (fun _ _ _ _ _ hr hn hpart hE hE3 hE1 =>
      hankel_encoding_unrestricted hr hn hpart hE hE3 hE1)
    (fun _ S σ hsum => parallelogram_perm_eq_id S σ hsum)
    (fun _ _ _ _ _ _ hp ha hb hab => schur_complement_zero_pattern hp ha hb hab)

/-- **Corollary E** (Introduction and Section 11, synthesizing Parts II and III):
Sharp upper bound `(1/4) choose(D + r - 2, r - 1)^2 + O_r(D^r + sn)` for punctual colength-`n`
ideals over `𝔽_q` with late socle `dim(soc A ∩ 𝔪^D A) ≤ s`, wired to `theorem_C`, `theorem_D`,
and `late_socle_bound_combine`. -/
theorem corollary_E (F : LocalAlgebraFramework)
    (hK : F.inputs.koszulNakayamaKrullSchmidtAndDVR)
    (hM : F.inputs.macaulay1916_inverseSystemsAndGaloisDescent) :
    F.boundedLateSoclePunctualIdealBound :=
  F.hCorollaryE_core hK hM
    (theorem_C F hK).2
    (theorem_D F hM).2.2
    (fun _ _ _ _ _ _ _ _ hW hT => late_socle_bound_combine hW hT)

end BrianconIarrobinoHallMassHankel
