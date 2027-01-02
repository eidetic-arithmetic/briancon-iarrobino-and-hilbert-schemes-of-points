import AffineTest
import RelativeQuotMarkedBaseCover

/-! # Checking marked overlap agreement on principal affine refinements -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

open AffineTest

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {B : Type} [CommRing B] {S : Scheme.{0}}

/-- A principal neighborhood of each point of an affine test factors
through a member of any specified open cover of its target. -/
theorem exists_principal_factor_of_affine_test (C : S.OpenCover.{0}) (z : affine B ⟶ S)
    (x : PrimeSpectrum B) :
    ∃ s : B, x ∈ PrimeSpectrum.basicOpen s ∧
      ∃ (i : C.I₀) (a : basic s ⟶ C.X i), a ≫ C.f i = inclusion s ≫ z := by
  let i := C.idx (z x)
  let _ : IsOpenImmersion (C.f i) := C.map_prop i
  let U := z ⁻¹ᵁ (C.f i).opensRange
  have hx : x ∈ U := C.covers (z x)
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  have hr : Set.range (inclusion s ≫ z) ⊆ Set.range (C.f i) := by
    rintro _ ⟨w, rfl⟩
    have hw : inclusion s w ∈ Set.range
        (PrimeSpectrum.comap (algebraMap B (Localization.Away s))) := ⟨w, rfl⟩
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s] at hw
    exact hsub hw
  exact ⟨s, hs, i, IsOpenImmersion.lift (C.f i) (inclusion s ≫ z) hr,
    IsOpenImmersion.lift_fac _ _ _⟩

/-- To compare two ambient marked presentations on an affine test
it suffices to compare their restrictions on principal subsets where
the test map factors through a member of the specified open cover. -/
theorem MarkedRelativeQuotPresentation.same_of_affine_test_openCover
    (C : S.OpenCover.{0}) (z : affine B ⟶ S)
    {Y : Scheme.{0}} {f : Y ⟶ affine B} {E : Y.Modules} {n : ℕ}
    (P Q : MarkedRelativeQuotPresentation f E n)
    (h : ∀ (s : B) (i : C.I₀) (a : basic s ⟶ C.X i), a ≫ C.f i = inclusion s ≫ z →
      let k := (f ⁻¹ᵁ PrimeSpectrum.basicOpen s).ι
      ∃ d : P.target.restrict k ≅ Q.target.restrict k,
        (Scheme.Modules.restrictFunctor k).map P.hom ≫ d.hom =
          (Scheme.Modules.restrictFunctor k).map Q.hom) : P.Same Q := by
  let I := {s : B // ∃ (i : C.I₀) (a : basic s ⟶ C.X i), a ≫ C.f i = inclusion s ≫ z}
  let U (s : I) : Scheme.Opens (affine B) := PrimeSpectrum.basicOpen s.val
  have hU : IsOpenCover U := by
    rw [IsOpenCover]
    apply top_unique
    intro x _
    obtain ⟨s, hs, hi⟩ := exists_principal_factor_of_affine_test C z x
    exact Opens.mem_iSup.mpr ⟨⟨s, hi⟩, hs⟩
  apply P.same_of_base_openCover Q U hU
  intro s
  obtain ⟨i, a, ha⟩ := s.property
  exact h s.val i a ha

end HilbertQuarter.RelativeQuotRestriction
