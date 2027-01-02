import ClosedImmersionAffineTests

/-! # Closed immersions from local equations on affine tests -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter

/-- It suffices to describe the affine tests of a monomorphism over each
member of a target cover by the affine tests of a closed subscheme there. -/
theorem isClosedImmersion_of_openCover_same_affine_tests
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Mono f] (U : Y.OpenCover)
    (h : ∀ i : U.I₀, ∃ (Z : Scheme.{0}) (g : Z ⟶ U.X i), IsClosedImmersion g ∧
      ∀ (A : CommRingCat.{0}) (p : Spec A ⟶ U.X i),
        (∃ u : Spec A ⟶ X, u ≫ f = p ≫ U.f i) ↔
          ∃ v : Spec A ⟶ Z, v ≫ g = p) :
    IsClosedImmersion f := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) U]
  intro i
  change IsClosedImmersion (pullback.snd f (U.f i))
  obtain ⟨Z, g, hg, he⟩ := h i
  let _ : IsClosedImmersion g := hg
  apply isClosedImmersion_of_same_affine_tests _ g
  intro A p
  rw [← he A p]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u ≫ pullback.fst f (U.f i), ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hu]
  · rintro ⟨u, hu⟩
    exact ⟨pullback.lift u p hu, by simp⟩

end HilbertQuarter
