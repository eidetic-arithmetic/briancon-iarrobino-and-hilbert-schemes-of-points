import RelativeQuotMarkedClasses
import Mathlib.Topology.Sets.OpenCover

/-! # Marked uniqueness on an open cover of the test -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction.MarkedRelativeQuotPresentation

universe u

/-- Agreement of the marked maps on inverse images of a base open cover
determines the ambient marked isomorphism. -/
theorem same_of_base_openCover {X T : Scheme.{u}} {f : X ⟶ T} {E : X.Modules} {n : ℕ}
    (P Q : MarkedRelativeQuotPresentation f E n)
    {I : Type u} (U : I → T.Opens) (hU : IsOpenCover U)
    (h : ∀ i, let j := (f ⁻¹ᵁ U i).ι
      ∃ d : P.target.restrict j ≅ Q.target.restrict j,
        (Scheme.Modules.restrictFunctor j).map P.hom ≫ d.hom =
          (Scheme.Modules.restrictFunctor j).map Q.hom) :
    P.Same Q := by
  let _ : Epi P.hom := P.epi
  let _ : Epi Q.hom := Q.epi
  exact markedQuotient_iso_of_openCover (fun i => f ⁻¹ᵁ U i)
    (hU.comap ⟨f, f.continuous⟩) P.hom Q.hom h

end HilbertQuarter.RelativeQuotRestriction.MarkedRelativeQuotPresentation
