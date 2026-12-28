import RelativeQuotDescent
import RelativeQuotQuasicoherentExtension

/-! # Quasicoherence of compatible marked quotients glued from affine opens -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

universe u

/-- The ambient marked cokernel of compatible quasicoherent quotients on
an affine open cover is itself quasicoherent. -/
theorem gluedMarkedQuotient_isQuasicoherent {X : Scheme.{u}} {I : Type u}
    (U : I → X.Opens) (hcover : IsOpenCover U) (haffine : ∀ i, IsAffineOpen (U i))
    {E : X.Modules} (N : ∀ i, (U i : Scheme).Modules)
    (p : ∀ i, E.restrict (U i).ι ⟶ N i) [∀ i, Epi (p i)] [∀ i, (N i).IsQuasicoherent]
    (hcompat : ∀ (i j : I) (V : X.Opens), V ≤ U i → V ≤ U j → ∀ (x : Γ(E,V)),
      (adjointMarkedMap U N p i).app V x = 0 ↔ (adjointMarkedMap U N p j).app V x = 0) :
    (gluedMarkedQuotient U N p).IsQuasicoherent := by
  let M := gluedMarkedQuotient U N p
  refine SheafOfModules.QuasicoherentData.isQuasicoherent (M := M)
    { I := I, X := U, coversTop := ?_, presentation := ?_ }
  · rwa [Opens.coversTop_iff]
  · intro i
    let e := (gluedMarkedQuotient_recovers U N p hcompat i).choose
    exact presentationOver M (U i) ((affineOpenPresentation (U i) (haffine i) (N i)).ofIsIso e.inv)

end HilbertQuarter.RelativeQuotRestriction
