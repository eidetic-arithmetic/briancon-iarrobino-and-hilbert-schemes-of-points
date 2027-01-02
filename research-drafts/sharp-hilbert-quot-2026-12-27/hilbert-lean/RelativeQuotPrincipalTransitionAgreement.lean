import RelativeQuotPrincipalTransitionClasses
import SheafFramePullbackCoherence

/-! # Marked agreement on the normalized principal transition cuts -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest Overlap PolyModule

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e n : ℕ} {N : X.Modules}
    (U V : FramedModel (q := q) N r e)

local notation "Y" => pullback (Spec.algebraMap K B) q
local notation "E" => Functor.obj (Scheme.Modules.pullback (pullback.snd (Spec.algebraMap K B) q)) N

/-- The normalized source and target tests of the actual principal
transition classify the same ambient marked quotient. -/
theorem affinePointRelativeClassesEquiv_principalTransition
    [IsSeparated q] [SheafOfModules.IsQuasicoherent E]
    (hE : ∀ W : Scheme.affineOpens Y, Module.Finite Γ(Y, W) Γ(E, W))
    {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)
    (i : Index U.a e n) (j : Index V.a e n)
    (p : PrincipalTransitionSource i j (U.overlapRingEquiv V H) (U.overlapMatrix V H) B) :
    let s := principalSupportPoints i U.J g p.val
    let t := principalSupportPoints j V.J h
      (principalTransitionPoints i j (U.overlapRingEquiv V H) (U.overlapMatrix V H) p).val
    (U.affinePointRelativeClassesEquiv B hE (affinePresentedChartPoint i U.J s.val)).val =
      (V.affinePointRelativeClassesEquiv B hE (affinePresentedChartPoint j V.J t.val)).val :=
  U.affinePointRelativeClassesEquiv_principalTransition_of_unit_paste V hE H
    (fun f g => SmoothJets.pullbackUnitToUnit_comp f g) i j p

end HilbertQuarter.QuotScheme.FramedModel
