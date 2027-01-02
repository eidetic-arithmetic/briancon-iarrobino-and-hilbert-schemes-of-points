import RelativeQuotPrincipalClassComparison
import RelativeQuotPrincipalFrameAgreement

/-! # The ambient class of an actual principal transition -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest Overlap PolyModule SheafOfModules

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e n : ℕ} {N : X.Modules}
    (U V : FramedModel (q := q) N r e)

local notation "Y" => pullback (Spec.algebraMap K B) q
local notation "E" => Functor.obj (Scheme.Modules.pullback (pullback.snd (Spec.algebraMap K B) q)) N
local notation "O" S => SheafOfModules.unit (Scheme.ringCatSheaf S)
local notation "unitPull[" a "]" => pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom a)

/-- The two normalized chart tests on a common principal transition classify
the same ambient family, by the composition law for pullbacks of the
structure sheaf. -/
theorem affinePointRelativeClassesEquiv_principalTransition_of_unit_paste
    [IsSeparated q] [SheafOfModules.IsQuasicoherent E]
    (hE : ∀ W : Scheme.affineOpens Y, Module.Finite Γ(Y, W) Γ(E, W))
    {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)
    (hUnit : ∀ {X₁ Y₁ Z₁ : Scheme.{0}} (i : X₁ ⟶ Y₁) (j : Y₁ ⟶ Z₁),
      (Scheme.Modules.pullbackComp i j).inv.app (O Z₁) ≫ (Scheme.Modules.pullback i).map unitPull[j] ≫
        unitPull[i] = unitPull[(i ≫ j)])
    (i : Index U.a e n) (j : Index V.a e n)
    (p : PrincipalTransitionSource i j (U.overlapRingEquiv V H) (U.overlapMatrix V H) B) :
    let s := principalSupportPoints i U.J g p.val
    let t := principalSupportPoints j V.J h
      (principalTransitionPoints i j (U.overlapRingEquiv V H) (U.overlapMatrix V H) p).val
    (U.affinePointRelativeClassesEquiv B hE (affinePresentedChartPoint i U.J s.val)).val =
      (V.affinePointRelativeClassesEquiv B hE (affinePresentedChartPoint j V.J t.val)).val :=
  U.affinePointRelativeClassesEquiv_principalTransition_of_frame V hE H
    (U.principalOverlapFrameGoal_of_unit_paste (B := B) V H hUnit) i j p

end HilbertQuarter.QuotScheme.FramedModel
