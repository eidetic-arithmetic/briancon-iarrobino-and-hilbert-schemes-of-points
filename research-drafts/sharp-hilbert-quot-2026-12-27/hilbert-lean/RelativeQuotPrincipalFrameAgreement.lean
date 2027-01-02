import RelativeQuotPrincipalFramePullback
import RelativeQuotPrincipalMatrixTransport
import SheafFramePullbackCoherence
import SheafFreePullbackComposition

/-! # Actual source frames on the common principal ambient open -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest PolyModule Scheme.Modules SheafOfModules SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e : ℕ} {N : X.Modules}
    (U V : FramedModel (q := q) N r e)
    {g : Pol K U.a} {h : Pol K V.a}

local notation "F" a => Scheme.Modules.pullback a
local notation "freePull[" a "," n "]" =>
  pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom a) (Fin n)

/-- Canonical free pullback composition gives the marking transition on
an actual common principal ambient open. -/
theorem principalOverlapFrameGoal_of_free_paste
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)
    (hFree : ∀ {X₁ Y₁ Z₁ : Scheme.{0}} (i : X₁ ⟶ Y₁) (j : Y₁ ⟶ Z₁),
      (pullbackComp i j).inv.app (SheafOfModules.free (R := Z₁.ringCatSheaf) (Fin e)) ≫
        (F i).map (freePull[j, e]).hom ≫ (freePull[i, e]).hom = (freePull[(i ≫ j), e]).hom) :
    U.PrincipalOverlapFrameGoal (B := B) V H := by
  apply U.principalOverlapFrameGoal_of_groundFrames (B := B) V H hFree
  intro W g'
  exact W.baseChangePrincipalFrame_as_ground_pullback (B := B) hFree g'

local notation "O" S => SheafOfModules.unit (Scheme.ringCatSheaf S)
local notation "unitPull[" a "]" => pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom a)

/-- The principal marking comparison reduces to the structure-sheaf
pullback composition law. -/
theorem principalOverlapFrameGoal_of_unit_paste
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)
    (hUnit : ∀ {X₁ Y₁ Z₁ : Scheme.{0}} (i : X₁ ⟶ Y₁) (j : Y₁ ⟶ Z₁),
      (pullbackComp i j).inv.app (O Z₁) ≫ (F i).map unitPull[j] ≫ unitPull[i] =
        unitPull[(i ≫ j)]) :
    U.PrincipalOverlapFrameGoal (B := B) V H := by
  apply U.principalOverlapFrameGoal_of_free_paste (B := B) V H
  intro X₁ Y₁ Z₁ i j
  exact pullbackFreeIso_comp_of_unit i j (hUnit i j) (Fin e)

/-- The actual marked frames on a common principal open have the specified
transition over every affine coefficient algebra. -/
theorem principalOverlapFrameGoal
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h) :
    U.PrincipalOverlapFrameGoal (B := B) V H := by
  apply U.principalOverlapFrameGoal_of_unit_paste (B := B) V H
  exact fun i j => pullbackUnitToUnit_comp i j

end HilbertQuarter.QuotScheme.FramedModel
