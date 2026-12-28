import RelativeQuotFrames
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # Affine base change of a framed ambient open -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme.FramedModel
open AffineTest PolyModule

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e : ℕ} {N : X.Modules} (A : FramedModel (q := q) N r e)
    (B : Type) [CommRing B] [Algebra K B]

local notation "S" => Pol K A.a ⧸ A.J
local notation "Y" => pullback (Spec.algebraMap K B) q
local notation "π" => pullback.snd (Spec.algebraMap K B) q
local notation "T" => B ⊗[K] S

/-- The base change of the framed affine open is the spectrum of the
tensor product of its coordinate ring with the coefficient ring. -/
def baseChangeAmbientIso : pullback π A.map ≅ affine T :=
  pullbackLeftPullbackSndIso (Spec.algebraMap K B) q A.map ≪≫
    pullback.congrHom rfl A.over ≪≫ pullbackSpecIso K B S

/-- The tensor-spectrum chart as an open subscheme of the base-changed
ambient scheme. -/
def baseChangeAmbientMap : affine T ⟶ Y :=
  (A.baseChangeAmbientIso B).inv ≫ pullback.fst π A.map

instance baseChangeAmbientMap_isOpenImmersion : IsOpenImmersion (A.baseChangeAmbientMap B) :=
  inferInstanceAs (IsOpenImmersion ((A.baseChangeAmbientIso B).inv ≫ pullback.fst π A.map))

/-- The map from the tensor-spectrum chart back to the original affine open. -/
def baseChangeAmbientRight : affine T ⟶ affine S :=
  spec ((Algebra.TensorProduct.includeRight : S →ₐ[K] T).toRingHom)

@[reassoc]
theorem baseChangeAmbientIso_inv_snd :
    (A.baseChangeAmbientIso B).inv ≫ pullback.snd π A.map = A.baseChangeAmbientRight B := by
  simp [baseChangeAmbientIso, baseChangeAmbientRight, spec]

@[reassoc]
theorem baseChangeAmbientMap_over :
    A.baseChangeAmbientMap B ≫ pullback.fst (Spec.algebraMap K B) q = Spec.algebraMap B T := by
  simp [baseChangeAmbientMap, baseChangeAmbientIso]
  rfl

@[reassoc]
theorem baseChangeAmbientMap_comp_snd :
    A.baseChangeAmbientMap B ≫ π = A.baseChangeAmbientRight B ≫ A.map := by
  rw [baseChangeAmbientMap, Category.assoc, pullback.condition,
    baseChangeAmbientIso_inv_snd_assoc]

/-- The tensor-spectrum open is the pullback of the original framed open. -/
theorem baseChangeAmbient_isPullback :
    IsPullback (A.baseChangeAmbientMap B) (A.baseChangeAmbientRight B) π A.map :=
  IsPullback.of_iso_pullback ⟨A.baseChangeAmbientMap_comp_snd B⟩
    (A.baseChangeAmbientIso B).symm rfl (A.baseChangeAmbientIso_inv_snd B)

/-- The bundle pulled back from the ambient scheme uses the original
framed marking on the tensor-spectrum chart. -/
def baseChangeAmbientFrame :
    ((Scheme.Modules.pullback π).obj N).restrict (A.baseChangeAmbientMap B) ≅
      SheafOfModules.free (Fin e) := by
  let j := A.baseChangeAmbientMap B
  let right := A.baseChangeAmbientRight B
  let G := Scheme.Modules.pullback right
  exact (Scheme.Modules.restrictFunctorIsoPullback j).app ((Scheme.Modules.pullback π).obj N) ≪≫
    (Scheme.Modules.pullbackComp j π).app N ≪≫
    (Scheme.Modules.pullbackCongr (A.baseChangeAmbientMap_comp_snd B)).app N ≪≫
    ((Scheme.Modules.pullbackComp right A.map).app N).symm ≪≫
    G.mapIso (((Scheme.Modules.restrictFunctorIsoPullback A.map).app N).symm ≪≫ A.frame) ≪≫
    SheafOfModules.pullbackObjFreeIso right.toRingCatSheafHom (Fin e)

/-- In the tensor-spectrum chart the marked source is the tilde of the
free module used by the affine Quot classifier. -/
def baseChangeAmbientTildeFrame :
    ((Scheme.Modules.pullback π).obj N).restrict (A.baseChangeAmbientMap B) ≅
      tilde (ModuleCat.of (CommRingCat.of T) (Fin e → T)) :=
  A.baseChangeAmbientFrame B ≪≫ (tildeFinsupp (R := CommRingCat.of T) (Fin e)).symm ≪≫
    (tilde.functor (CommRingCat.of T)).mapIso
      (Finsupp.linearEquivFunOnFinite T T (Fin e)).toModuleIso

end HilbertQuarter.QuotScheme.FramedModel
