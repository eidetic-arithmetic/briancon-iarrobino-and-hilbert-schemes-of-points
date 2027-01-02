import AffineFreeFramePullback
import RelativeQuotFramedCoefficientGeometry
import SheafFrameCoefficientSquare

/-! # Compatibility of actual chart source markings under coefficient change -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineSheafQuotient AffineTest PolyModule Scheme.Modules SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

private theorem iso_coordinates_eq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {S T T' : C} {W U U' : D} (k : W ≅ F.obj S)
    (b : S ≅ T) (b' : W ≅ U) (s : T ≅ T') (t : U ≅ U') (z : F.obj T ≅ U)
    (v : F.obj T' ≅ U') (hz : z ≪≫ t = F.mapIso s ≪≫ v)
    (h : k ≪≫ F.mapIso (b ≪≫ s) ≪≫ v = b' ≪≫ t) :
    k ≪≫ F.mapIso b ≪≫ z = b' := by
  apply Iso.ext
  apply (cancel_mono t.hom).mp
  have h' : (k ≪≫ F.mapIso b ≪≫ z) ≪≫ t = b' ≪≫ t := by
    simpa only [Functor.mapIso_trans, Iso.trans_assoc, hz] using h
  exact congrArg Iso.hom h'

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e : ℕ} {N : X.Modules}
    (A : FramedModel (q := q) N r e) (u : B →ₐ[K] C)

local notation "S" => Pol K A.a ⧸ A.J
local notation "f" => framedCoefficientHom u A.J
local notation "g" => Spec.map f
local notation "i" => A.baseChangeAmbientMap B
local notation "j" => A.baseChangeAmbientMap C
local notation "p" => pullback.snd (Spec.algebraMap K B) q
local notation "p'" => pullback.snd (Spec.algebraMap K C) q
local notation "t" => relativeCoeffAmbientMap q u
local notation "F" a => Scheme.Modules.pullback a
local notation "E" => Functor.obj (F p) N

private theorem baseChangeAmbientTildeFrame_comp_pi (B : Type) [CommRing B] [Algebra K B] :
    A.baseChangeAmbientTildeFrame B ≪≫ piTildeFrame (B ⊗[K] S) e =
      A.baseChangeAmbientFrame B := by
  have h : (piTildeFrame (B ⊗[K] S) e).symm =
      (tildeFinsupp (R := CommRingCat.of (B ⊗[K] S)) (Fin e)).symm ≪≫
      (tilde.functor (CommRingCat.of (B ⊗[K] S))).mapIso
        (Finsupp.linearEquivFunOnFinite (B ⊗[K] S) (B ⊗[K] S) (Fin e)).toModuleIso := by
    unfold piTildeFrame
    simp only [Iso.trans_symm]
    rfl
  unfold baseChangeAmbientTildeFrame
  rw [← h, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- The actual affine tilde frame after coefficient change is the transport
of the original frame along the square of ambient maps. -/
theorem baseChangeAmbientTildeFrame_coefficient :
    (restrictFunctor j).mapIso (pullbackSourceIso t p p' (relativeCoeffAmbientMap_snd q u) N) ≪≫
      (restrictPullbackSquare g i j t (A.baseChangeAmbientMap_coefficient q u)).app E ≪≫
      (F g).mapIso (A.baseChangeAmbientTildeFrame B) ≪≫ freeTildePullback f e =
    A.baseChangeAmbientTildeFrame C := by
  let σ := pullbackSourceIso t p p' (relativeCoeffAmbientMap_snd q u) N
  let k := (restrictFunctor j).mapIso σ ≪≫
    (restrictPullbackSquare g i j t (A.baseChangeAmbientMap_coefficient q u)).app E
  let s := piTildeFrame (B ⊗[K] S) e
  let s' := piTildeFrame (C ⊗[K] S) e
  let a := A.map
  let v := A.baseChangeAmbientRight B
  let w := A.baseChangeAmbientRight C
  let c := ((restrictFunctorIsoPullback a).app N).symm ≪≫ A.frame
  let d := SheafOfModules.pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom g) (Fin e)
  have h : k ≪≫ (F g).mapIso (A.baseChangeAmbientFrame B) ≪≫ d = A.baseChangeAmbientFrame C := by
    change k ≪≫ (F g).mapIso (chartFrameFromGround i p v a
      (A.baseChangeAmbientMap_comp_snd B) c) ≪≫ d =
        chartFrameFromGround j p' w a (A.baseChangeAmbientMap_comp_snd C) c
    simpa only [k, σ, Iso.trans_assoc] using
      chartFrameFromGround_coefficient g i j t p p' v w a
      (A.baseChangeAmbientMap_coefficient q u) (relativeCoeffAmbientMap_snd q u)
      (A.affineCoefficientMap_right q u) (A.baseChangeAmbientMap_comp_snd B)
      (A.baseChangeAmbientMap_comp_snd C) c
  have hz : freeTildePullback f e ≪≫ s' = (F g).mapIso s ≪≫ d :=
    freeTildePullback_eq_pullbackTrivialization f e
  have h' : k ≪≫ (F g).mapIso (A.baseChangeAmbientTildeFrame B ≪≫ s) ≪≫ d =
      A.baseChangeAmbientTildeFrame C ≪≫ s' := by
    rw [show A.baseChangeAmbientTildeFrame B ≪≫ s = A.baseChangeAmbientFrame B from
      baseChangeAmbientTildeFrame_comp_pi A B,
      show A.baseChangeAmbientTildeFrame C ≪≫ s' = A.baseChangeAmbientFrame C from
      baseChangeAmbientTildeFrame_comp_pi A C]
    exact h
  simpa only [k, σ, Iso.trans_assoc] using iso_coordinates_eq (F g) k _ _ s s' _ d hz h'

end HilbertQuarter.QuotScheme.FramedModel
