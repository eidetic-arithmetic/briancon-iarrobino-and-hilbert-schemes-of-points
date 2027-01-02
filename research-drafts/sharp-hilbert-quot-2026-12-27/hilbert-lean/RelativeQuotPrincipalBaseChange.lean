import PresentedQuotAffineLocalizedOpen
import PresentedQuotPrincipalOverlap
import RelativeQuotFramedAffineBaseChange

/-! # The common principal ambient open after affine base change -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme

open AffineTest PolyModule SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048
set_option maxHeartbeats 600000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m : ℕ}
    (J : Ideal (Pol K m)) (g : Pol K m)

/-- The map from the localized test spectrum to the principal ambient
spectrum over the ground field. -/
def principalAmbientGroundMap : PrincipalAmbient J g →ₐ[K] LocalizedTest J g A :=
  ((principalAmbientTensor (A := A) J g).restrictScalars K).toAlgHom.comp
    (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := PrincipalAmbient J g))

/-- The test-ring matrix used for algebraic recharting is obtained by
applying the coordinate map of the base-changed principal spectrum. -/
theorem principalAmbientGroundMap_matrix {e : ℕ}
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient J g))ˣ) :
    Units.map (principalAmbientGroundMap (A := A) J g).toRingHom.mapMatrix.toMonoidHom G =
      principalFrameTransition (A := A) G := rfl

private theorem affineSheafLocalizationMap_one_tmul (x : Pol K m ⧸ J) :
    affineSheafLocalizationMap (A := A) J g ((1 : A) ⊗ₜ[K] x) =
      principalAmbientGroundMap J g (algebraMap _ (PrincipalAmbient J g) x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change _ = principalAmbientTensor J g
    ((1 : A) ⊗ₜ[K] algebraMap _ (PrincipalAmbient J g) (Ideal.Quotient.mk J p))
  rw [principalAmbientTensor_tmul]
  unfold affineSheafLocalizationMap
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [presentedBaseChange_tmul]
  rfl

private theorem principalAmbientGroundMap_transition {m' : ℕ}
    {I : Ideal (Pol K m')} {h : Pol K m'} (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I h) :
    ((principalAmbientTransition (A := A) F).restrictScalars K).toAlgHom.comp
        (principalAmbientGroundMap J g) =
      (principalAmbientGroundMap I h).comp F.toAlgHom := by
  apply AlgHom.ext
  intro x
  change principalAmbientTransition (A := A) (J := J) (g := g) (I := I) (t := h) F
      (principalAmbientTensor J g ((1 : A) ⊗ₜ[K] x)) =
    principalAmbientTensor I h ((1 : A) ⊗ₜ[K] F x)
  simp [principalAmbientTransition]

namespace FramedModel

variable {X : Scheme.{0}} {q : X ⟶ affine K} {r e : ℕ} {N : X.Modules}
    (U V : FramedModel (q := q) N r e)

local notation "Y" => pullback (Spec.algebraMap K A) q

/-- The principal ambient restriction of a base-changed framed affine
open in the polynomial presentation of its localization. -/
def baseChangePrincipalMap (g : Pol K U.a) : affine (LocalizedTest U.J g A) ⟶ Y :=
  Spec.map (affineSheafLocalizationHom (A := A) U.J g) ≫ U.baseChangeAmbientMap A

instance baseChangePrincipalMap_isOpenImmersion (g : Pol K U.a) :
    IsOpenImmersion (U.baseChangePrincipalMap (A := A) g) :=
  inferInstanceAs (IsOpenImmersion
    (Spec.map (affineSheafLocalizationHom (A := A) U.J g) ≫ U.baseChangeAmbientMap A))

@[reassoc]
theorem baseChangePrincipalMap_over (g : Pol K U.a) :
    U.baseChangePrincipalMap (A := A) g ≫ pullback.fst (Spec.algebraMap K A) q =
      Spec.algebraMap A (LocalizedTest U.J g A) := by
  rw [baseChangePrincipalMap, Category.assoc, baseChangeAmbientMap_over]
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map
    (CommRingCat.hom_ext (affineSheafLocalizationMap (A := A) U.J g).comp_algebraMap)

@[reassoc]
theorem baseChangePrincipalMap_comp_snd (g : Pol K U.a) :
    U.baseChangePrincipalMap (A := A) g ≫ pullback.snd (Spec.algebraMap K A) q =
      spec (principalAmbientGroundMap (A := A) U.J g).toRingHom ≫ U.toAmbientModel.principalMap g := by
  rw [baseChangePrincipalMap, Category.assoc, baseChangeAmbientMap_comp_snd,
    AmbientModel.principalMap, ← Category.assoc, ← Category.assoc]
  congr 1
  unfold baseChangeAmbientRight inclusion spec
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact affineSheafLocalizationMap_one_tmul U.J g x

/-- The localized presentations of an actual common principal open give
the same map into the base-changed ambient scheme. -/
theorem baseChangePrincipalMap_transition {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h) :
    spec (principalAmbientTransition (A := A)
      (U.toAmbientModel.principalAlgEquiv V.toAmbientModel H)).toRingHom ≫
        U.baseChangePrincipalMap (A := A) g = V.baseChangePrincipalMap (A := A) h := by
  let F := U.toAmbientModel.principalAlgEquiv V.toAmbientModel H
  let T := principalAmbientTransition (A := A) F
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangePrincipalMap_over, baseChangePrincipalMap_over]
    unfold Spec.algebraMap spec
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact T.commutes x
  · rw [Category.assoc, baseChangePrincipalMap_comp_snd, baseChangePrincipalMap_comp_snd,
      ← Category.assoc]
    have he : spec T.toRingHom ≫ spec (principalAmbientGroundMap (A := A) U.J g).toRingHom =
        spec (principalAmbientGroundMap (A := A) V.J h).toRingHom ≫ spec F.toRingHom := by
      unfold spec
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact AlgHom.congr_fun (principalAmbientGroundMap_transition (A := A) U.J g F) x
    rw [he, Category.assoc, AmbientModel.principalAlgEquiv_spec,
      AmbientModel.principalIso_inv_fac]

end FramedModel
end HilbertQuarter.QuotScheme
