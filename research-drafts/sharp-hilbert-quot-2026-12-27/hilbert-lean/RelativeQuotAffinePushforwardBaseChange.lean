import RelativeQuotAffineSupportExtension
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Base change of a pushforward between affine spectra -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace HilbertQuarter.RelativeQuotRestriction

variable (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C]

private abbrev tensorRight : C →+* (B ⊗[A] C) :=
  (Algebra.TensorProduct.includeRight : C →ₐ[A] (B ⊗[A] C)).toRingHom

/-- Extension of scalars and restriction of scalars commute around the
tensor-product square, with the induced module structure over the new base. -/
def affineTensorModuleBaseChange (M : ModuleCat.{0} B) :
    (ModuleCat.restrictScalars (tensorRight A B C)).obj
        ((ModuleCat.extendScalars (algebraMap B (B ⊗[A] C))).obj M) ≅
      (ModuleCat.extendScalars (algebraMap A C)).obj
        ((ModuleCat.restrictScalars (algebraMap A B)).obj M) := by
  let : Module A M := Module.compHom M (algebraMap A B)
  let : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let D₀ := (ModuleCat.restrictScalars (algebraMap B (B ⊗[A] C))).obj
    (ModuleCat.of (B ⊗[A] C) (B ⊗[A] C))
  let C₀ := (ModuleCat.restrictScalars (algebraMap A C)).obj (ModuleCat.of C C)
  let dEquiv : D₀ ≃ₗ[B] (B ⊗[A] C) :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (Algebra.smul_def r (show B ⊗[A] C from x)).symm }
  let cEquiv : C₀ ≃ₗ[A] C :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (Algebra.smul_def r (show C from x)).symm }
  let M₁ := (ModuleCat.restrictScalars (tensorRight A B C)).obj
    ((ModuleCat.extendScalars (algebraMap B (B ⊗[A] C))).obj M)
  let M₂ := (ModuleCat.extendScalars (algebraMap A C)).obj
    ((ModuleCat.restrictScalars (algebraMap A B)).obj M)
  let F : M₁ ≃+ M₂ :=
    (TensorProduct.congr dEquiv (LinearEquiv.refl B M)).toAddEquiv.trans
      ((TensorProduct.comm B (B ⊗[A] C) M).toAddEquiv.trans
        ((AlgebraTensorModule.cancelBaseChange A B B M C).toAddEquiv.trans
          ((TensorProduct.comm A M C).toAddEquiv.trans
            (TensorProduct.congr cEquiv.symm (LinearEquiv.refl A M)).toAddEquiv)))
  let e : M₁ ≃ₗ[C] M₂ :=
    { toAddEquiv := F
      map_smul' := by
        intro c z
        change F (c • z) = c • F z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
        | tmul d m =>
          induction d using TensorProduct.inductionOn with
          | add x y hx hy =>
            simp only [TensorProduct.add_tmul, smul_add, map_add, hx, hy]
          | tmul b c' =>
            change F ((show D₀ from ((1 : B) ⊗ₜ[A] c) * (b ⊗ₜ[A] c')) ⊗ₜ[B] m) =
              c • F ((show D₀ from b ⊗ₜ[A] c') ⊗ₜ[B] m)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            rfl }
  exact e.toModuleIso

/-- The tensor-product square of affine spectra is cartesian. -/
theorem affineTensor_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] C))))
      (Spec.map (CommRingCat.ofHom (tensorRight A B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A C))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B C)

/-- Pulling back the pushforward of an affine module sheaf along the
coefficient-spectrum map gives the pushforward of the pulled-back sheaf
along the tensor-product square. -/
def affineTildePushforwardBaseChange (M : ModuleCat.{0} B) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A C)))).obj
      ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj (tilde M)) ≅
    (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom (tensorRight A B C)))).obj
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] C))))).obj
        (tilde M)) := by
  let f : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let g : CommRingCat.of A ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap A C)
  let i : CommRingCat.of B ⟶ CommRingCat.of (B ⊗[A] C) :=
    CommRingCat.ofHom (algebraMap B (B ⊗[A] C))
  let j : CommRingCat.of C ⟶ CommRingCat.of (B ⊗[A] C) :=
    CommRingCat.ofHom (tensorRight A B C)
  let M' := (ModuleCat.extendScalars i.hom).obj M
  exact (Scheme.Modules.pullback (Spec.map g)).mapIso (tildeRestrictScalarsIso f M).symm ≪≫
    (AffineSheaves.tildePullback g).app ((ModuleCat.restrictScalars f.hom).obj M) ≪≫
    (tilde.functor _).mapIso (affineTensorModuleBaseChange A B C M).symm ≪≫
    tildeRestrictScalarsIso j M' ≪≫
    (Scheme.Modules.pushforward (Spec.map j)).mapIso ((AffineSheaves.tildePullback i).app M).symm

private def pushforwardPullbackOfIso {U S : Scheme.{0}} (e : U ≅ S) (M : S.Modules) :
    (Scheme.Modules.pushforward e.hom).obj ((Scheme.Modules.pullback e.hom).obj M) ≅ M := by
  let L := Scheme.Modules.restrictAdjunction e.hom
  letI : IsIso (L.unit.app M) := by
    apply isIso_restrictUnit_of_vanishes e.hom M ⊥
    · simp [Scheme.Hom.opensRange_of_isIso]
    · intro V hV
      rw [show V = ⊥ from bot_unique hV]
      exact ⟨fun x y => M.isSheaf.section_ext fun _ h => False.elim h⟩
  exact (Scheme.Modules.pushforward e.hom).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback e.hom).app M).symm ≪≫
      (asIso (L.unit.app M)).symm

/-- The affine base-change isomorphism expressed using the categorical
pullback and its two projection maps. -/
def affineTildePushforwardPullbackBaseChange (M : ModuleCat.{0} B) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
    let g := Spec.map (CommRingCat.ofHom (algebraMap A C))
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj (tilde M)) ≅
      (Scheme.Modules.pushforward (pullback.snd f g)).obj
        ((Scheme.Modules.pullback (pullback.fst f g)).obj (tilde M)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let g := Spec.map (CommRingCat.ofHom (algebraMap A C))
  let i := Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] C)))
  let j := Spec.map (CommRingCat.ofHom (tensorRight A B C))
  let H : IsPullback i j f g := affineTensor_isPullback A B C
  let e := H.isoPullback
  let P := (Scheme.Modules.pullback (pullback.fst f g)).obj (tilde M)
  let W := (Scheme.Modules.pullback e.hom).obj P
  let ep : (Scheme.Modules.pullback i).obj (tilde M) ≅ W :=
    (Scheme.Modules.pullbackCongr H.isoPullback_hom_fst.symm).app (tilde M) ≪≫
      ((Scheme.Modules.pullbackComp e.hom (pullback.fst f g)).app (tilde M)).symm
  let ej : (Scheme.Modules.pushforward j).obj W ≅
      (Scheme.Modules.pushforward (pullback.snd f g)).obj
        ((Scheme.Modules.pushforward e.hom).obj W) :=
    (Scheme.Modules.pushforwardCongr H.isoPullback_hom_snd.symm).app W ≪≫
      ((Scheme.Modules.pushforwardComp e.hom (pullback.snd f g)).app W).symm
  exact affineTildePushforwardBaseChange A B C M ≪≫
    (Scheme.Modules.pushforward j).mapIso ep ≪≫ ej ≪≫
    (Scheme.Modules.pushforward (pullback.snd f g)).mapIso (pushforwardPullbackOfIso e P)

end HilbertQuarter.RelativeQuotRestriction
