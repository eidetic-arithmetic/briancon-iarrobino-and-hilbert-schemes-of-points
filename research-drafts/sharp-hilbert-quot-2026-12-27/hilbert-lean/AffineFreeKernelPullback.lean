import AffineQuotientPullback
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Pullback of marked affine free-module quotients -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HilbertQuarter.AffineSheafQuotient

open AffineSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R S : CommRingCat.{0}} (f : R ⟶ S) (e : ℕ)

local notation "F" => Scheme.Modules.pullback (Spec.map f)
local notation "P" => ModuleCat.of R (Fin e → R)
local notation "P'" => ModuleCat.of S (Fin e → S)

private def freeScalarEquiv :
    (ModuleCat.extendScalars f.hom).obj P ≃ₗ[S] P' :=
  letI := f.hom.toAlgebra
  TensorProduct.piScalarRight R S S (Fin e)

/-- Pullback of the tilde of the free module, in the coordinate frame
used to write its sections. -/
def freeTildePullback : (F).obj (tilde P) ≅ tilde P' :=
  (tildePullback f).app P ≪≫
    (tilde.functor S).mapIso (freeScalarEquiv f e).toModuleIso

/-- In coordinates, extension of the kernel is the span of its original
vectors with the ring map applied entry by entry. -/
theorem extendedFreeKernel_map (W : Submodule R P) :
    (extendedKernel f W).map (freeScalarEquiv f e).toLinearMap =
      Submodule.span S ((fun v : Fin e → R => f.hom ∘ v) '' (W : Set (Fin e → R))) := by
  let := f.hom.toAlgebra
  change (W.baseChange S).map (freeScalarEquiv f e).toLinearMap = _
  rw [Submodule.baseChange_eq_span, Submodule.map_span]
  apply congrArg (Submodule.span S)
  rw [Submodule.map_coe, Set.image_image]
  congr 1
  funext v j
  change TensorProduct.piScalarRight R S S (Fin e) ((1 : S) ⊗ₜ[R] v) j = f.hom (v j)
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  exact mul_one _

/-- The span of the coordinate images describes the actual marked affine
pullback, including its quotient map. No flatness of the ring map is required. -/
theorem pullback_ofFreeKernel (W : Submodule R P) :
    let U := ofKernel W
    let V := ofKernel (Submodule.span S ((fun v : Fin e → R => f.hom ∘ v) '' (W : Set (Fin e → R))))
    ∃ a : (F).obj U.target ≅ V.target,
      (F).map U.hom ≫ a.hom = (freeTildePullback f e).hom ≫ V.hom := by
  intro U V
  let W₁ := extendedKernel f W
  let W₂ := Submodule.span S ((fun v : Fin e → R => f.hom ∘ v) '' (W : Set (Fin e → R)))
  let E := freeScalarEquiv f e
  let Q := Submodule.Quotient.equiv W₁ W₂ E (extendedFreeKernel_map f e W)
  let G := tilde.functor S
  obtain ⟨b, hb⟩ := pullback_ofKernel f W
  have hQ : ModuleCat.ofHom W₁.mkQ ≫ Q.toModuleIso.hom =
      E.toModuleIso.hom ≫ ModuleCat.ofHom W₂.mkQ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  refine ⟨b.symm ≪≫ G.mapIso Q.toModuleIso, ?_⟩
  change (F).map U.hom ≫ b.inv ≫ G.map Q.toModuleIso.hom =
    ((tildePullback f).hom.app P ≫ G.map E.toModuleIso.hom) ≫ G.map (ModuleCat.ofHom W₂.mkQ)
  rw [← hb]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  have hG : (ofKernel W₁).hom ≫ G.map Q.toModuleIso.hom =
      G.map (E.toModuleIso.hom ≫ ModuleCat.ofHom W₂.mkQ) :=
    (G.map_comp (ModuleCat.ofHom W₁.mkQ) Q.toModuleIso.hom).symm.trans
      (congrArg G.map hQ)
  exact congrArg ((tildePullback f).hom.app P ≫ ·) hG

end HilbertQuarter.AffineSheafQuotient
