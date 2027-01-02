import AffineFreeKernelPullback
import AffineMarkedKernelTransition

/-! # Marked affine pullback through a change of coordinates -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.AffineSheafQuotient

open SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] {e : ℕ}
    (F : R ≃ₐ[A] S) (g : (Matrix (Fin e) (Fin e) S)ˣ)

local notation "RS" => CommRingCat.of R
local notation "SS" => CommRingCat.of S
local notation "f" => CommRingCat.ofHom (RingEquiv.toRingHom (AlgEquiv.toRingEquiv F))
local notation "P" => Scheme.Modules.pullback (Spec.map f)

/-- Change to the new coordinates of a free sheaf on the same affine
scheme. The columns of the frame matrix express the new basis in the old. -/
def tildeFrameChange :
    tilde (ModuleCat.of SS (Fin e → S)) ≅ tilde (ModuleCat.of SS (Fin e → S)) :=
  let E : (Fin e → S) ≃ₗ[S] (Fin e → S) :=
    markedTransitionVector (AlgEquiv.refl : S ≃ₐ[A] S) g
  (tilde.functor SS).mapIso E.toModuleIso

private theorem span_coord_to_kernel (W : Submodule R (Fin e → R)) :
    Submodule.span S ((fun v : Fin e → R => F ∘ v) '' (W : Set _)) =
      markedTransitionKernel F (1 : (Matrix (Fin e) (Fin e) S)ˣ) W := by
  let : RingHomSurjective F.toRingHom := ⟨F.surjective⟩
  change Submodule.span S _ = W.map (markedTransitionVector F 1).toLinearMap
  let f' := (markedTransitionVector F (1 : (Matrix (Fin e) (Fin e) S)ˣ)).toLinearMap
  have he : (fun v : Fin e → R => F ∘ v) = f' := by
    funext v
    change F ∘ v = markedTransitionVector F 1 v
    simp only [markedTransitionVector_apply, inv_one, Units.val_one, Matrix.one_mulVec]
  rw [he, ← Submodule.map_coe f' W, Submodule.span_eq]

/-- Transporting the localized algebraic kernel by the affine coordinate
isomorphism and a frame change gives a marked sheaf isomorphism. -/
theorem pullback_ofKernel_markedTransition (W : Submodule R (Fin e → R)) :
    let U := ofKernel (M := ModuleCat.of RS (Fin e → R)) W
    let V := ofKernel (M := ModuleCat.of SS (Fin e → S)) (markedTransitionKernel F g W)
    ∃ a : (P).obj U.target ≅ V.target,
      (P).map U.hom ≫ a.hom = (freeTildePullback f e ≪≫ tildeFrameChange (A := A) g).hom ≫ V.hom := by
  intro U V
  let W₀ := Submodule.span S ((fun v : Fin e → R => F ∘ v) '' (W : Set _))
  let W₁ := markedTransitionKernel F g W
  let E : (Fin e → S) ≃ₗ[S] (Fin e → S) :=
    markedTransitionVector (AlgEquiv.refl : S ≃ₐ[A] S) g
  have hmap : W₀.map E.toLinearMap = W₁ := by
    rw [show W₀ = markedTransitionKernel F (1 : (Matrix (Fin e) (Fin e) S)ˣ) W from
      span_coord_to_kernel F W]
    change markedTransitionKernel (AlgEquiv.refl : S ≃ₐ[A] S) g
      (markedTransitionKernel F 1 W) = _
    rw [markedTransitionKernel_trans]
    have hF : F.trans (AlgEquiv.refl : S ≃ₐ[A] S) = F := by
      apply AlgEquiv.ext
      intro x
      rfl
    simp [W₁, hF]
  let C := Submodule.Quotient.equiv W₀ W₁ E hmap
  let G := tilde.functor SS
  have hC : ModuleCat.ofHom W₀.mkQ ≫ C.toModuleIso.hom =
      E.toModuleIso.hom ≫ ModuleCat.ofHom W₁.mkQ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  obtain ⟨b, hb⟩ := pullback_ofFreeKernel f e W
  refine ⟨b ≪≫ G.mapIso C.toModuleIso, ?_⟩
  change (P).map U.hom ≫ b.hom ≫ G.map C.toModuleIso.hom =
    ((freeTildePullback f e).hom ≫ G.map E.toModuleIso.hom) ≫ G.map (ModuleCat.ofHom W₁.mkQ)
  rw [← Category.assoc, hb]
  simp only [Category.assoc]
  have hc : (ofKernel W₀).hom ≫ G.map C.toModuleIso.hom =
      G.map E.toModuleIso.hom ≫ G.map (ModuleCat.ofHom W₁.mkQ) :=
    (G.map_comp (ModuleCat.ofHom W₀.mkQ) C.toModuleIso.hom).symm.trans
      ((congrArg G.map hC).trans (G.map_comp E.toModuleIso.hom (ModuleCat.ofHom W₁.mkQ)))
  exact congrArg ((freeTildePullback f e).hom ≫ ·) hc

end HilbertQuarter.AffineSheafQuotient
