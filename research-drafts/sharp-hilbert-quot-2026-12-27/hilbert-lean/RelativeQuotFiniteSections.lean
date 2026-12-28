import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite affine sections of marked quasicoherent quotients -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem globalSections_surjective_of_epi {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) [Epi f] : Function.Surjective (f.app ⊤) := by
  let c := (tilde.adjunction (R := R)).counit
  have : IsIso (c.app M) := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance
  have : IsIso (c.app N) := (isQuasicoherent_iff_isIso_fromTildeΓ N).mp inferInstance
  have hc : (tilde.functor R).map (moduleSpecΓFunctor.map f) ≫ c.app N = c.app M ≫ f :=
    c.naturality f
  have h : (tilde.functor R).map (moduleSpecΓFunctor.map f) = c.app M ≫ f ≫ inv (c.app N) := by
    rw [← Category.assoc, ← hc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have : Epi ((tilde.functor R).map (moduleSpecΓFunctor.map f)) := h ▸ inferInstance
  exact (ModuleCat.epi_iff_surjective (moduleSpecΓFunctor.map f)).mp
    ((tilde.functor R).epi_of_epi_map inferInstance)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Taking sections on an affine open preserves epimorphisms between
quasicoherent sheaves of modules. -/
theorem sections_surjective_of_quasicoherent_epi {X : Scheme.{u}}
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) [Epi f] (U : X.affineOpens) : Function.Surjective (f.app U) := by
  let j := U.2.fromSpec
  let F := Scheme.Modules.restrictFunctor j
  let g := F.map f
  have : Epi g := (Functor.preservesEpimorphisms_of_adjunction
    (Scheme.Modules.restrictAdjunction j)).preserves f
  have htop : j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.2.opensRange_fromSpec]
  let eM := M.restrictAppIso j ⊤ ≪≫ M.presheaf.mapIso (eqToIso htop).op.symm
  let eN := N.restrictAppIso j ⊤ ≪≫ N.presheaf.mapIso (eqToIso htop).op.symm
  have h : g.app ⊤ ≫ eN.hom = eM.hom ≫ f.app U := by
    dsimp only [eM, eN, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.op_inv, eqToIso.hom,
      eqToIso.inv]
    have h' : M.presheaf.map ((eqToHom htop.symm).op) ≫ f.app U =
        f.app (j ''ᵁ ⊤) ≫ N.presheaf.map ((eqToHom htop.symm).op) :=
      f.mapPresheaf.naturality ((eqToHom htop.symm).op)
    have h'' : g.app ⊤ ≫ (N.restrictAppIso j ⊤).hom =
        (M.restrictAppIso j ⊤).hom ≫ f.app (j ''ᵁ ⊤) := rfl
    rw [← Category.assoc, h'']
    simp only [Category.assoc, h']
  intro y
  obtain ⟨x,hx⟩ := globalSections_surjective_of_epi g (eN.inv y)
  refine ⟨eM.hom x, ?_⟩
  have h' := ConcreteCategory.congr_hom h x
  exact h'.symm.trans (by rw [ConcreteCategory.comp_apply, hx, Iso.inv_hom_id_apply])

/-- If the source of a marked quasicoherent quotient has finite sections on an
affine open, then so does the target. -/
theorem finiteSections_of_quasicoherent_epi {X : Scheme.{u}}
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) [Epi f] (U : X.affineOpens) [Module.Finite Γ(X, U) Γ(M, U)] :
    Module.Finite Γ(X, U) Γ(N, U) := by
  let fl : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) := (f.val.app (Opposite.op (U : X.Opens))).hom
  exact Module.Finite.of_surjective fl (sections_surjective_of_quasicoherent_epi f U)

end HilbertQuarter.RelativeQuotRestriction
