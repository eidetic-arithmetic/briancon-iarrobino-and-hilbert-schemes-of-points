/-
Copyright (c) 2026 The Tau Ceti contributors.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted for the pinned Mathlib workspace from the following Tau Ceti files at
889d196cf3a0de6adc10f4af973ade7627be7052:
* TauCeti/RingTheory/Localization/Annihilator.lean
* TauCeti/AlgebraicGeometry/Modules/Localization.lean
* TauCeti/AlgebraicGeometry/Scheme/Opens.lean
* TauCeti/AlgebraicGeometry/Modules/Annihilator.lean
-/
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Localization.Ideal

/-! # Annihilator ideals for finite quasicoherent modules -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace HilbertQuarter.RelativeQuotRestriction

/-- The annihilator of a finite module commutes with localization. -/
theorem annihilator_localized_eq_map {R A M N : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Module A N] [IsScalarTower R A N] [Module.Finite R M] (S : Submonoid R)
    [IsLocalization S A] (f : M →ₗ[R] N) [IsLocalizedModule S f] :
    Module.annihilator A N = (Module.annihilator R M).map (algebraMap R A) := by
  classical
  apply le_antisymm
  · intro x hx
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq S x
    obtain ⟨generators, hspan⟩ := Module.Finite.fg_top (R := R) (M := M)
    have hzero (m : M) : ∃ t : S, (t : R) • r • m = 0 := by
      have h : f (r • m) = 0 := calc
        _ = (IsLocalization.mk' A r s * algebraMap R A s) • f m := by
          rw [map_smul, IsLocalization.mk'_spec, algebraMap_smul]
        _ = 0 := by rw [mul_smul, Module.mem_annihilator.mp hx]
      exact (IsLocalizedModule.eq_zero_iff S f).mp h
    choose factor hfactor using hzero
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨∏ m ∈ generators, (factor m : R), S.prod_mem (fun m _ => (factor m).property), ?_⟩
    rw [← Submodule.annihilator_top, ← hspan, Submodule.mem_annihilator_span]
    rintro ⟨m, hm⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun m => (factor m : R)) hm
    rw [hc, mul_comm _ c, mul_assoc, mul_smul, mul_smul, hfactor m, smul_zero]
  · apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    refine Module.mem_annihilator.mpr fun y => ?_
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f y
    simp [algebraMap_smul, ← IsLocalizedModule.mk'_smul, Module.mem_annihilator.mp hr]


section AnnihilatorIdeal

universe u

open Scheme.Modules
open scoped AlgebraicGeometry

variable {X : Scheme.{u}} {U : X.Opens} (M : X.Modules) (f : Γ(X, U))

local instance basicOpenModule : Module Γ(X, U) Γ(M, X.basicOpen f) :=
  Module.compHom _ (algebraMap Γ(X, U) Γ(X, X.basicOpen f))

local instance basicOpenScalarTower : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(M, X.basicOpen f) :=
  IsScalarTower.of_compHom _ _ _

private def restrictBasicOpen : Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen f) where
  toFun := M.presheaf.map (homOfLE (X.basicOpen_le f)).op
  map_add' := map_add _
  map_smul' r m := M.map_smul _ r m

private theorem affineChart_restrictFunctions (hU : IsAffineOpen U) (V : (Spec Γ(X, U)).Opens) :
    X.presheaf.map (homOfLE (by
        simpa [hU.opensRange_fromSpec] using hU.fromSpec.image_le_opensRange V)).op ≫
      (hU.fromSpec.appIso V).hom =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map V.leTop.op := by
  rw [← hU.fromSpec.appLE_appIso_inv (by simp [hU.fromSpec_preimage_self]), Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc,
    ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem restrictBasicOpen_isLocalized [M.IsQuasicoherent] (hU : IsAffineOpen U) :
    IsLocalizedModule.Away f (restrictBasicOpen M f) := by
  let N := M.restrict hU.fromSpec
  let D : (Spec Γ(X, U)).Opens := PrimeSpectrum.basicOpen f
  have htop : hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have hD : hU.fromSpec ''ᵁ D = X.basicOpen f := hU.fromSpec_image_basicOpen f
  let toSpec : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, ⊤) :=
    { toFun := M.presheaf.map (homOfLE htop.le).op ≫ (M.restrictAppIso hU.fromSpec ⊤).inv
      map_add' := map_add _
      map_smul' r x := by
        rw [RingHom.id_apply, smul_Spec_def, ConcreteCategory.comp_apply,
          M.map_smul, smul_restrictAppIso_inv_apply, ← ConcreteCategory.comp_apply,
          affineChart_restrictFunctions]
        rfl }
  let fromSpec : Γ(N, D) →ₗ[Γ(X, U)] Γ(M, X.basicOpen f) :=
    { toFun := (M.restrictAppIso hU.fromSpec D).hom ≫ M.presheaf.map (homOfLE hD.ge).op
      map_add' := map_add _
      map_smul' r x := by
        rw [RingHom.id_apply, smul_Spec_def, ConcreteCategory.comp_apply,
          smul_restrictAppIso_hom_apply, M.map_smul, ← algebraMap_smul Γ(X, X.basicOpen f) r]
        congr 1
        have hr : (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map D.leTop.op ≫
            (hU.fromSpec.appIso D).inv ≫ X.presheaf.map (homOfLE hD.ge).op =
            X.presheaf.map (homOfLE (X.basicOpen_le f)).op := by
          rw [← Category.assoc, ← Category.assoc, ← affineChart_restrictFunctions hU D]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
          rfl
        exact ConcreteCategory.congr_hom hr r }
  let res := ((modulesSpecToSheaf.obj N).obj.map D.leTop.op).hom
  have hres : IsLocalizedModule.Away f res :=
    (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance f
  have hcompare : restrictBasicOpen M f = fromSpec ∘ₗ res ∘ₗ toSpec := by
    have h : M.presheaf.map (homOfLE (X.basicOpen_le f)).op =
        (M.presheaf.map (homOfLE htop.le).op ≫ (M.restrictAppIso hU.fromSpec ⊤).inv) ≫
          N.presheaf.map D.leTop.op ≫
          (M.restrictAppIso hU.fromSpec D).hom ≫ M.presheaf.map (homOfLE hD.ge).op := by
      dsimp only [N]
      simp only [Category.assoc, map_restrictAppIso_hom_assoc, Iso.inv_hom_id_assoc,
        ← Functor.map_comp]
      rfl
    exact LinearMap.ext fun x => ConcreteCategory.congr_hom h x
  have : IsIso (homOfLE htop.le) := homOfLE_isIso_of_eq _ htop
  have : IsIso (homOfLE hD.ge) := homOfLE_isIso_of_eq _ hD.symm
  have hto : Function.Bijective toSpec := ConcreteCategory.bijective_of_isIso
    (M.presheaf.map (homOfLE htop.le).op ≫ (M.restrictAppIso hU.fromSpec ⊤).inv)
  have hfrom : Function.Bijective fromSpec := ConcreteCategory.bijective_of_isIso
    ((M.restrictAppIso hU.fromSpec D).hom ≫ M.presheaf.map (homOfLE hD.ge).op)
  unfold IsLocalizedModule.Away at *
  rw [hcompare, IsLocalizedModule.comp_iff_of_bijective_left _ _ hfrom,
    IsLocalizedModule.comp_iff_of_bijective_right _ _ hto]
  exact hres

/-- A quasi-coherent module with finite sections over every affine open has an
annihilator ideal sheaf given on each affine open by the annihilator of its sections. -/
def annihilatorIdealSheaf [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) : X.IdealSheafData where
  ideal U := Module.annihilator Γ(X, U) Γ(M, U)
  map_ideal_basicOpen U f := by
    exact (@annihilator_localized_eq_map Γ(X, U) Γ(X, X.basicOpen f) Γ(M, U) Γ(M, X.basicOpen f)
      _ _ _ _ _ _ (basicOpenModule M f) _ (basicOpenScalarTower M f) (hM U) (.powers f)
      (U.property.isLocalization_basicOpen f) (restrictBasicOpen M f)
      (restrictBasicOpen_isLocalized M f U.property)).symm

end AnnihilatorIdeal

end HilbertQuarter.RelativeQuotRestriction
