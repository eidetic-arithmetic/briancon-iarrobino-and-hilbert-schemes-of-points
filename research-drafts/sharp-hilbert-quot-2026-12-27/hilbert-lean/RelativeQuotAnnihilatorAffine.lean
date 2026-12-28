import RelativeQuotAnnihilatorRestriction

/-! # Affine comparisons for annihilator ideal sheaves -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Finiteness of affine section modules is preserved by restriction along an
open immersion. -/
theorem finiteSections_restrict_openImmersion {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (M : X.Modules)
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) (U : Y.affineOpens) :
    Module.Finite Γ(Y, U) Γ(M.restrict j, U) := by
  let a := M.restrictAppIso j U
  let : Module.Finite Γ(X, j ''ᵁ U) Γ(M, j ''ᵁ U) :=
    hM ⟨j ''ᵁ U, U.2.image_of_isOpenImmersion j⟩
  let f : Γ(M, j ''ᵁ U) →ₛₗ[(j.appIso U).hom.hom] Γ(M.restrict j, U) :=
    { toFun := a.inv
      map_add' := map_add _
      map_smul' r s := Scheme.Modules.smul_restrictAppIso_inv_apply j M U r s }
  exact Module.Finite.of_surjective f (ConcreteCategory.bijective_of_isIso a.inv).surjective

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- On a spectrum the annihilator ideal sheaf is the scheme kernel of the
closed immersion cut out by the module annihilator. -/
theorem annihilatorIdealSheaf_eq_ker_Spec {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent]
    (hM : ∀ U : (Spec R).affineOpens, Module.Finite Γ(Spec R, U) Γ(M, U)) :
    annihilatorIdealSheaf M hM =
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Module.annihilator R (moduleSpecΓFunctor.obj M))))).ker := by
  let A := Module.annihilator R (moduleSpecΓFunctor.obj M)
  let m := CommRingCat.ofHom (Ideal.Quotient.mk A)
  let φ := Spec.map m
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply]
  change Module.annihilator Γ(Spec R, ⊤) Γ(M, ⊤) = RingHom.ker φ.appTop.hom
  have hφ : φ.appTop = (Scheme.ΓSpecIso R).hom ≫ m ≫ (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
  rw [hφ, ← Category.assoc, CommRingCat.hom_comp,
    RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).injective,
    CommRingCat.hom_comp, ← RingHom.comap_ker]
  change Module.annihilator Γ(Spec R, ⊤) Γ(M, ⊤) =
    (RingHom.ker (Ideal.Quotient.mk A)).comap (Scheme.ΓSpecIso R).hom.hom
  rw [Ideal.mk_ker]
  ext r
  simp only [Ideal.mem_comap, Module.mem_annihilator, A]
  change (∀ s : Γ(M, ⊤), r • s = 0) ↔
    ∀ s : Γ(M, ⊤), (Scheme.ΓSpecIso R).hom r • s = 0
  have hid : (⊤ : (Spec R).Opens).leTop.op = 𝟙 _ := Subsingleton.elim _ _
  simp [Scheme.Modules.smul_Spec_def, hid]

end HilbertQuarter.RelativeQuotRestriction
