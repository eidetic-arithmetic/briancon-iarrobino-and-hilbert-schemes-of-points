import SheafFrameRestrictionCoherence

/-! # The identity restriction preserves a marked free frame -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.SmoothJets

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem restrictUnitIso_id_hom (X : Scheme.{0}) :
    (restrictUnitIso (𝟙 X)).hom =
      (restrictFunctorId (X := X)).hom.app (SheafOfModules.unit X.ringCatSheaf) := by
  ext U x
  rw [restrictFunctorId_hom_app_app]
  change ((𝟙 X : X ⟶ X).appIso U).hom x =
    X.presheaf.map (eqToHom (show U = 𝟙 X ''ᵁ U by simp)).op x
  rw [Scheme.Hom.id_appIso]
  rfl

private theorem restrictFunctorComp_id_hom {X Y : Scheme.{0}} (j : X ⟶ Y)
    [IsOpenImmersion j] (M : Y.Modules) :
    (restrictFunctorComp (𝟙 X) j).inv.app M ≫
        (restrictFunctorCongr (Category.id_comp j).symm).inv.app M =
      (restrictFunctorId (X := X)).hom.app (M.restrict j) := by
  ext U x
  simp only [Hom.comp_app, restrictFunctorComp_inv_app_app, restrictFunctorCongr_inv_app_app,
    restrictFunctorId_hom_app_app]
  rw [restrict_map]
  have he : (j.opensFunctor.map (eqToHom (show U = 𝟙 X ''ᵁ U by simp))).op =
      (eqToHom (show (𝟙 X ≫ j) ''ᵁ U = j ''ᵁ (𝟙 X ''ᵁ U) by simp)).op ≫
        (eqToHom (show j ''ᵁ U = (𝟙 X ≫ j) ''ᵁ U by simp)).op := Subsingleton.elim _ _
  rw [he, Functor.map_comp]

/-- Pulling back a free frame through the identity triangle recovers
the original frame on the ambient open. -/
theorem pullTrivializationOn_id {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} {e : ℕ} (b : M.restrict j ≅ SheafOfModules.free (Fin e)) :
    pullTrivializationOn (𝟙 X) j j (Category.id_comp j).symm b = b := by
  let E := restrictFunctorId (X := X)
  let A := restrictUnitIso (𝟙 X)
  let I := restrictFunctor (𝟙 X)
  let O := SheafOfModules.unit X.ringCatSheaf
  have hA : A.inv ≫ E.hom.app O = 𝟙 O := by rw [← restrictUnitIso_id_hom, Iso.inv_hom_id]
  apply Iso.ext_inv
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin e))
  intro j₀
  rw [SheafOfModules.freeCofan_inj]
  let v : O ⟶ M.restrict j := SheafOfModules.ιFree j₀ ≫ b.inv
  change SheafOfModules.ιFree j₀ ≫ (restrictTrivialization (𝟙 X) b).inv ≫
      (restrictFunctorComp (𝟙 X) j).inv.app M ≫
        (restrictFunctorCongr (Category.id_comp j).symm).inv.app M = v
  rw [reassoc_of% (restrictTrivialization_inv_ι (𝟙 X) b j₀), restrictFunctorComp_id_hom]
  have hE : I.map v ≫ E.hom.app (M.restrict j) = E.hom.app O ≫ v := E.hom.naturality v
  rw [hE, ← Category.assoc, hA, Category.id_comp]

end HilbertQuarter.SmoothJets
