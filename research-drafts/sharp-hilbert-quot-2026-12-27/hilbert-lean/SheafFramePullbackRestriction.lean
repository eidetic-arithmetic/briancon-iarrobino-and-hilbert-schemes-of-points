import SheafFrameRestrictionCoherence
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # Unit coherence for restriction and pullback of sheaf frames -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]

local notation "O" => SheafOfModules.unit Y.ringCatSheaf
local notation "O'" => SheafOfModules.unit X.ringCatSheaf
local notation "AdjR" => Scheme.Modules.restrictAdjunction f
local notation "AdjP" => Scheme.Modules.pullbackPushforwardAdjunction f

private theorem restrictUnit_homEquiv :
    (AdjR).homEquiv O O' (Scheme.Modules.restrictUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  rw [Adjunction.homEquiv_unit]
  ext U x
  change (f.appIso (f ⁻¹ᵁ U)).hom (Y.presheaf.map
    (homOfLE (f.image_preimage_le U)).op x) = f.app U x
  have h : Y.presheaf.map (homOfLE (f.image_preimage_le U)).op ≫
      (f.appIso (f ⁻¹ᵁ U)).hom = f.app U :=
    (cancel_mono (f.appIso (f ⁻¹ᵁ U)).inv).mp
      (by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, f.app_appIso_inv U]
        rfl)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x

/-- The canonical unit isomorphism for restriction along an open
immersion agrees with the canonical unit map for pullback. -/
theorem restrictFunctorIsoPullback_unit_hom :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app O ≫
        SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom =
      (Scheme.Modules.restrictUnitIso f).hom := by
  let c : (Scheme.Modules.pullback f).obj O ⟶ O' :=
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  have hc : (AdjP).homEquiv O O' c =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  change ((AdjR).leftAdjointUniq (AdjP)).hom.app O ≫ c = _
  apply ((AdjR).homEquiv O O').injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    restrictUnit_homEquiv]
  exact ((AdjP).homEquiv_unit O O' c).symm.trans hc

/-- The free frame obtained by restriction along an open immersion
agrees with the free frame obtained by sheaf pullback. -/
theorem restrictTrivialization_eq_pullback {M : Y.Modules} {e : ℕ}
    (b : M ≅ SheafOfModules.free (Fin e)) :
    restrictTrivialization f b =
      (Scheme.Modules.restrictFunctorIsoPullback f).app M ≪≫
        (Scheme.Modules.pullback f).mapIso b ≪≫
          SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin e) := by
  let L := Scheme.Modules.restrictFunctor f
  let P := Scheme.Modules.pullback f
  let c := Scheme.Modules.restrictFunctorIsoPullback f
  let u := Scheme.Modules.restrictUnitIso f
  let d := SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  let e' := SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin e)
  have hu : u.inv ≫ c.hom.app O = inv d := by
    apply (cancel_mono d).mp
    rw [Category.assoc, restrictFunctorIsoPullback_unit_hom, Iso.inv_hom_id, IsIso.inv_hom_id]
  have he (j : Fin e) :
      SheafOfModules.ιFree j ≫ e'.inv = inv d ≫ P.map (SheafOfModules.ιFree j) := by
    have hj : P.map (SheafOfModules.ιFree j) ≫ e'.hom = d ≫ SheafOfModules.ιFree j :=
      SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ j
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hj, IsIso.inv_hom_id_assoc]
  apply Iso.ext_inv
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin e))
  intro j
  rw [SheafOfModules.freeCofan_inj, restrictTrivialization_inv_ι]
  let v : O ⟶ M := SheafOfModules.ιFree j ≫ b.inv
  change u.inv ≫ L.map v =
    SheafOfModules.ιFree j ≫ (e'.inv ≫ P.map b.inv) ≫ c.inv.app M
  have hc : L.map v ≫ c.hom.app M = c.hom.app O ≫ P.map v := c.hom.naturality v
  rw [Category.assoc e'.inv (P.map b.inv) (c.inv.app M),
    reassoc_of% (he j), ← P.map_comp_assoc, ← hu, Category.assoc, ← reassoc_of% hc]
  rw [c.hom_inv_id_app, Category.comp_id]

end HilbertQuarter.SmoothJets
