import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Composition of the canonical pullbacks of free sheaves -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.SmoothJets

open Scheme.Modules SheafOfModules

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

local notation "O" S => SheafOfModules.unit (Scheme.ringCatSheaf S)
local notation "F" a => Scheme.Modules.pullback a
local notation "unitPull[" a "]" => pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom a)

local notation "freePull[" a "," I "]" => pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom a) I

/-- Pullback of a free sheaf along a composite uses the same frame as
successive pullback along the factors when the corresponding unit maps compose. -/
theorem pullbackFreeIso_comp_of_unit
    (hunit : (pullbackComp f g).inv.app (O Z) ≫ (F f).map unitPull[g] ≫ unitPull[f] =
      unitPull[(f ≫ g)]) (I : Type) :
    (pullbackComp f g).inv.app (SheafOfModules.free I) ≫
      (F f).map (freePull[g, I]).hom ≫ (freePull[f, I]).hom = (freePull[(f ≫ g), I]).hom := by
  let L := F (f ≫ g)
  let α := (pullbackComp f g).inv
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit L _ _ (isColimitFreeCofan (R := Z.ringCatSheaf) I))
  intro k
  have hf : (F f).map (ιFree k) ≫ (freePull[f, I]).hom = unitPull[f] ≫ ιFree k :=
    pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom k
  have hg : (F g).map (ιFree k) ≫ (freePull[g, I]).hom = unitPull[g] ≫ ιFree k :=
    pullback_map_ιFree_comp_pullbackObjFreeIso_hom g.toRingCatSheafHom k
  have hfg : L.map (ιFree k) ≫ (freePull[(f ≫ g), I]).hom = unitPull[(f ≫ g)] ≫ ιFree k :=
    pullback_map_ιFree_comp_pullbackObjFreeIso_hom (f ≫ g).toRingCatSheafHom k
  change L.map (ιFree k) ≫ (α.app (SheafOfModules.free I) ≫
    (F f).map (freePull[g, I]).hom ≫ (freePull[f, I]).hom) = L.map (ιFree k) ≫ (freePull[(f ≫ g), I]).hom
  rw [hfg, ← Category.assoc, α.naturality, Category.assoc, Functor.comp_map,
    ← (F f).map_comp_assoc, hg, (F f).map_comp_assoc, hf]
  rw [← Category.assoc ((F f).map unitPull[g]), ← Category.assoc (α.app (O Z)),
    hunit]

end HilbertQuarter.SmoothJets
