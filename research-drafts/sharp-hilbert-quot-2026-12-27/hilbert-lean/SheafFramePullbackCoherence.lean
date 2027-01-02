import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import RelativeQuotPushforwardSquare

/-! # Composition of the canonical pullbacks of free sheaves -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.SmoothJets

open Scheme.Modules SheafOfModules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

local notation "O" S => SheafOfModules.unit (Scheme.ringCatSheaf S)
local notation "F" a => Scheme.Modules.pullback a
local notation "P" a => Scheme.Modules.pushforward a
local notation "Adj" a => Scheme.Modules.pullbackPushforwardAdjunction a
local notation "unitPull[" a "]" => pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom a)
local notation "unitPush[" a "]" => unitToPushforwardObjUnit (Scheme.Hom.toRingCatSheafHom a)

private theorem unitPush_comp :
    (unitPush[g] ≫ (P g).map unitPush[f]) ≫
      (pushforwardComp f g).hom.app (O X) = unitPush[(f ≫ g)] := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem unitPull_comp_adjoint :
    ((Adj g).comp (Adj f)).homEquiv _ _ ((F f).map unitPull[g] ≫ unitPull[f]) =
      unitPush[g] ≫ (P g).map unitPush[f] := by
  have hf : (Adj f).homEquiv _ _ unitPull[f] = unitPush[f] :=
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit f.toRingCatSheafHom
  have hg : (Adj g).homEquiv _ _ unitPull[g] = unitPush[g] :=
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit g.toRingCatSheafHom
  rw [Adjunction.comp_homEquiv]
  change (Adj g).homEquiv _ _ ((Adj f).homEquiv _ _ ((F f).map unitPull[g] ≫ unitPull[f])) = _
  rw [(Adj f).homEquiv_naturality_left, (Adj g).homEquiv_naturality_right, hf, hg]

private theorem homEquiv_conjugate {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) {M : C} {N : D} (z : L₁.obj M ⟶ N) :
    b.homEquiv _ _ (α.app M ≫ z) =
      a.homEquiv _ _ z ≫ (conjugateEquiv a b α).app N := by
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [← Category.assoc, ← unit_conjugateEquiv a b α, Category.assoc,
    ← (conjugateEquiv a b α).naturality]

private theorem eq_of_adjoint_composition {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂) {M : C} {N : D}
    (z : L₁.obj M ⟶ N) (w : L₂.obj M ⟶ N)
    {u : M ⟶ R₁.obj N} {v : M ⟶ R₂.obj N}
    (hα : conjugateEquiv a b α = β) (hz : a.homEquiv M N z = u)
    (hw : b.homEquiv M N w = v) (hv : u ≫ β.app N = v) : α.app M ≫ z = w := by
  apply (b.homEquiv M N).injective
  rw [homEquiv_conjugate a b α, hα, hz, hv, hw]

/-- The maps from the pulled-back structure sheaf to the structure sheaf
compose using the canonical comparison of pullbacks. -/
theorem pullbackUnitToUnit_comp :
    let L₁ : Z.Modules ⥤ X.Modules := (F g) ⋙ (F f)
    let L₂ : Z.Modules ⥤ X.Modules := F (f ≫ g)
    let R₁ : X.Modules ⥤ Z.Modules := (P f) ⋙ (P g)
    let R₂ : X.Modules ⥤ Z.Modules := P (f ≫ g)
    let _a : L₁ ⊣ R₁ := (Adj g).comp (Adj f)
    let _b : L₂ ⊣ R₂ := Adj (f ≫ g)
    let α : L₂ ⟶ L₁ := (pullbackComp f g).inv
    let _β : R₁ ⟶ R₂ := (pushforwardComp f g).hom
    let z : L₁.obj (O Z) ⟶ (O X) := (F f).map unitPull[g] ≫ unitPull[f]
    let w : L₂.obj (O Z) ⟶ (O X) := unitPull[(f ≫ g)]
    let _u : (O Z) ⟶ R₁.obj (O X) := unitPush[g] ≫ (P g).map unitPush[f]
    let _v : (O Z) ⟶ R₂.obj (O X) := unitPush[(f ≫ g)]
    α.app (O Z) ≫ z = w := by
  intro L₁ L₂ R₁ R₂ a b α β z w u v
  have hα : conjugateEquiv a b α = β :=
    Scheme.Modules.conjugateEquiv_pullbackComp_inv f g
  have hz : a.homEquiv (O Z) (O X) z = u :=
    unitPull_comp_adjoint f g
  have hw : b.homEquiv (O Z) (O X) w = v :=
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit (f ≫ g).toRingCatSheafHom
  have hv : u ≫ β.app (O X) = v :=
    unitPush_comp f g
  exact @eq_of_adjoint_composition Z.Modules X.Modules _ _ L₁ L₂ R₁ R₂
    a b α β (O Z) (O X) z w u v hα hz hw hv

local notation "freePull[" a "," I "]" => pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom a) I

/-- Pullback of a free sheaf along a composite uses the same frame as
successive pullback along the factors. -/
theorem pullbackFreeIso_comp (I : Type) :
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
    pullbackUnitToUnit_comp]

end HilbertQuarter.SmoothJets
