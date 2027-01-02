import AffineSheafFrameRestriction
import AffineTildePullback
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # Pulling back affine sheaf frame transitions -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module

namespace HilbertQuarter.SmoothJets
open AffineSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {S T : Type} [CommRing S] [CommRing T] {e : ℕ}
    (f : CommRingCat.of S ⟶ CommRingCat.of T)

local notation "RS" => CommRingCat.of S
local notation "RT" => CommRingCat.of T
local notation "i" => Spec.map f
local notation "P" => Scheme.Modules.pullback i
local notation "G" => Scheme.Modules.pushforward i
local notation "L" => moduleSpecΓFunctor (R := RS)
local notation "L'" => moduleSpecΓFunctor (R := RT)
local notation "D" => ModuleCat.restrictScalars f.hom
local notation "Adj" => Scheme.Modules.pullbackPushforwardAdjunction i
local notation "η" => CategoryTheory.Adjunction.unit Adj
local notation "α" => moduleSectionsPushforward f
local notation "O" => SheafOfModules.unit (Scheme.ringCatSheaf (Spec RS))
local notation "O'" => SheafOfModules.unit (Scheme.ringCatSheaf (Spec RT))

private def pullbackAffineSectionHom (M : (Spec RS).Modules) :
    (L).obj M ⟶ (D).obj ((L').obj ((P).obj M)) :=
  (L).map ((η).app M) ≫ (α).hom.app ((P).obj M)

/-- The pullback map on global sections is semilinear for the affine
coordinate map. -/
def pullbackAffineSections (M : (Spec RS).Modules) :
    (L).obj M →ₛₗ[f.hom] (L').obj ((P).obj M) where
  toFun := pullbackAffineSectionHom f M
  map_add' := map_add _
  map_smul' := (pullbackAffineSectionHom f M).hom.map_smul

theorem pullbackAffineSections_natural {M N : (Spec RS).Modules} (u : M ⟶ N) (x : (L).obj M) :
    pullbackAffineSections f N ((L).map u x) =
      (L').map ((P).map u) (pullbackAffineSections f M x) := by
  have h : (L).map u ≫ pullbackAffineSectionHom f N =
      pullbackAffineSectionHom f M ≫ (D).map ((L').map ((P).map u)) := by
    unfold pullbackAffineSectionHom
    have hη : u ≫ (η).app N = (η).app M ≫ (G).map ((P).map u) := (η).naturality u
    have hα : (L).map ((G).map ((P).map u)) ≫ (α).hom.app ((P).obj N) =
        (α).hom.app ((P).obj M) ≫ (D).map ((L').map ((P).map u)) := (α).hom.naturality ((P).map u)
    rw [← (L).map_comp_assoc, hη, (L).map_comp_assoc, hα, Category.assoc]
  exact ConcreteCategory.congr_hom h x

private def pullbackUnitToUnit : (P).obj O ⟶ O' :=
  SheafOfModules.pullbackObjUnitToUnit (i).toRingCatSheafHom

private instance : IsIso (pullbackUnitToUnit f) :=
  inferInstanceAs (IsIso (SheafOfModules.pullbackObjUnitToUnit (i).toRingCatSheafHom))

private theorem pullbackAffineSections_unit_one :
    (L').map (pullbackUnitToUnit f) (pullbackAffineSections f O (1 : Γ(Spec RS, ⊤))) =
      (1 : Γ(Spec RT, ⊤)) := by
  let c := pullbackUnitToUnit f
  let a := SheafOfModules.unitToPushforwardObjUnit (i).toRingCatSheafHom
  have hc : (η).app O ≫ (G).map c = a := by
    calc
      _ = (Adj).homEquiv O O' c := ((Adj).homEquiv_unit O O' c).symm
      _ = a := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hα : (L).map ((G).map c) ≫ (α).hom.app O' =
      (α).hom.app ((P).obj O) ≫ (D).map ((L').map c) := (α).hom.naturality c
  change (pullbackAffineSectionHom f O ≫ (D).map ((L').map c)) (1 : Γ(Spec RS, ⊤)) = _
  rw [pullbackAffineSectionHom, Category.assoc, ← hα, ← (L).map_comp_assoc, hc]
  change ((α).hom.app O') ((i).appTop (1 : Γ(Spec RS, ⊤))) = (1 : Γ(Spec RT, ⊤))
  rw [map_one]
  change (Spec RT).presheaf.map (eqToHom (by simp : (⊤ : (Spec RT).Opens) = i ⁻¹ᵁ ⊤)).op 1 = 1
  exact map_one _

/-- The pulled-back frame is the original isomorphism followed by the
canonical identification of the pulled-back free sheaf. -/
def pullbackTrivialization {M : (Spec RS).Modules} (b : M ≅ SheafOfModules.free (Fin e)) :
    (P).obj M ≅ SheafOfModules.free (Fin e) :=
  (P).mapIso b ≪≫ SheafOfModules.pullbackObjFreeIso (i).toRingCatSheafHom (Fin e)

private theorem sectionsFrame_generator {R : Type} [CommRing R] {M : (Spec (CommRingCat.of R)).Modules}
    (b : M ≅ SheafOfModules.free (Fin e)) (j : Fin e) :
    sectionsFrame b j = moduleSpecΓFunctor.map (SheafOfModules.ιFree j ≫ b.inv)
      (1 : Γ(Spec (CommRingCat.of R), ⊤)) := by
  unfold sectionsFrame
  rw [Basis.map_apply, freeSectionsBasis_apply, Functor.map_comp]
  rfl

private theorem pullbackTrivialization_inv_ι {M : (Spec RS).Modules}
    (b : M ≅ SheafOfModules.free (Fin e)) (j : Fin e) :
    SheafOfModules.ιFree j ≫ (pullbackTrivialization f b).inv =
      inv (pullbackUnitToUnit f) ≫ (P).map (SheafOfModules.ιFree j ≫ b.inv) := by
  let E := SheafOfModules.pullbackObjFreeIso (i).toRingCatSheafHom (Fin e)
  let c := pullbackUnitToUnit f
  have he : (P).map (SheafOfModules.ιFree j) ≫ E.hom = c ≫ SheafOfModules.ιFree j :=
    SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ j
  have h : SheafOfModules.ιFree j ≫ E.inv = inv c ≫ (P).map (SheafOfModules.ιFree j) := by
    apply (cancel_mono E.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, he, IsIso.inv_hom_id_assoc]
  change SheafOfModules.ιFree j ≫ E.inv ≫ (P).map b.inv =
    inv c ≫ (P).map (SheafOfModules.ιFree j ≫ b.inv)
  rw [← Category.assoc, h, Category.assoc, Functor.map_comp]

/-- Pulling back the sections of a free frame gives the sections of the
pulled-back sheaf frame. -/
theorem sectionsFrame_pullback {M : (Spec RS).Modules}
    (b : M ≅ SheafOfModules.free (Fin e)) (j : Fin e) :
    pullbackAffineSections f M (sectionsFrame b j) =
      sectionsFrame (pullbackTrivialization f b) j := by
  rw [sectionsFrame_generator, sectionsFrame_generator, pullbackAffineSections_natural,
    pullbackTrivialization_inv_ι, Functor.map_comp]
  let E := (L').mapIso (asIso (pullbackUnitToUnit f))
  have h : pullbackAffineSections f O (1 : Γ(Spec RS, ⊤)) =
      E.inv (1 : Γ(Spec RT, ⊤)) := by
    apply E.toLinearEquiv.injective
    exact (pullbackAffineSections_unit_one f).trans (Iso.inv_hom_id_apply E _).symm
  rw [h]
  rfl

/-- Along an arbitrary morphism of affine schemes, the pulled-back frames
have transition matrix given by applying the coordinate map entrywise. -/
theorem sheafFrameTransition_pullback {M : (Spec RS).Modules}
    (b c : M ≅ SheafOfModules.free (Fin e)) :
    Units.map f.hom.mapMatrix.toMonoidHom (sheafFrameTransition b c) =
      sheafFrameTransition (pullbackTrivialization f b) (pullbackTrivialization f c) :=
  basisFrameTransition_semilinear f.hom (pullbackAffineSections f M) (sectionsFrame b) (sectionsFrame c)
    (sectionsFrame _) (sectionsFrame _) (sectionsFrame_pullback f b) (sectionsFrame_pullback f c)

end HilbertQuarter.SmoothJets
