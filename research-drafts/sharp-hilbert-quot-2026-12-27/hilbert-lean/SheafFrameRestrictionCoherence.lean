import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Coherence of restriction of sheaf frames -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.SmoothJets

open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1024

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [IsOpenImmersion f] [IsOpenImmersion g]

private theorem restrictUnitIso_comp_hom :
    (restrictFunctorComp f g).hom.app (SheafOfModules.unit Z.ringCatSheaf) ≫
      (restrictFunctor f).map (restrictUnitIso g).hom ≫ (restrictUnitIso f).hom =
    (restrictUnitIso (f ≫ g)).hom := by
  ext U a
  change (f.appIso U).hom ((g.appIso (f ''ᵁ U)).hom
    (Z.presheaf.map (eqToHom (by simp)).op a)) = ((f ≫ g).appIso U).hom a
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg Iso.hom (Scheme.Hom.comp_appIso f g U))).symm a

private theorem restrictUnitIso_comp :
    (restrictFunctorComp f g).app (SheafOfModules.unit Z.ringCatSheaf) ≪≫
      (restrictFunctor f).mapIso (restrictUnitIso g) ≪≫ restrictUnitIso f =
    restrictUnitIso (f ≫ g) :=
  Iso.ext (restrictUnitIso_comp_hom f g)

/-- Restriction of a trivialization of a sheaf of modules. -/
def restrictTrivialization {M : Y.Modules} {e : ℕ}
    (b : M ≅ SheafOfModules.free (Fin e)) :
    M.restrict f ≅ SheafOfModules.free (Fin e) :=
  let F := restrictFunctor f
  let _ : PreservesColimitsOfShape (Discrete (Fin e)) F :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete (Fin e)) (restrictFunctor f))
  F.mapIso b ≪≫ (SheafOfModules.mapFreeIso F (Fin e) (restrictUnitIso f).symm).symm

theorem restrictTrivialization_inv_ι {M : Y.Modules} {e : ℕ}
    (b : M ≅ SheafOfModules.free (Fin e)) (j : Fin e) :
    SheafOfModules.ιFree j ≫ (restrictTrivialization f b).inv =
      (restrictUnitIso f).inv ≫ (restrictFunctor f).map (SheafOfModules.ιFree j ≫ b.inv) := by
  unfold restrictTrivialization
  dsimp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]
  rw [← Category.assoc, SheafOfModules.ιFree_mapFreeIso_hom, Functor.map_comp,
    Category.assoc, Iso.symm_hom]

/-- Restricting a trivialization along a composite agrees with successive
restriction, using the canonical comparison for the restricted sheaf. -/
theorem restrictTrivialization_comp {M : Z.Modules} {e : ℕ}
    (b : M ≅ SheafOfModules.free (Fin e)) :
    restrictTrivialization (f ≫ g) b = (restrictFunctorComp f g).app M ≪≫
      restrictTrivialization f (restrictTrivialization g b) := by
  let C := restrictFunctorComp f g
  let U := SheafOfModules.unit Z.ringCatSheaf
  have hu : (restrictUnitIso (f ≫ g)).inv ≫ C.hom.app U =
      (restrictUnitIso f).inv ≫ (restrictFunctor f).map (restrictUnitIso g).inv := by
    have h := congrArg Iso.inv (restrictUnitIso_comp f g)
    change ((restrictUnitIso f).inv ≫ (restrictFunctor f).map (restrictUnitIso g).inv) ≫
      C.inv.app U = (restrictUnitIso (f ≫ g)).inv at h
    rw [← h, Category.assoc, C.inv_hom_id_app]
    exact Category.comp_id _
  apply Iso.ext_inv
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin e))
  intro j
  rw [SheafOfModules.freeCofan_inj, restrictTrivialization_inv_ι]
  simp only [Iso.trans_inv, ← Category.assoc]
  rw [restrictTrivialization_inv_ι f, restrictTrivialization_inv_ι g]
  let u : U ⟶ M := SheafOfModules.ιFree j ≫ b.inv
  change (restrictUnitIso (f ≫ g)).inv ≫ (restrictFunctor (f ≫ g)).map u =
    ((restrictUnitIso f).inv ≫ (restrictFunctor f).map
      ((restrictUnitIso g).inv ≫ (restrictFunctor g).map u)) ≫ C.inv.app M
  symm
  calc
    _ = ((restrictUnitIso f).inv ≫ (restrictFunctor f).map (restrictUnitIso g).inv) ≫
        ((restrictFunctor g ⋙ restrictFunctor f).map u ≫ C.inv.app M) := by
      rw [Functor.map_comp]
      simp only [Category.assoc, Functor.comp_map]
    _ = _ := by
      rw [C.inv.naturality u, ← Category.assoc, ← hu]
      simp only [Category.assoc, C.hom_inv_id_app_assoc]

end HilbertQuarter.SmoothJets

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.SmoothJets

open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1024

variable {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
  [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]

private theorem restrictFunctor_map_app {M N : Y.Modules} (u : M ⟶ N) (V : X.Opens) :
    ((restrictFunctor f).map u).app V = u.app (f ''ᵁ V) := rfl

/-- The canonical identifications of successive sheaf restrictions are associative. -/
theorem restrictFunctorComp_assoc (M : W.Modules) :
    (restrictFunctorComp (f ≫ g) h).app M ≪≫
      (restrictFunctorComp f g).app (M.restrict h) =
    (restrictFunctorCongr (Category.assoc f g h)).app M ≪≫
      (restrictFunctorComp f (g ≫ h)).app M ≪≫
      (restrictFunctor f).mapIso ((restrictFunctorComp g h).app M) := by
  apply Iso.ext
  ext U a
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Hom.comp_app,
    restrictFunctor_map_app, restrictFunctorComp_hom_app_app, restrictFunctorCongr_hom_app_app,
    restrict_map, ← Functor.map_comp]
  rfl

end HilbertQuarter.SmoothJets

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.SmoothJets

open Scheme.Modules
set_option backward.isDefEq.respectTransparency false

variable {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
  [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]

private theorem restrictTrivialization_precomp {M N : Y.Modules} {e : ℕ}
    (E : M ≅ N) (b : N ≅ SheafOfModules.free (Fin e)) :
    restrictTrivialization f (E ≪≫ b) =
      (restrictFunctor f).mapIso E ≪≫ restrictTrivialization f b := by
  apply Iso.ext
  simp only [restrictTrivialization, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]

/-- Pull a frame on an ambient open to a specified smaller open. -/
def pullTrivialization (j : Y ⟶ Z) [IsOpenImmersion j] {M : Z.Modules} {e : ℕ}
    (b : M.restrict j ≅ SheafOfModules.free (Fin e)) :
    M.restrict (f ≫ j) ≅ SheafOfModules.free (Fin e) :=
  (restrictFunctorComp f j).app M ≪≫ restrictTrivialization f b

theorem pullTrivialization_comp {M : W.Modules} {e : ℕ}
    (b : M.restrict h ≅ SheafOfModules.free (Fin e)) :
    pullTrivialization (f ≫ g) h b = (restrictFunctorCongr (Category.assoc f g h)).app M ≪≫
      pullTrivialization f (g ≫ h) (pullTrivialization g h b) := by
  simp only [pullTrivialization, restrictTrivialization_comp, restrictTrivialization_precomp]
  rw [← Iso.trans_assoc, restrictFunctorComp_assoc]
  simp only [Iso.trans_assoc]

private theorem restrictFunctorCongr_refl_app (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules) :
    (restrictFunctorCongr (rfl : j = j)).app M = Iso.refl (M.restrict j) := by
  apply Iso.ext
  ext U a
  simp only [Iso.app_hom, restrictFunctorCongr_hom_app_app, Iso.refl_hom,
    Hom.id_app, eqToHom_refl, CategoryTheory.op_id, ConcreteCategory.id_apply]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (M.presheaf.map_id (.op (j ''ᵁ U)))) a

/-- Restrict a frame across an ambient commuting triangle, keeping the specified
map to the common ambient as the index of the restricted sheaf. -/
def pullTrivializationOn (k : Y ⟶ Z) (j : X ⟶ Z) [IsOpenImmersion k] [IsOpenImmersion j]
    (e : j = f ≫ k) {M : Z.Modules} {d : ℕ}
    (b : M.restrict k ≅ SheafOfModules.free (Fin d)) :
    M.restrict j ≅ SheafOfModules.free (Fin d) :=
  (restrictFunctorCongr e).app M ≪≫ pullTrivialization f k b

theorem pullTrivializationOn_comp (j : X ⟶ W) (k : Y ⟶ W)
    [IsOpenImmersion j] [IsOpenImmersion k] (e : j = f ≫ k) (e' : k = g ≫ h)
    {M : W.Modules} {d : ℕ} (b : M.restrict h ≅ SheafOfModules.free (Fin d)) :
    pullTrivializationOn f k j e (pullTrivializationOn g h k e' b) =
      pullTrivializationOn (f ≫ g) h j
        (e.trans ((congrArg (f ≫ ·) e').trans (Category.assoc f g h).symm)) b := by
  subst k
  subst j
  simp only [pullTrivializationOn, restrictFunctorCongr_refl_app, Iso.refl_trans]
  simpa only [restrictFunctorCongr_refl_app, Iso.refl_trans] using
    (pullTrivialization_comp f g h b).symm

@[simp] theorem pullTrivializationOn_rfl (k : Y ⟶ Z) [IsOpenImmersion k]
    {M : Z.Modules} {d : ℕ} (b : M.restrict k ≅ SheafOfModules.free (Fin d)) :
    pullTrivializationOn f k (f ≫ k) rfl b = pullTrivialization f k b := by
  rw [pullTrivializationOn, restrictFunctorCongr_refl_app, Iso.refl_trans]

theorem restrictFunctorCongr_eqToIso {j k : X ⟶ Y} [IsOpenImmersion j]
    [IsOpenImmersion k] (e : j = k) (M : Y.Modules) :
    (restrictFunctorCongr e).app M = eqToIso (show M.restrict j = M.restrict k by subst k; rfl) := by
  subst k
  exact restrictFunctorCongr_refl_app j M

theorem pullTrivializationOn_congr {l l' : X ⟶ Y} [IsOpenImmersion l] [IsOpenImmersion l']
    (hll : l = l') (k : Y ⟶ Z) (j : X ⟶ Z) [IsOpenImmersion k] [IsOpenImmersion j]
    (he : j = l ≫ k) (he' : j = l' ≫ k) {M : Z.Modules} {d : ℕ}
    (b : M.restrict k ≅ SheafOfModules.free (Fin d)) :
    pullTrivializationOn l k j he b = pullTrivializationOn l' k j he' b := by
  subst l'
  rfl

end HilbertQuarter.SmoothJets
