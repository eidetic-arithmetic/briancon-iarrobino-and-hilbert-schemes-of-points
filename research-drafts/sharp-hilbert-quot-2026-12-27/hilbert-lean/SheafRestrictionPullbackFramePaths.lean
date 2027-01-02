import SheafFramePullbackRestriction
import SheafRestrictionAdjunctionComposition

/-! # A frame on a smaller open in inverse-image notation -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.SmoothJets

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y Z : Scheme.{0}} (i : X ⟶ Y) (j : Y ⟶ Z)
    [IsOpenImmersion i] [IsOpenImmersion j]

/-- Transporting a frame to a smaller open gives the same result when
the two restrictions are written using inverse images. -/
theorem pullTrivialization_as_pullback {M : Z.Modules} {e : ℕ}
    (b : M.restrict j ≅ SheafOfModules.free (Fin e)) :
    ((restrictFunctorIsoPullback (i ≫ j)).app M).symm ≪≫ pullTrivialization i j b =
      ((pullbackComp i j).app M).symm ≪≫
        (pullback i).mapIso (((restrictFunctorIsoPullback j).app M).symm ≪≫ b) ≪≫
          SheafOfModules.pullbackObjFreeIso i.toRingCatSheafHom (Fin e) := by
  let F := pullback i
  let r := restrictFunctorIsoPullback (i ≫ j)
  let t := restrictFunctorIsoPullback i
  let u := restrictFunctorIsoPullback j
  let C := restrictFunctorComp i j
  let D := pullbackComp i j
  have h := congrArg (fun k : restrictFunctor (i ≫ j) ⟶ pullback j ⋙ pullback i => k.app M)
    (restrictFunctorIsoPullback_comp_hom i j)
  change r.hom.app M ≫ D.inv.app M =
    C.hom.app M ≫ (restrictFunctor i).map (u.hom.app M) ≫ t.hom.app ((pullback j).obj M) at h
  have ht : (restrictFunctor i).map (u.hom.app M) ≫ t.hom.app ((pullback j).obj M) =
      t.hom.app (M.restrict j) ≫ F.map (u.hom.app M) := t.hom.naturality (u.hom.app M)
  rw [ht] at h
  have hpath : r.inv.app M ≫ C.hom.app M ≫ t.hom.app (M.restrict j) =
      D.inv.app M ≫ F.map (u.inv.app M) := by
    apply (cancel_epi (r.hom.app M)).mp
    apply (cancel_mono (F.map (u.hom.app M))).mp
    calc
      _ = C.hom.app M ≫ t.hom.app (M.restrict j) ≫ F.map (u.hom.app M) := by
        simp only [Category.assoc, r.hom_inv_id_app_assoc]
      _ = r.hom.app M ≫ D.inv.app M := h.symm
      _ = _ := by
        simp only [Category.assoc, ← F.map_comp, u.inv_hom_id_app, F.map_id]
        rw [← Category.assoc (r.hom.app M)]
        exact (Category.comp_id _).symm
  apply Iso.ext
  unfold pullTrivialization
  rw [restrictTrivialization_eq_pullback]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  let e' := SheafOfModules.pullbackObjFreeIso i.toRingCatSheafHom (Fin e)
  simpa only [Category.assoc, Iso.app_inv] using (congrArg (fun m => m ≫ F.map b.hom ≫ e'.hom) hpath)

end HilbertQuarter.SmoothJets
