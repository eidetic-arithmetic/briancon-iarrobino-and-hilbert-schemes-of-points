import RelativeQuotAnnihilatorRestriction
import RelativeQuotFiniteSupportDescent

/-! # Finiteness of the annihilator support is local on the test base -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

universe u

private theorem comap_iso_eq_ker {S Y : Scheme.{u}} (e : S ≅ Y) (I : Y.IdealSheafData) :
    I.comap e.hom = (I.subschemeι ≫ e.inv).ker := by
  let s := pullback.snd e.hom I.subschemeι
  unfold Scheme.IdealSheafData.comap
  rw [← Scheme.Hom.ker_comp_of_isIso (inv s)]
  congr 1
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.assoc,
    e.inv_hom_id, Category.comp_id]

/-- Finiteness over the base of the canonical annihilator support can
be checked on the inverse images of the opens of a base cover. -/
theorem finite_annihilator_of_baseCover {X T : Scheme.{u}} (f : X ⟶ T)
    {I : Type u} (U : I → T.Opens) (hcover : IsOpenCover U)
    (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ V : X.affineOpens, Module.Finite Γ(X, V) Γ(M, V))
    (hN : ∀ i (V : (f ⁻¹ᵁ U i : X.Opens).toScheme.affineOpens),
      Module.Finite Γ((f ⁻¹ᵁ U i : X.Opens).toScheme, V) Γ(M.restrict (f ⁻¹ᵁ U i).ι, V))
    (hfin : ∀ i, IsFinite ((annihilatorIdealSheaf
      (M.restrict (f ⁻¹ᵁ U i).ι) (hN i)).subschemeι ≫ f ∣_ U i)) :
    IsFinite ((annihilatorIdealSheaf M hM).subschemeι ≫ f) := by
  let J := annihilatorIdealSheaf M hM
  let c := T.openCoverOfIsOpenCover U hcover
  let A (i : I) := annihilatorIdealSheaf (M.restrict (f ⁻¹ᵁ U i).ι) (hN i)
  let e (i : I) := pullbackRestrictIsoRestrict f (U i)
  let k (i : c.I₀) : (A i).subscheme ⟶ pullback f (c.f i) := (A i).subschemeι ≫ (e i).inv
  refine finite_subscheme_of_openCover J f c (fun i => (A i).subscheme) k ?_ ?_
  · intro i
    change J.comap (pullback.fst f (U i).ι) = ((A i).subschemeι ≫ (e i).inv).ker
    rw [← pullbackRestrictIsoRestrict_hom_ι, Scheme.IdealSheafData.comap_comp,
      annihilatorIdealSheaf_comap_openImmersion _ M hM (hN i)]
    exact comap_iso_eq_ker (e i) (A i)
  · intro i
    change IsFinite (((A i).subschemeι ≫ (e i).inv) ≫ pullback.snd f (U i).ι)
    rw [Category.assoc]
    exact hfin i

end HilbertQuarter.RelativeQuotRestriction
