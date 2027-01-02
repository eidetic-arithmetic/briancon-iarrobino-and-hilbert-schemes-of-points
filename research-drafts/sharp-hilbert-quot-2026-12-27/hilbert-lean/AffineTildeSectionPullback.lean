import AffineTildeAdjunction

/-! # The affine tilde pullback on section generators -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HilbertQuarter.AffineSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R S : CommRingCat.{0}} (f : R ⟶ S)

local notation "P" => Scheme.Modules.pullback (Spec.map f)
local notation "G" => Scheme.Modules.pushforward (Spec.map f)
local notation "L" => moduleSpecΓFunctor (R := R)
local notation "L'" => moduleSpecΓFunctor (R := S)
local notation "D" => ModuleCat.restrictScalars f.hom
local notation "Adj" => Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
local notation "η" => CategoryTheory.Adjunction.unit Adj
local notation "α" => moduleSectionsPushforward f

/-- Under the affine pullback comparison, the pulled-back section of
a module element corresponds to its extension of scalars. -/
theorem tildePullback_sections_one_tmul (M : ModuleCat.{0} R) (x : M) :
    let := f.hom.toAlgebra
    let N := (ModuleCat.extendScalars f.hom).obj M
    (L').map ((tildePullback f).hom.app M)
      (((L).map ((η).app (tilde M)) ≫ (α).hom.app ((P).obj (tilde M))) ((tilde.isoTop M).hom x)) =
      (tilde.isoTop N).hom ((1 : S) ⊗ₜ[R] x) := by
  intro _ N
  let c : (P).obj (tilde M) ⟶ tilde N := (tildePullback f).hom.app M
  let t : M ⟶ (L).obj (tilde M) := (tilde.toTildeΓNatIso (R := R)).hom.app M
  let t' : N ⟶ (L').obj (tilde N) := (tilde.toTildeΓNatIso (R := S)).hom.app N
  have h := tildePullback_homEquiv f (𝟙 (tilde N))
  simp only [Adjunction.homEquiv_unit] at h
  change t ≫ (L).map ((η).app (tilde M) ≫ (G).map c) ≫ (α).hom.app (tilde N) =
    (ModuleCat.extendRestrictScalarsAdj f.hom).unit.app M ≫ (D).map t' at h
  have hα : (L).map ((G).map c) ≫ (α).hom.app (tilde N) =
      (α).hom.app ((P).obj (tilde M)) ≫ (D).map ((L').map c) := (α).hom.naturality c
  rw [(L).map_comp, Category.assoc, hα] at h
  have hv := ConcreteCategory.congr_hom h x
  simp only [ModuleCat.comp_apply] at hv
  exact hv

end HilbertQuarter.AffineSheaves
