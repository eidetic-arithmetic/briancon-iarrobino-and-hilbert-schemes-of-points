import AffinePushforwardSquareSections
import AffinePushforwardAdjunctionSections

/-! # Computing the affine base-change mate on section generators -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace HilbertQuarter.RelativeQuotRestriction

open AffineSheaves

set_option backward.isDefEq.respectTransparency false

private theorem affinePushforwardSectionMap_square
    {A B C D : CommRingCat.{0}}
    (f : A ⟶ B) (g : A ⟶ C) (i : B ⟶ D) (j : C ⟶ D)
    (w : Spec.map i ≫ Spec.map f = Spec.map j ≫ Spec.map g)
    {M : ModuleCat.{0} A} {N : (Spec D).Modules}
    (q : tilde M ⟶ (Scheme.Modules.pushforward (Spec.map f)).obj
      ((Scheme.Modules.pushforward (Spec.map i)).obj N)) (x : M) :
    (show (moduleSpecΓFunctor (R := D)).obj N from
      (moduleSectionsPushforward i).hom.app N (affinePushforwardSectionMap f q x)) =
    (show (moduleSpecΓFunctor (R := D)).obj N from
      (moduleSectionsPushforward j).hom.app N
        (affinePushforwardSectionMap g (q ≫ (modulePushforwardSquareComparison w).app N) x)) := by
  unfold affinePushforwardSectionMap
  rw [Adjunction.homEquiv_naturality_right]
  exact affinePushforwardSquareComparison_sections f g i j w N
    ((tilde.adjunction (R := A)).homEquiv _ _ q x)

private theorem affinePushforwardSectionMap_precomp_tilde
    {R S : CommRingCat.{0}} (f : R ⟶ S)
    {M M' : ModuleCat.{0} R} {N : (Spec S).Modules}
    (u : M ⟶ M') (q : tilde M' ⟶ (Scheme.Modules.pushforward (Spec.map f)).obj N) :
    affinePushforwardSectionMap f ((tilde.functor R).map u ≫ q) =
      u ≫ affinePushforwardSectionMap f q := by
  unfold affinePushforwardSectionMap
  rw [Adjunction.homEquiv_naturality_left, Category.assoc]

section AffineSquare

variable {A B C D : CommRingCat.{0}}
    (f : A ⟶ B) (g : A ⟶ C) (i : B ⟶ D) (j : C ⟶ D)
    (w : Spec.map i ≫ Spec.map f = Spec.map j ≫ Spec.map g) (M : ModuleCat.{0} B)

private abbrev restrictedModule {R S : CommRingCat.{0}} (f : R ⟶ S)
    (M : ModuleCat.{0} S) : ModuleCat.{0} R := (ModuleCat.restrictScalars f.hom).obj M

private abbrev extendedModule {S W : CommRingCat.{0}} (i : S ⟶ W)
    (M : ModuleCat.{0} S) : ModuleCat.{0} W := (ModuleCat.extendScalars i.hom).obj M

local notation "P₀" => restrictedModule f M
local notation "Q₀" => extendedModule i M
local notation "GG" => Scheme.Modules.pullback (Spec.map g)
local notation "PJ" => Scheme.Modules.pushforward (Spec.map j)
local notation "GAdj" => Scheme.Modules.pullbackPushforwardAdjunction (Spec.map g)
local notation "IAdj" => Scheme.Modules.pullbackPushforwardAdjunction (Spec.map i)
local notation "TC" => tilde.functor C
local notation "RD" => D

/-- When a scalar comparison takes each extension generator to the corresponding
generator on the other side of an affine square, the canonical mate has that
comparison on sections. -/
theorem affinePushforwardMate_section
    (c : (ModuleCat.extendScalars g.hom).obj P₀ ⟶ (ModuleCat.restrictScalars j.hom).obj Q₀)
    (hc : ∀ x : P₀, c ((1 : C) ⊗ₜ[A, g.hom] x) =
      (show (ModuleCat.restrictScalars j.hom).obj Q₀ from
        (1 : D) ⊗ₜ[B, i.hom] (show M from x))) (x : P₀) :
    let P := P₀
    let Q := Q₀
    let N : (Spec D).Modules := tilde Q
    let q := (tildeRestrictScalarsIso f M).hom
    let u : (Scheme.Modules.pullback (Spec.map i)).obj (tilde M) ⟶ N :=
      (tildePullback i).hom.app M
    let p := (tildePullback g).hom.app P ≫ (TC).map c ≫ (tildeRestrictScalarsIso j Q).hom
    affinePushforwardSectionMap g ((GAdj).homEquiv _ _
      ((GG).map q ≫ modulePushforwardBaseChangeMate w (tilde M) ≫ (PJ).map u)) x =
    affinePushforwardSectionMap g ((GAdj).homEquiv _ _ p) x := by
  intro P Q N q u p
  let δ := (moduleSectionsPushforward (j)).hom.app N
  apply (ConcreteCategory.bijective_of_isIso δ).injective
  rw [modulePushforwardBaseChangeMate_comp w q u]
  let q' := q ≫ (Scheme.Modules.pushforward (Spec.map f)).map ((IAdj).homEquiv _ _ u)
  refine (affinePushforwardSectionMap_square (f) (g) (i) (j) w q' x).symm.trans ?_
  dsimp only [q']
  rw [affinePushforwardSectionMap_comp, affinePushforwardSectionMap_tildeRestrictScalarsIso]
  rw [show p = (tildePullback (g)).hom.app P ≫
      ((TC).map c ≫ (tildeRestrictScalarsIso (j) Q).hom) from rfl]
  rw [affinePushforwardSectionMap_tildePullback]
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change _ = affinePushforwardSectionMap (j) ((TC).map c ≫
      (tildeRestrictScalarsIso (j) Q).hom) ((1 : C) ⊗ₜ[A, g.hom] x)
  rw [affinePushforwardSectionMap_precomp_tilde, affinePushforwardSectionMap_tildeRestrictScalarsIso]
  simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply,
    hc]
  change affinePushforwardSectionMap (i) ((IAdj).homEquiv _ _ u) (show M from x) = _
  have hx := affinePushforwardSectionMap_tildePullback (i) (M := M) (N := N) (𝟙 N)
  change affinePushforwardSectionMap (i) ((IAdj).homEquiv _ _ (u ≫ 𝟙 N)) = _ at hx
  rw [Category.comp_id u] at hx
  rw [hx, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change (tilde.adjunction (R := RD)).homEquiv Q ((tilde.functor RD).obj Q) (𝟙 _) _ = _
  rw [Adjunction.homEquiv_id]
  rfl

end AffineSquare

end HilbertQuarter.RelativeQuotRestriction
