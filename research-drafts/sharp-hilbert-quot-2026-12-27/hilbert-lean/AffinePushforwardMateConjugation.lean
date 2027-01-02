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

private theorem affinePushforwardSectionMap_injective
    {R S : CommRingCat.{0}} (f : R ⟶ S) (M : ModuleCat.{0} R) (N : (Spec S).Modules) :
    Function.Injective (affinePushforwardSectionMap f (M := M) (N := N)) := by
  intro p q h
  apply ((tilde.adjunction (R := R)).homEquiv M _).injective
  exact (cancel_mono ((moduleSectionsPushforward f).hom.app N)).mp h

private theorem affinePushforward_hom_ext
    {R S T : CommRingCat.{0}} (f : R ⟶ S) (g : S ⟶ T)
    {P : ModuleCat.{0} R} {N : (Spec T).Modules}
    {u v : (Scheme.Modules.pullback (Spec.map f)).obj (tilde P) ⟶
      (Scheme.Modules.pushforward (Spec.map g)).obj N}
    (h : ∀ x : P, affinePushforwardSectionMap f
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _ u) x =
      affinePushforwardSectionMap f
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _ v) x) :
    u = v := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _).injective
  apply affinePushforwardSectionMap_injective f P _
  apply ConcreteCategory.hom_ext
  exact h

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

private def affineMateAgreementOnSections
    (c : (ModuleCat.extendScalars g.hom).obj P₀ ⟶ (ModuleCat.restrictScalars j.hom).obj Q₀) : Prop :=
    let P := P₀
    let Q := Q₀
    let N : (Spec D).Modules := tilde Q
    let q : tilde P ⟶ (Scheme.Modules.pushforward (Spec.map f)).obj (tilde M) :=
      (tildeRestrictScalarsIso f M).hom
    let u : (Scheme.Modules.pullback (Spec.map i)).obj (tilde M) ⟶ N :=
      (tildePullback i).hom.app M
    let p : (GG).obj (tilde P) ⟶ (PJ).obj N :=
      (tildePullback g).hom.app P ≫ (TC).map c ≫ (tildeRestrictScalarsIso j Q).hom
    ∀ x : P, affinePushforwardSectionMap g ((GAdj).homEquiv (tilde P) ((PJ).obj N)
      ((GG).map q ≫ modulePushforwardBaseChangeMate w (tilde M) ≫ (PJ).map u)) x =
    affinePushforwardSectionMap g ((GAdj).homEquiv (tilde P) ((PJ).obj N) p) x

set_option maxHeartbeats 400000 in
private theorem affineMateAgreementOnSections_of_generators
    (c : (ModuleCat.extendScalars g.hom).obj P₀ ⟶ (ModuleCat.restrictScalars j.hom).obj Q₀)
    (hc : ∀ x : P₀, c ((1 : C) ⊗ₜ[A, g.hom] x) =
      (show (ModuleCat.restrictScalars j.hom).obj Q₀ from
        (1 : D) ⊗ₜ[B, i.hom] (show M from x))) :
    affineMateAgreementOnSections f g i j w M c := by
  unfold affineMateAgreementOnSections
  intro P Q N q u p x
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

set_option maxHeartbeats 400000 in
private theorem affineMateAgreementOnSections_conjugation
    (c : (ModuleCat.extendScalars g.hom).obj P₀ ⟶ (ModuleCat.restrictScalars j.hom).obj Q₀) :
    let P := P₀
    let Q := Q₀
    let N : (Spec D).Modules := tilde Q
    let q : tilde P ⟶ (Scheme.Modules.pushforward (Spec.map f)).obj (tilde M) :=
      (tildeRestrictScalarsIso f M).hom
    let u : (Scheme.Modules.pullback (Spec.map i)).obj (tilde M) ⟶ N :=
      (tildePullback i).hom.app M
    let p : (GG).obj (tilde P) ⟶ (PJ).obj N :=
      (tildePullback g).hom.app P ≫ (TC).map c ≫ (tildeRestrictScalarsIso j Q).hom
    let a : (GG).obj (tilde P) ⟶ (PJ).obj N :=
      (GG).map q ≫ modulePushforwardBaseChangeMate w (tilde M) ≫ (PJ).map u
    (∀ x : P, affinePushforwardSectionMap g ((GAdj).homEquiv (tilde P) ((PJ).obj N) a) x =
      affinePushforwardSectionMap g ((GAdj).homEquiv (tilde P) ((PJ).obj N) p) x) → a = p := by
  intro P Q N q u p a h
  exact affinePushforward_hom_ext g j (P := P) (N := N) (u := a) (v := p) h

/-- The affine comparison defined by its values on scalar extension generators
agrees with the conjugated adjunction mate. -/
theorem affinePushforwardMate_conjugated
    (c : (ModuleCat.extendScalars g.hom).obj P₀ ⟶ (ModuleCat.restrictScalars j.hom).obj Q₀)
    (hc : ∀ x : P₀, c ((1 : C) ⊗ₜ[A, g.hom] x) =
      (show (ModuleCat.restrictScalars j.hom).obj Q₀ from
        (1 : D) ⊗ₜ[B, i.hom] (show M from x))) :
    let P := P₀
    let Q := Q₀
    let N : (Spec D).Modules := tilde Q
    let q : tilde P ⟶ (Scheme.Modules.pushforward (Spec.map f)).obj (tilde M) :=
      (tildeRestrictScalarsIso f M).hom
    let u : (Scheme.Modules.pullback (Spec.map i)).obj (tilde M) ⟶ N :=
      (tildePullback i).hom.app M
    let p : (GG).obj (tilde P) ⟶ (PJ).obj N :=
      (tildePullback g).hom.app P ≫ (TC).map c ≫ (tildeRestrictScalarsIso j Q).hom
    (GG).map q ≫ modulePushforwardBaseChangeMate w (tilde M) ≫ (PJ).map u = p :=
  affineMateAgreementOnSections_conjugation f g i j w M c
    (affineMateAgreementOnSections_of_generators f g i j w M c hc)

end AffineSquare

end HilbertQuarter.RelativeQuotRestriction
