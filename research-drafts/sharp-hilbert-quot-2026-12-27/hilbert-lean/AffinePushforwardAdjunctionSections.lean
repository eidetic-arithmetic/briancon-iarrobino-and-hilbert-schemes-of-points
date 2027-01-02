import AffineTildeAdjunction
import RelativeQuotAffineSupportExtension

/-! # The affine pushforward identification on sections -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.RelativeQuotRestriction

open AffineSheaves

variable {R S : CommRingCat.{0}} (f : R ⟶ S)
  {M : ModuleCat.{0} R} {N : (Spec S).Modules}

set_option backward.isDefEq.respectTransparency false in
/-- The section map corresponding to a map from a tilde module into a pushforward. -/
def affinePushforwardSectionMap (p : tilde M ⟶ (Scheme.Modules.pushforward (Spec.map f)).obj N) :
    M ⟶ (ModuleCat.restrictScalars f.hom).obj ((moduleSpecΓFunctor (R := S)).obj N) :=
  (tilde.adjunction (R := R)).homEquiv _ _ p ≫ (moduleSectionsPushforward f).hom.app N

set_option backward.isDefEq.respectTransparency false in
/-- The description of affine pushforward by restricting scalars composes
with the tilde unit on the original module. -/
theorem affinePushforwardSectionMap_tildeRestrictScalarsIso (P : ModuleCat.{0} S) :
    affinePushforwardSectionMap f (tildeRestrictScalarsIso f P).hom =
      (ModuleCat.restrictScalars f.hom).map ((tilde.adjunction (R := S)).unit.app P) := by
  let F : ModuleCat.{0} S ⥤ ModuleCat.{0} R := ModuleCat.restrictScalars f.hom
  let T := tilde.functor R
  let N := (Scheme.Modules.pushforward (Spec.map f)).obj (tilde P)
  let δ := (moduleSectionsPushforward f).app (tilde P)
  let η := (tilde.toTildeΓNatIso (R := S)).app P
  let a := tilde.adjunction (R := R)
  let p : F.obj P ⟶ (moduleSpecΓFunctor (R := R)).obj N := F.map η.hom ≫ δ.inv
  have hp : (tildeRestrictScalarsIso f P).hom = T.map p ≫ a.counit.app N := rfl
  unfold affinePushforwardSectionMap
  rw [hp, a.homEquiv_naturality_left, ← a.homEquiv_symm_id, Equiv.apply_symm_apply]
  change (p ≫ 𝟙 _) ≫ δ.hom = F.map η.hom
  simp [p]

set_option backward.isDefEq.respectTransparency false in
/-- Taking the affine section map is natural in the pushed-forward sheaf. -/
theorem affinePushforwardSectionMap_comp
    (p : tilde M ⟶ (Scheme.Modules.pushforward (Spec.map f)).obj N)
    {N' : (Spec S).Modules} (v : N ⟶ N') :
    affinePushforwardSectionMap f (p ≫ (Scheme.Modules.pushforward (Spec.map f)).map v) =
      affinePushforwardSectionMap f p ≫
        (ModuleCat.restrictScalars f.hom).map ((moduleSpecΓFunctor (R := S)).map v) := by
  let F := ModuleCat.restrictScalars f.hom
  let ΓR := moduleSpecΓFunctor (R := R)
  let ΓS := moduleSpecΓFunctor (R := S)
  let P := Scheme.Modules.pushforward (Spec.map f)
  let δ := (moduleSectionsPushforward f).hom
  have hv : ΓR.map (P.map v) ≫ δ.app N' = δ.app N ≫ F.map (ΓS.map v) :=
    δ.naturality v
  unfold affinePushforwardSectionMap
  rw [Adjunction.homEquiv_naturality_right, Category.assoc, hv, Category.assoc]

/-- Passing a map along the affine adjunction computes its value on a
scalar extension generator. -/
theorem affinePushforwardSectionMap_tildePullback
    (p : tilde ((ModuleCat.extendScalars f.hom).obj M) ⟶ N) :
    affinePushforwardSectionMap f
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _
        ((tildePullback f).hom.app M ≫ p)) =
    (ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv _ _
      ((tilde.adjunction (R := S)).homEquiv _ _ p) :=
  tildePullback_homEquiv f p

end HilbertQuarter.RelativeQuotRestriction
