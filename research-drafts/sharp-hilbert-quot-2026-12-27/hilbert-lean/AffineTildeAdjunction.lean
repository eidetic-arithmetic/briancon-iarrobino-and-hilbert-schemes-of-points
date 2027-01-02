import AffineTildePullback

/-! # Adjunction formula for pullbacks of affine module sheaves -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HilbertQuarter.AffineSheaves

private theorem adjunction_homEquiv_leftAdjointUniq
    {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} {H : D ⥤ C}
    (a : F ⊣ H) (b : G ⊣ H) {x : C} {y : D} (p : G.obj x ⟶ y) :
    a.homEquiv x y ((a.leftAdjointUniq b).hom.app x ≫ p) = b.homEquiv x y p := by
  rw [a.homEquiv_naturality_right, a.homEquiv_leftAdjointUniq_hom_app, b.homEquiv_unit]

set_option backward.isDefEq.respectTransparency false in
/-- The pullback comparison intertwines the affine sheaf and scalar extension adjunctions. -/
theorem tildePullback_homEquiv {R S : CommRingCat.{0}} (f : R ⟶ S)
    {M : ModuleCat.{0} R} {N : (Spec S).Modules}
    (p : tilde ((ModuleCat.extendScalars f.hom).obj M) ⟶ N) :
    (tilde.adjunction (R := R)).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _
        ((tildePullback f).hom.app M ≫ p)) ≫ (moduleSectionsPushforward f).hom.app N =
    (ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv _ _
      ((tilde.adjunction (R := S)).homEquiv _ _ p) := by
  let a := (tilde.adjunction (R := R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))
  let b := (ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := S))
  have h := adjunction_homEquiv_leftAdjointUniq (a.ofNatIsoRight (moduleSectionsPushforward f)) b p
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
  change a.homEquiv M N ((tildePullback f).hom.app M ≫ p) ≫
    (moduleSectionsPushforward f).hom.app N = b.homEquiv M N p at h
  dsimp only [a, b] at h
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv] at h
  dsimp only at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- On sections the affine pushforward comparison is restriction from the
inverse image of the whole base, which is itself the whole source. -/
theorem moduleSectionsPushforward_hom_apply {R S : CommRingCat.{0}} (f : R ⟶ S)
    (N : (Spec S).Modules)
    (x : (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward (Spec.map f)).obj N)) :
    (moduleSectionsPushforward f).hom.app N x =
      N.presheaf.map (homOfLE (le_top : (Spec.map f) ⁻¹ᵁ ⊤ ≤ ⊤)).op x := by
  rfl

end HilbertQuarter.AffineSheaves
