import AffineTildeAdjunction
import RelativeQuotPushforwardSquare

/-! # Global sections of the pushforward comparison around an affine square -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HilbertQuarter.RelativeQuotRestriction

open AffineSheaves

set_option backward.isDefEq.respectTransparency false in
private theorem modulePushforwardSquareComparison_app {X Y T W : Scheme.{0}}
    {i : W ⟶ X} {j : W ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y} (w : i ≫ f = j ≫ g)
    (N : W.Modules) (U : Y.Opens) :
    ((modulePushforwardSquareComparison w).app N).app U =
      N.presheaf.map (eqToHom (show j ⁻¹ᵁ (g ⁻¹ᵁ U) = i ⁻¹ᵁ (f ⁻¹ᵁ U) by
        change (j ≫ g) ⁻¹ᵁ U = (i ≫ f) ⁻¹ᵁ U
        rw [w])).op := by
  simp only [modulePushforwardSquareComparison, NatTrans.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- After identifying sections with restriction of scalars, both directions
around a commutative affine square give the same section on its source. -/
theorem affinePushforwardSquareComparison_sections {A B C D : CommRingCat.{0}}
    (f : A ⟶ B) (g : A ⟶ C) (i : B ⟶ D) (j : C ⟶ D)
    (w : Spec.map i ≫ Spec.map f = Spec.map j ≫ Spec.map g)
    (N : (Spec D).Modules)
    (x : (moduleSpecΓFunctor (R := A)).obj
      ((Scheme.Modules.pushforward (Spec.map f)).obj
        ((Scheme.Modules.pushforward (Spec.map i)).obj N))) :
    (show (moduleSpecΓFunctor (R := D)).obj N from
      (moduleSectionsPushforward i).hom.app N
        ((moduleSectionsPushforward f).hom.app ((Scheme.Modules.pushforward (Spec.map i)).obj N) x)) =
    (show (moduleSpecΓFunctor (R := D)).obj N from
      (moduleSectionsPushforward j).hom.app N
        ((moduleSectionsPushforward g).hom.app ((Scheme.Modules.pushforward (Spec.map j)).obj N)
          ((moduleSpecΓFunctor (R := A)).map ((modulePushforwardSquareComparison w).app N) x))) := by
  have hmap :
      (moduleSpecΓFunctor (R := A)).map ((modulePushforwardSquareComparison w).app N) x =
        N.presheaf.map (eqToHom (show (Spec.map j ≫ Spec.map g) ⁻¹ᵁ ⊤ =
          (Spec.map i ≫ Spec.map f) ⁻¹ᵁ ⊤ by rw [w])).op x := by
    change ((modulePushforwardSquareComparison w).app N).app ⊤ x = _
    rw [modulePushforwardSquareComparison_app w N ⊤]
    rfl
  simp only [moduleSectionsPushforward_hom_apply, Scheme.Modules.pushforward_obj_presheaf_map, hmap]
  let a := (Opens.map (Spec.map i).base).map (homOfLE (le_top : Spec.map f ⁻¹ᵁ ⊤ ≤ ⊤))
  let b := homOfLE (le_top : Spec.map i ⁻¹ᵁ ⊤ ≤ ⊤)
  let c := (Opens.map (Spec.map j).base).map (homOfLE (le_top : Spec.map g ⁻¹ᵁ ⊤ ≤ ⊤))
  let d := homOfLE (le_top : Spec.map j ⁻¹ᵁ ⊤ ≤ ⊤)
  let e := eqToHom (show (Spec.map j ≫ Spec.map g) ⁻¹ᵁ ⊤ =
    (Spec.map i ≫ Spec.map f) ⁻¹ᵁ ⊤ by rw [w])
  change N.presheaf.map b.op (N.presheaf.map a.op x) =
    N.presheaf.map d.op (N.presheaf.map c.op (N.presheaf.map e.op x))
  have h : a.op ≫ b.op = e.op ≫ c.op ≫ d.op := Subsingleton.elim _ _
  have hh := congrArg (fun t => N.presheaf.map t x) h
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hh
  exact hh

end HilbertQuarter.RelativeQuotRestriction
