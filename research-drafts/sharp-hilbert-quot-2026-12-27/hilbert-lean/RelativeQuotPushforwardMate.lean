import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # The pushforward base-change mate and its action on marked maps -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.RelativeQuotRestriction

private theorem adjunctionMate_marked
    {S X T P : Type*} [Category S] [Category X] [Category T] [Category P]
    {L : S ⥤ X} {R : X ⥤ S} (d : L ⊣ R)
    {H : T ⥤ P} {J : P ⥤ T} (e : H ⊣ J)
    {G : S ⥤ T} {I : X ⥤ P} (α : G ⋙ H ⟶ L ⋙ I)
    {E : S} {N : X} (q : E ⟶ R.obj N) :
    (e.homEquiv _ _).symm
        (G.map q ≫ (e.homEquiv _ _) (α.app (R.obj N) ≫ I.map (d.counit.app N))) =
      α.app E ≫ I.map ((d.homEquiv _ _).symm q) := by
  rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    Adjunction.homEquiv_counit, Functor.map_comp, ← Category.assoc]
  have h := α.naturality q
  simp only [Functor.comp_map] at h
  rw [h, Category.assoc]

variable {X Y T W : Scheme.{0}} {i : W ⟶ X} {j : W ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the two composite pullbacks around a commutative square. -/
def modulePullbackSquareComparison (w : i ≫ f = j ≫ g) :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback j ⟶
      Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback i :=
  (Scheme.Modules.pullbackComp j g).hom ≫
    (Scheme.Modules.pullbackCongr w.symm).hom ≫
    (Scheme.Modules.pullbackComp i f).inv

/-- The base-change map obtained by taking the mate of the comparison of pullbacks. -/
def modulePushforwardBaseChangeMate (w : i ≫ f = j ≫ g) (N : X.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj N) ⟶
      (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback i).obj N) :=
  (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
    ((modulePullbackSquareComparison w).app ((Scheme.Modules.pushforward f).obj N) ≫
      (Scheme.Modules.pullback i).map ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N))

/-- The mate transports a map to the pushforward by pulling back its adjoint. -/
theorem modulePushforwardBaseChangeMate_marked (w : i ≫ f = j ≫ g) {N : X.Modules}
    {E : Y.Modules} (q : E ⟶ (Scheme.Modules.pushforward f).obj N) :
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
        ((Scheme.Modules.pullback g).map q ≫ modulePushforwardBaseChangeMate w N) =
      (modulePullbackSquareComparison w).app E ≫ (Scheme.Modules.pullback i).map
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm q) :=
  adjunctionMate_marked
    (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction j)
    (modulePullbackSquareComparison w) q

end HilbertQuarter.RelativeQuotRestriction
