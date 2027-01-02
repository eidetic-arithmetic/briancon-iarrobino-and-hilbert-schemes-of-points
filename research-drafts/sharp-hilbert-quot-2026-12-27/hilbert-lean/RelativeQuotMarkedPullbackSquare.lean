import RelativeQuotSupportPullback

/-! # Marked quotient comparison on a pullback square -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.RelativeQuotRestriction

universe u

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false

variable {P Q V T : Scheme.{u}} {g : P ⟶ Q} {i : Q ⟶ T} {j : P ⟶ V} {t : V ⟶ T}
    [IsOpenImmersion i] [IsOpenImmersion j]

local notation "F" f => Scheme.Modules.pullback f
local notation "Res" f => Scheme.Modules.restrictFunctor f

/-- Agreement of the source frames and chart markings identifies the restricted
marked pullback with the second restricted ambient quotient. -/
theorem markedPullbackRestriction_of_chartSquare
    (z : (F t) ⋙ (Res j) ≅ (Res i) ⋙ (F g))
    {E M : T.Modules} {E' N : V.Modules} (σ : E' ≅ (F t).obj E)
    (p : E ⟶ M) (q : E' ⟶ N) {A B : Q.Modules} {A' B' : P.Modules}
    (L : A ⟶ B) (L' : A' ⟶ B') (b : E.restrict i ≅ A) (b' : E'.restrict j ≅ A')
    (a : M.restrict i ≅ B) (a' : N.restrict j ≅ B')
    (c : (F g).obj A ≅ A') (d : (F g).obj B ≅ B')
    (hp : (Res i).map p ≫ a.hom = b.hom ≫ L)
    (hq : (Res j).map q ≫ a'.hom = b'.hom ≫ L')
    (hL : (F g).map L ≫ d.hom = c.hom ≫ L')
    (hb : (Res j).mapIso σ ≪≫ z.app E ≪≫ (F g).mapIso b ≪≫ c = b') :
    ∃ k : ((F t).obj M).restrict j ≅ N.restrict j,
      (Res j).map (σ.hom ≫ (F t).map p) ≫ k.hom = (Res j).map q := by
  let k := z.app M ≪≫ (F g).mapIso a ≪≫ d ≪≫ a'.symm
  refine ⟨k, (cancel_mono a'.hom).mp ?_⟩
  have hz : (Res j).map ((F t).map p) ≫ z.hom.app M =
      z.hom.app E ≫ (F g).map ((Res i).map p) := z.hom.naturality p
  have hframe := congrArg Iso.hom hb
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom] at hframe
  change (Res j).map (σ.hom ≫ (F t).map p) ≫
      (z.hom.app M ≫ (F g).map a.hom ≫ d.hom ≫ a'.inv) ≫ a'.hom =
    (Res j).map q ≫ a'.hom
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hz, ← (F g).map_comp_assoc, hp, Functor.map_comp, Category.assoc, hL]
  rw [reassoc_of% hframe, hq]

end HilbertQuarter.RelativeQuotRestriction
