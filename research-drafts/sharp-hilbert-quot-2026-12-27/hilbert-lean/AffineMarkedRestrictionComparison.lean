import AffineMarkedFramePullback

/-! # Comparing marked affine restrictions in a common coordinate system -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.AffineSheafQuotient

open SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Restricting along a specified composite agrees with pullback of
the restriction along its second map. -/
def restrictFunctorIsoPullbackComp {X Y Z : Scheme.{0}} (i : X ⟶ Y) (j : Y ⟶ Z)
    (k : X ⟶ Z) [IsOpenImmersion j] [IsOpenImmersion k] (h : i ≫ j = k) :
    Scheme.Modules.restrictFunctor k ≅ Scheme.Modules.restrictFunctor j ⋙ Scheme.Modules.pullback i :=
  Scheme.Modules.restrictFunctorIsoPullback k ≪≫
    Scheme.Modules.pullbackCongr h.symm ≪≫ (Scheme.Modules.pullbackComp i j).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback j).symm _

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] {e : ℕ}
    (F : R ≃ₐ[A] S) (G : (Matrix (Fin e) (Fin e) S)ˣ)

local notation "RS" => CommRingCat.of R
local notation "SS" => CommRingCat.of S
local notation "f" => CommRingCat.ofHom (RingEquiv.toRingHom (AlgEquiv.toRingEquiv F))
local notation "P" => Scheme.Modules.pullback (Spec.map f)

/-- If the coordinate transition gives the specified change of the
actual source marking, its transported kernel gives a marked isomorphism
on the common affine open. -/
theorem markedRestriction_same_of_frame {X : Scheme.{0}} (j : Spec RS ⟶ X)
    [IsOpenImmersion j] (k : Spec SS ⟶ X) [IsOpenImmersion k] (h : Spec.map f ≫ j = k)
    {E Q Q' : X.Modules} (p : E ⟶ Q) (q : E ⟶ Q')
    (W : Submodule R (Fin e → R))
    (b : E.restrict j ≅ tilde (ModuleCat.of RS (Fin e → R)))
    (c : E.restrict k ≅ tilde (ModuleCat.of SS (Fin e → S)))
    (a : Q.restrict j ≅ (ofKernel (M := ModuleCat.of RS (Fin e → R)) W).target)
    (a' : Q'.restrict k ≅
      (ofKernel (M := ModuleCat.of SS (Fin e → S)) (markedTransitionKernel F G W)).target)
    (ha : (Scheme.Modules.restrictFunctor j).map p ≫ a.hom =
      b.hom ≫ (ofKernel W).hom)
    (ha' : (Scheme.Modules.restrictFunctor k).map q ≫ a'.hom =
      c.hom ≫ (ofKernel (markedTransitionKernel F G W)).hom)
    (hframe : (restrictFunctorIsoPullbackComp (Spec.map f) j k h).app E ≪≫
      (P).mapIso b ≪≫ freeTildePullback f e ≪≫ tildeFrameChange (A := A) G = c) :
    ∃ d : Q.restrict k ≅ Q'.restrict k,
      (Scheme.Modules.restrictFunctor k).map p ≫ d.hom = (Scheme.Modules.restrictFunctor k).map q := by
  let Z := restrictFunctorIsoPullbackComp (Spec.map f) j k h
  let U := ofKernel (M := ModuleCat.of RS (Fin e → R)) W
  let D := freeTildePullback f e ≪≫ tildeFrameChange (A := A) G
  obtain ⟨d, hd⟩ := pullback_ofKernel_markedTransition F G W
  have hD : Z.hom.app E ≫ (P).map b.hom ≫ D.hom = c.hom := by
    exact congrArg Iso.hom hframe
  have hn : (Scheme.Modules.restrictFunctor k).map p ≫ Z.hom.app Q =
      Z.hom.app E ≫ (P).map ((Scheme.Modules.restrictFunctor j).map p) := Z.hom.naturality p
  let d' := Z.app Q ≪≫ (P).mapIso a ≪≫ d ≪≫ a'.symm
  refine ⟨d', (cancel_mono a'.hom).mp ?_⟩
  change ((Scheme.Modules.restrictFunctor k).map p ≫ Z.hom.app Q ≫
      (P).map a.hom ≫ d.hom ≫ a'.inv) ≫ a'.hom =
    (Scheme.Modules.restrictFunctor k).map q ≫ a'.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hn, ← (P).map_comp_assoc, ha, (P).map_comp, Category.assoc]
  change Z.hom.app E ≫ (P).map b.hom ≫ (P).map U.hom ≫ d.hom = _
  rw [hd, ← Category.assoc ((P).map b.hom), ← Category.assoc (Z.hom.app E),
    hD, ha']

end HilbertQuarter.AffineSheafQuotient
