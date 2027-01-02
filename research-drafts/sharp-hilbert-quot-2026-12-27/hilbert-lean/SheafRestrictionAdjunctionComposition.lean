import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Unit coherence for successive restrictions -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.SmoothJets

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g]

/-- The explicit unit for restriction along a composite agrees with the
composite restriction unit and the usual pushforward comparison. -/
theorem restrictAdjunctionComp_unit (M : Z.Modules) :
    ((restrictAdjunction g).comp (restrictAdjunction f)).unit.app M ≫
        (pushforwardComp f g).hom.app ((M.restrict g).restrict f) =
      (restrictAdjunction (f ≫ g)).unit.app M ≫
        (pushforward (f ≫ g)).map ((restrictFunctorComp f g).hom.app M) := by
  rw [Adjunction.comp_unit_app]
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  let V := g ⁻¹ᵁ U
  let W := f ⁻¹ᵁ V
  let a : g ''ᵁ V ⟶ U := homOfLE (g.image_preimage_le U)
  let b : g ''ᵁ (f ''ᵁ W) ⟶ g ''ᵁ V :=
    g.opensFunctor.map (homOfLE (f.image_preimage_le V))
  let c : (f ≫ g) ''ᵁ (f ≫ g) ⁻¹ᵁ U ⟶ U := homOfLE ((f ≫ g).image_preimage_le U)
  have he : (f ≫ g) ''ᵁ (f ≫ g) ⁻¹ᵁ U = g ''ᵁ (f ''ᵁ W) :=
    Scheme.Hom.comp_image f g _
  change M.presheaf.map b.op (M.presheaf.map a.op x) =
    M.presheaf.map (eqToHom he.symm).op (M.presheaf.map c.op x)
  have h : a.op ≫ b.op = c.op ≫ (eqToHom he.symm).op := Subsingleton.elim _ _
  have h' := congrArg M.presheaf.map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact ConcreteCategory.congr_hom h' x

private theorem conjugateEquiv_eq_of_unit
    {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂)
    (h : ∀ x, a₁.unit.app x ≫ β.app (L₁.obj x) = a₂.unit.app x ≫ R₂.map (α.app x)) :
    conjugateEquiv a₁ a₂ α = β := by
  ext Y
  let γ := conjugateEquiv a₁ a₂ α
  let ε : L₁.obj (R₁.obj Y) ⟶ Y := a₁.counit.app Y
  let Z : C := R₁.obj Y
  have htri : a₁.unit.app Z ≫ R₁.map ε = 𝟙 Z := a₁.right_triangle_components Y
  have hγ : R₁.map ε ≫ γ.app Y = γ.app (L₁.obj Z) ≫ R₂.map ε := γ.naturality ε
  have hβ : R₁.map ε ≫ β.app Y = β.app (L₁.obj Z) ≫ R₂.map ε := β.naturality ε
  change γ.app Y = β.app Y
  calc
    _ = (a₁.unit.app Z ≫ R₁.map ε) ≫ γ.app Y := by
      rw [htri]
      exact (Category.id_comp (γ.app Y)).symm
    _ = (a₁.unit.app Z ≫ γ.app (L₁.obj Z)) ≫ R₂.map ε := by
      simp only [Category.assoc, hγ]
    _ = (a₁.unit.app Z ≫ β.app (L₁.obj Z)) ≫ R₂.map ε := by
      rw [show a₁.unit.app Z ≫ γ.app (L₁.obj Z) = _ from unit_conjugateEquiv a₁ a₂ α Z, ← h Z]
    _ = _ := by
      rw [Category.assoc, ← hβ, ← Category.assoc, htri]
      exact Category.id_comp (β.app Y)

/-- The right mate of the restriction comparison is the usual
pushforward comparison. -/
theorem conjugateEquiv_restrictFunctorComp_hom :
    conjugateEquiv ((restrictAdjunction g).comp (restrictAdjunction f))
        (restrictAdjunction (f ≫ g)) (restrictFunctorComp f g).hom =
      (pushforwardComp f g).hom :=
  conjugateEquiv_eq_of_unit _ _ _ _ (restrictAdjunctionComp_unit f g)

private theorem conjugateEquiv_restrictFunctorIsoPullback_hom
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] :
    conjugateEquiv (pullbackPushforwardAdjunction f) (restrictAdjunction f)
      (restrictFunctorIsoPullback f).hom = 𝟙 _ := by
  apply conjugateEquiv_eq_of_unit
  intro M
  calc
    _ = (pullbackPushforwardAdjunction f).unit.app M := Category.comp_id _
    _ = _ := (Adjunction.unit_leftAdjointUniq_hom_app
      (restrictAdjunction f) (pullbackPushforwardAdjunction f) M).symm

/-- The canonical comparison of restriction with pullback respects
composition of open immersions. -/
theorem restrictFunctorIsoPullback_comp_hom :
    (restrictFunctorIsoPullback (f ≫ g)).hom ≫ (pullbackComp f g).inv =
      (restrictFunctorComp f g).hom ≫
        Functor.whiskerRight (restrictFunctorIsoPullback g).hom (restrictFunctor f) ≫
          Functor.whiskerLeft (pullback g) (restrictFunctorIsoPullback f).hom := by
  let a := (restrictAdjunction g).comp (restrictAdjunction f)
  let b := (pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f)
  let c := restrictAdjunction (f ≫ g)
  let d := pullbackPushforwardAdjunction (f ≫ g)
  let m := (pullbackPushforwardAdjunction g).comp (restrictAdjunction f)
  let t := Functor.whiskerRight (restrictFunctorIsoPullback g).hom (restrictFunctor f)
  let s := Functor.whiskerLeft (pullback g) (restrictFunctorIsoPullback f).hom
  have ht : conjugateEquiv m a t = 𝟙 _ := by
    unfold m a t
    rw [conjugateEquiv_whiskerRight, conjugateEquiv_restrictFunctorIsoPullback_hom]
    ext X
    simp
  have hs : conjugateEquiv b m s = 𝟙 _ := by
    unfold b m s
    rw [conjugateEquiv_whiskerLeft, conjugateEquiv_restrictFunctorIsoPullback_hom]
    ext X
    simp
  have hp : conjugateEquiv b d (pullbackComp f g).inv = (pushforwardComp f g).hom :=
    conjugateEquiv_pullbackComp_inv f g
  have hr : conjugateEquiv a c (restrictFunctorComp f g).hom = (pushforwardComp f g).hom :=
    conjugateEquiv_restrictFunctorComp_hom f g
  have hf : conjugateEquiv d c (restrictFunctorIsoPullback (f ≫ g)).hom = 𝟙 _ :=
    conjugateEquiv_restrictFunctorIsoPullback_hom (f ≫ g)
  apply (conjugateEquiv b c).injective
  change conjugateEquiv b c ((restrictFunctorIsoPullback (f ≫ g)).hom ≫ (pullbackComp f g).inv) =
    conjugateEquiv b c ((restrictFunctorComp f g).hom ≫ t ≫ s)
  rw [← Category.assoc (restrictFunctorComp f g).hom t, ← conjugateEquiv_comp b d c, ← conjugateEquiv_comp b m c,
    ← conjugateEquiv_comp m a c, hp, hf, hs, ht, hr]
  simp

end HilbertQuarter.SmoothJets
