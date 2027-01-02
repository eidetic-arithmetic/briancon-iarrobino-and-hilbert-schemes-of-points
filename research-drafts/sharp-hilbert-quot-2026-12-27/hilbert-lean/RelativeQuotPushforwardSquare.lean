import RelativeQuotPushforwardMate

/-! # The conjugate of a pullback square on pushforwards -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.RelativeQuotRestriction

private theorem conjugateEquiv_pullbackComp_hom {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f)) (Scheme.Modules.pullbackComp f g).hom =
    (Scheme.Modules.pushforwardComp f g).inv := by
  apply (cancel_mono (Scheme.Modules.pushforwardComp f g).hom).mp
  have h := conjugateEquiv_comp (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).hom (Scheme.Modules.pullbackComp f g).inv
  simpa only [Iso.inv_hom_id, conjugateEquiv_id,
    Scheme.Modules.conjugateEquiv_pullbackComp_inv] using h

private theorem conjugateEquiv_pullbackCongr {X Y : Scheme.{0}} {f g : X ⟶ Y} (w : f = g) :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction g) (Scheme.Modules.pullbackCongr w.symm).hom =
    (Scheme.Modules.pushforwardCongr w).hom := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, conjugateEquiv_id]
  ext1
  funext M
  apply Scheme.Modules.hom_ext
  intro U
  simp

variable {X Y T W : Scheme.{0}} {i : W ⟶ X} {j : W ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}

/-- The comparison between the pushforwards around a commutative square. -/
def modulePushforwardSquareComparison (w : i ≫ f = j ≫ g) :
    Scheme.Modules.pushforward i ⋙ Scheme.Modules.pushforward f ⟶
      Scheme.Modules.pushforward j ⋙ Scheme.Modules.pushforward g :=
  (Scheme.Modules.pushforwardComp i f).hom ≫
    (Scheme.Modules.pushforwardCongr w).hom ≫
    (Scheme.Modules.pushforwardComp j g).inv

/-- The pushforward comparison is conjugate to the pullback comparison. -/
theorem modulePullbackSquareComparison_conjugate (w : i ≫ f = j ≫ g) :
    conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.pullbackPushforwardAdjunction i))
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction j)) (modulePullbackSquareComparison w) =
    modulePushforwardSquareComparison w := by
  unfold modulePullbackSquareComparison modulePushforwardSquareComparison
  let a := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.pullbackPushforwardAdjunction i)
  let b := Scheme.Modules.pullbackPushforwardAdjunction (i ≫ f)
  let c := Scheme.Modules.pullbackPushforwardAdjunction (j ≫ g)
  let d := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction j)
  let p := (Scheme.Modules.pullbackComp i f).inv
  let q := (Scheme.Modules.pullbackCongr w.symm).hom
  let r := (Scheme.Modules.pullbackComp j g).hom
  have h₁ := conjugateEquiv_comp a b c p q
  have h₂ := conjugateEquiv_comp a c d (q ≫ p) r
  rw [← conjugateEquiv_pullbackComp_hom, ← conjugateEquiv_pullbackCongr,
    ← Scheme.Modules.conjugateEquiv_pullbackComp_inv]
  change conjugateEquiv a d (r ≫ q ≫ p) =
    conjugateEquiv a b p ≫ conjugateEquiv b c q ≫ conjugateEquiv c d r
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun v => v ≫ conjugateEquiv c d r) h₁).trans h₂)).symm

private theorem conjugateEquiv_homEquiv {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    {E : C} {N : D} (p : L₁.obj E ⟶ N) :
    b.homEquiv E N (α.app E ≫ p) = a.homEquiv E N p ≫ (conjugateEquiv a b α).app N := by
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [← Category.assoc, ← unit_conjugateEquiv a b α E, Category.assoc,
    ← (conjugateEquiv a b α).naturality]

/-- Passing the base-change mate through both adjunctions carries a marking
around the square by the canonical pushforward comparison. -/
theorem modulePushforwardBaseChangeMate_comp (w : i ≫ f = j ≫ g)
    {E : Y.Modules} {M : X.Modules} {N : W.Modules}
    (p : E ⟶ (Scheme.Modules.pushforward f).obj M)
    (u : (Scheme.Modules.pullback i).obj M ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        ((Scheme.Modules.pullback g).map p ≫ modulePushforwardBaseChangeMate w M ≫
          (Scheme.Modules.pushforward j).map u) =
      (p ≫ (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ u)) ≫
          (modulePushforwardSquareComparison w).app N := by
  let fAdj := Scheme.Modules.pullbackPushforwardAdjunction f
  let gAdj := Scheme.Modules.pullbackPushforwardAdjunction g
  let iAdj := Scheme.Modules.pullbackPushforwardAdjunction i
  let jAdj := Scheme.Modules.pullbackPushforwardAdjunction j
  let α := modulePullbackSquareComparison w
  let β := modulePushforwardSquareComparison w
  let y := (Scheme.Modules.pullback g).map p ≫ modulePushforwardBaseChangeMate w M
  let a := fAdj.comp iAdj
  let b := gAdj.comp jAdj
  let u₀ := (Scheme.Modules.pullback i).map ((fAdj.homEquiv _ _).symm p) ≫ u
  have h := conjugateEquiv_homEquiv a b α u₀
  rw [modulePullbackSquareComparison_conjugate w] at h
  have h' : gAdj.homEquiv _ _ (jAdj.homEquiv _ _ (α.app E ≫ u₀)) =
      fAdj.homEquiv _ _ (iAdj.homEquiv _ _ u₀) ≫ β.app N := by
    dsimp only [a, b] at h
    rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv] at h
    exact h
  have hy : (jAdj.homEquiv _ _).symm y ≫ u = α.app E ≫ u₀ := by
    rw [show (jAdj.homEquiv _ _).symm y = α.app E ≫
      (Scheme.Modules.pullback i).map ((fAdj.homEquiv _ _).symm p) from
        modulePushforwardBaseChangeMate_marked w p]
    rfl
  have hz : jAdj.homEquiv _ _ ((jAdj.homEquiv _ _).symm y ≫ u) =
      y ≫ (Scheme.Modules.pushforward j).map u := by
    rw [jAdj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  change gAdj.homEquiv _ _ (y ≫ (Scheme.Modules.pushforward j).map u) = _
  rw [← hz, hy, h']
  dsimp only [u₀]
  rw [iAdj.homEquiv_naturality_left, fAdj.homEquiv_naturality_right, Equiv.apply_symm_apply]

end HilbertQuarter.RelativeQuotRestriction
