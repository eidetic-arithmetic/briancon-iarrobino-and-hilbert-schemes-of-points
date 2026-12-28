import QuotSupportGluing

/-! # Comparing schemes by their affine test maps -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter

variable {X Y : Scheme.{0}}

private theorem affineTest_natural_hom
    (F : ∀ A : CommRingCat.{0}, (Spec A ⟶ X) → (Spec A ⟶ Y))
    (h : ∀ {A B : CommRingCat.{0}} (u : B ⟶ A) (p : Spec B ⟶ X),
      F A (Spec.map u ≫ p) = Spec.map u ≫ F B p)
    {A B : CommRingCat.{0}} (u : Spec A ⟶ Spec B) (p : Spec B ⟶ X) :
    F A (u ≫ p) = u ≫ F B p := by
  simpa only [Spec.map_preimage] using h (Spec.preimage u) p

/-- A transformation of affine test maps that commutes with precomposition
induces a morphism of schemes. -/
def affineTestMorphism
    (F : ∀ A : CommRingCat.{0}, (Spec A ⟶ X) → (Spec A ⟶ Y))
    (h : ∀ {A B : CommRingCat.{0}} (u : B ⟶ A) (p : Spec B ⟶ X),
      F A (Spec.map u ≫ p) = Spec.map u ≫ F B p) : X ⟶ Y :=
  let U := X.affineOpenCover
  glueOnAffineTests U.openCover (fun i => F (U.X i) (U.f i)) fun A i j a b hab => by
    change U.I₀ at i j
    change Spec A ⟶ Spec (U.X i) at a
    change Spec A ⟶ Spec (U.X j) at b
    change a ≫ U.f i = b ≫ U.f j at hab
    exact (affineTest_natural_hom F h a (U.f i)).symm.trans
      ((congrArg (F A) hab).trans (affineTest_natural_hom F h b (U.f j)))

/-- The induced scheme morphism acts on affine tests by the original
transformation. -/
theorem affineTestMorphism_apply
    (F : ∀ A : CommRingCat.{0}, (Spec A ⟶ X) → (Spec A ⟶ Y))
    (h : ∀ {A B : CommRingCat.{0}} (u : B ⟶ A) (p : Spec B ⟶ X),
      F A (Spec.map u ≫ p) = Spec.map u ≫ F B p)
    {A : CommRingCat.{0}} (p : Spec A ⟶ X) :
    p ≫ affineTestMorphism F h = F A p := by
  let U := X.affineOpenCover
  have hlocal (i : U.I₀) : U.f i ≫ affineTestMorphism F h = F (U.X i) (U.f i) := by
    unfold affineTestMorphism
    apply comp_glueOnAffineTests
  let W : (Spec A).OpenCover.{0} := U.openCover.pullback₁ p
  apply W.hom_ext
  intro i
  change U.I₀ at i
  change pullback.fst p (U.f i) ≫ (p ≫ affineTestMorphism F h) =
    pullback.fst p (U.f i) ≫ F A p
  let V := (pullback p (U.f i)).affineOpenCover
  apply V.openCover.hom_ext
  intro j
  change V.I₀ at j
  let u := V.f j ≫ pullback.fst p (U.f i)
  let v := V.f j ≫ pullback.snd p (U.f i)
  have huv : u ≫ p = v ≫ U.f i := by
    simp only [u, v, Category.assoc, pullback.condition]
  change V.f j ≫ (pullback.fst p (U.f i) ≫ (p ≫ affineTestMorphism F h)) =
    V.f j ≫ (pullback.fst p (U.f i) ≫ F A p)
  have he : u ≫ (p ≫ affineTestMorphism F h) = u ≫ F A p := calc
    _ = v ≫ (U.f i ≫ affineTestMorphism F h) := by rw [← Category.assoc, ← Category.assoc, huv]
    _ = v ≫ F (U.X i) (U.f i) := by rw [hlocal]
    _ = F (V.X j) (v ≫ U.f i) := (affineTest_natural_hom F h v (U.f i)).symm
    _ = F (V.X j) (u ≫ p) := congrArg (F (V.X j)) huv.symm
    _ = _ := affineTest_natural_hom F h u p
  simpa only [u, Category.assoc] using he

/-- A natural equivalence of affine test maps determines an isomorphism
of the schemes. Affine tests include spectra of nonreduced rings. -/
def isoOfAffineTestEquiv
    (E : ∀ A : CommRingCat.{0}, (Spec A ⟶ X) ≃ (Spec A ⟶ Y))
    (h : ∀ {A B : CommRingCat.{0}} (u : B ⟶ A) (p : Spec B ⟶ X),
      E A (Spec.map u ≫ p) = Spec.map u ≫ E B p) : X ≅ Y := by
  let F (A : CommRingCat.{0}) := (E A : (Spec A ⟶ X) → (Spec A ⟶ Y))
  let G (A : CommRingCat.{0}) := ((E A).symm : (Spec A ⟶ Y) → (Spec A ⟶ X))
  have hG {A B : CommRingCat.{0}} (u : B ⟶ A) (p : Spec B ⟶ Y) :
      G A (Spec.map u ≫ p) = Spec.map u ≫ G B p := by
    apply (E A).injective
    change E A ((E A).symm (Spec.map u ≫ p)) =
      E A (Spec.map u ≫ (E B).symm p)
    rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
  refine ⟨affineTestMorphism F h, affineTestMorphism G hG, ?_, ?_⟩
  · let U := X.affineOpenCover
    apply U.openCover.hom_ext
    intro i
    change U.I₀ at i
    change U.f i ≫ (affineTestMorphism F h ≫ affineTestMorphism G hG) = U.f i ≫ 𝟙 X
    rw [← Category.assoc, affineTestMorphism_apply, affineTestMorphism_apply, Category.comp_id]
    exact (E (U.X i)).symm_apply_apply (U.f i)
  · let U := Y.affineOpenCover
    apply U.openCover.hom_ext
    intro i
    change U.I₀ at i
    change U.f i ≫ (affineTestMorphism G hG ≫ affineTestMorphism F h) = U.f i ≫ 𝟙 Y
    rw [← Category.assoc, affineTestMorphism_apply, affineTestMorphism_apply, Category.comp_id]
    exact (E (U.X i)).apply_symm_apply (U.f i)

theorem isoOfAffineTestEquiv_apply
    (E : ∀ A : CommRingCat.{0}, (Spec A ⟶ X) ≃ (Spec A ⟶ Y))
    (h : ∀ {A B : CommRingCat.{0}} (u : B ⟶ A) (p : Spec B ⟶ X),
      E A (Spec.map u ≫ p) = Spec.map u ≫ E B p)
    {A : CommRingCat.{0}} (p : Spec A ⟶ X) :
    p ≫ (isoOfAffineTestEquiv E h).hom = E A p :=
  affineTestMorphism_apply (fun A => E A) h p

/-- Compatibility of an affine-test equivalence with structure maps
gives an isomorphism over the common base. -/
theorem isoOfAffineTestEquiv_over {S : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    (E : ∀ A : CommRingCat.{0}, (Spec A ⟶ X) ≃ (Spec A ⟶ Y))
    (h : ∀ {A B : CommRingCat.{0}} (u : B ⟶ A) (p : Spec B ⟶ X),
      E A (Spec.map u ≫ p) = Spec.map u ≫ E B p)
    (hover : ∀ (A : CommRingCat.{0}) (p : Spec A ⟶ X), E A p ≫ y = p ≫ x) :
    (isoOfAffineTestEquiv E h).hom ≫ y = x := by
  let U := X.affineOpenCover
  apply U.openCover.hom_ext
  intro i
  change U.I₀ at i
  change U.f i ≫ ((isoOfAffineTestEquiv E h).hom ≫ y) = U.f i ≫ x
  rw [← Category.assoc, isoOfAffineTestEquiv_apply E h, hover]

end HilbertQuarter
