import AffineFreeKernelPullback
import PresentedQuotAffineLocalizedOpen
import PresentedQuotAffineSupport
import PresentedQuotRelativeFamily

/-! # Actual marked affine quotients on ambient principal opens -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.QuotScheme

open AffineSheafQuotient Overlap PolyModule SmoothJets

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
    (i : Index m e n) (J : Ideal (Pol K m)) (g : Pol K m)

local notation "S₀" => A ⊗[K] (Pol K m ⧸ J)
local notation "SR" => CommRingCat.of S₀
local notation "denom" => presentedPolynomialToTensor (A := A) J (MvPolynomial.map (algebraMap K A) g)

local instance : CommSemiring S₀ := (show CommRing S₀ from inferInstance).toCommSemiring

local instance : Semiring S₀ := (show CommRing S₀ from inferInstance).toRing.toSemiring

local instance : AddCommMonoid S₀ := (show AddCommGroup S₀ from inferInstance).toAddCommMonoid

local instance : AddCommMonoid (Fin e → S₀) :=
  (show AddCommGroup (Fin e → S₀) from inferInstance).toAddCommMonoid

local notation "f" => affineSheafLocalizationHom (A := A) J g
local notation "F" => Scheme.Modules.pullback (Spec.map f)

/-- For a test of a principal-support open, the finite support of its
affine quotient lies wholly in the corresponding ambient localization. -/
theorem affineSheafFamilySupport_subset_localization
    (u : AffinePresentedPoints (A := A) (e := e) (n := n) J)
    (hu : ∃ v : AffineTest.affine A ⟶
      (principalSupportOpen (e := e) (n := n) J g : Scheme),
      v ≫ (principalSupportOpen J g).ι = u.val) :
    Set.range (affineSheafFamilySupport J u) ⊆ (Spec.map f).opensRange := by
  rw [affineSheafLocalization_opensRange]
  rintro _ ⟨z, rfl⟩
  exact (affineTest_principalSupport_factor_iff_annihilator J u g).mp hu z

/-- The ambient extension of such a quotient is still carried by the
image of the principal localization in the ambient scheme. -/
theorem affineSheafFamilySupport_comp_subset_localization
    (u : AffinePresentedPoints (A := A) (e := e) (n := n) J)
    (hu : ∃ v : AffineTest.affine A ⟶
      (principalSupportOpen (e := e) (n := n) J g : Scheme),
      v ≫ (principalSupportOpen J g).ι = u.val)
    {X : Scheme.{0}} (j : Spec SR ⟶ X) [IsOpenImmersion j] :
    Set.range (affineSheafFamilySupport J u ≫ j) ⊆ (Spec.map f ≫ j).opensRange := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := affineSheafFamilySupport_subset_localization J g u hu ⟨x, rfl⟩
  exact ⟨y, congrArg j hy⟩

/-- On a normalized principal-support patch the sheaf pullback is marked
by the quotient by the localized polynomial kernel of that chart point. -/
theorem supportedKernel_marks_affineSheaf_pullback (p : PresentedChart i J →ₐ[K] A)
    (hp : IsUnit (p (principalSupportDet i J g))) :
    let U := presentedAffineMarkedFamily J (affinePresentedChartPoint i J p)
    let V := ofKernel (supportedKernel i J g p hp)
    ∃ a : (F).obj U.target ≅ V.target,
      (F).map U.hom ≫ a.hom = (freeTildePullback f e).hom ≫ V.hom := by
  rw [show supportedKernel i J g p hp = _ from supportedKernel_eq_affineSheaf_localization i J g p hp]
  exact pullback_ofFreeKernel f e _

/-- If an ambient marking restricts to the chart marking, its further
pullback to the principal ambient spectrum is given by the localized kernel. -/
theorem supportedKernel_marks_ambient_pullback (p : PresentedChart i J →ₐ[K] A)
    (hp : IsUnit (p (principalSupportDet i J g))) {X : Scheme.{0}} (j : Spec SR ⟶ X)
    [IsOpenImmersion j] {E Q : X.Modules} (v : E ⟶ Q)
    (b : E.restrict j ≅ tilde (ModuleCat.of SR (Fin e → SR)))
    (a : Q.restrict j ≅ (presentedAffineMarkedFamily J (affinePresentedChartPoint i J p)).target)
    (ha : (Scheme.Modules.restrictFunctor j).map v ≫ a.hom =
      b.hom ≫ (presentedAffineMarkedFamily J (affinePresentedChartPoint i J p)).hom) :
    let k := Spec.map f ≫ j
    let V := ofKernel (supportedKernel i J g p hp)
    let c := ((Scheme.Modules.pullbackComp (Spec.map f) j).app E).symm ≪≫
      (F).mapIso (((Scheme.Modules.restrictFunctorIsoPullback j).app E).symm ≪≫ b) ≪≫
        freeTildePullback f e
    ∃ d : (Scheme.Modules.pullback k).obj Q ≅ V.target,
      (Scheme.Modules.pullback k).map v ≫ d.hom = c.hom ≫ V.hom := by
  intro k V c
  let z := Scheme.Modules.restrictFunctorIsoPullback j
  let w := (Scheme.Modules.pullbackComp (Spec.map f) j).symm
  obtain ⟨a', h'⟩ := supportedKernel_marks_affineSheaf_pullback i J g p hp
  refine ⟨w.app Q ≪≫ (F).mapIso ((z.app Q).symm ≪≫ a) ≪≫ a', ?_⟩
  have hw := w.hom.naturality v
  have hz := z.inv.naturality v
  change (Scheme.Modules.pullback k).map v ≫ w.hom.app Q ≫
      (F).map (z.inv.app Q ≫ a.hom) ≫ a'.hom =
    (w.hom.app E ≫ (F).map (z.inv.app E ≫ b.hom) ≫ (freeTildePullback f e).hom) ≫ V.hom
  simp only [Category.assoc, Functor.comp_map] at hw ⊢
  rw [reassoc_of% hw, ← (F).map_comp_assoc, reassoc_of% hz, ha]
  simp only [Functor.map_comp, Category.assoc]
  rw [h']

/-- The marked ambient quotient restricted to the principal open recovers
the localized polynomial kernel with its transported affine frame. -/
theorem supportedKernel_marks_ambient_restriction (p : PresentedChart i J →ₐ[K] A)
    (hp : IsUnit (p (principalSupportDet i J g))) {X : Scheme.{0}} (j : Spec SR ⟶ X)
    [IsOpenImmersion j] {E Q : X.Modules} (v : E ⟶ Q)
    (b : E.restrict j ≅ tilde (ModuleCat.of SR (Fin e → SR)))
    (a : Q.restrict j ≅ (presentedAffineMarkedFamily J (affinePresentedChartPoint i J p)).target)
    (ha : (Scheme.Modules.restrictFunctor j).map v ≫ a.hom =
      b.hom ≫ (presentedAffineMarkedFamily J (affinePresentedChartPoint i J p)).hom) :
    let k := Spec.map f ≫ j
    let V := ofKernel (supportedKernel i J g p hp)
    let c := (Scheme.Modules.restrictFunctorIsoPullback k).app E ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map f) j).app E).symm ≪≫
      (F).mapIso (((Scheme.Modules.restrictFunctorIsoPullback j).app E).symm ≪≫ b) ≪≫
        freeTildePullback f e
    ∃ d : Q.restrict k ≅ V.target,
      (Scheme.Modules.restrictFunctor k).map v ≫ d.hom = c.hom ≫ V.hom := by
  intro k V c
  let t := Scheme.Modules.restrictFunctorIsoPullback k
  obtain ⟨d, hd⟩ := supportedKernel_marks_ambient_pullback i J g p hp j v b a ha
  refine ⟨t.app Q ≪≫ d, ?_⟩
  change (Scheme.Modules.restrictFunctor k).map v ≫ t.hom.app Q ≫ d.hom = _
  rw [reassoc_of% (t.hom.naturality v), hd]
  simp only [c, t, Iso.trans_hom, Category.assoc]
  rfl

end HilbertQuarter.QuotScheme
