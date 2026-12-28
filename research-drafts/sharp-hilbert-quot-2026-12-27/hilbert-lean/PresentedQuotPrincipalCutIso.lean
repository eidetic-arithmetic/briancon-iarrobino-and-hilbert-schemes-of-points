import PresentedQuotPrincipalCut
import PresentedQuotPrincipalCocycle

/-! # Isomorphism of the two principal basis cuts -/

noncomputable section
set_option maxRecDepth 1500
set_option maxHeartbeats 500000
open scoped Classical
namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotPrincipal SmoothJets
open AlgebraicGeometry CategoryTheory Opposite

variable {K : Type} [Field K] {m m' e n : ℕ}
    {J : Ideal (Pol K m)} {g : Pol K m} {I : Ideal (Pol K m')} {t : Pol K m'}
    (i : Index m e n) (j : Index m' e n)
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)

local notation "d₁" => principalTransitionDet i j F G
local notation "d₂" => principalTransitionDet j i F.symm (principalInverseFrame F G)
local notation "C₁" => Localization.Away d₁
local notation "C₂" => Localization.Away d₂
local notation "E₁" => principalTransitionPoints (A := C₁) i j F G
local notation "E₂" => principalTransitionPoints (A := C₂) i j F G

private theorem inverseDet_iff {A : Type} [CommRing A] [Algebra K A]
    (q : SupportedChart j I t →ₐ[K] A) :
    IsUnit (q d₂) ↔ Function.Bijective (localizedBasisMap i J g
      ((principalTransitionKernel F G).symm (principalSupportKernels j I t q).val)) := by
  rw [principalTransitionKernel_symm F G]
  exact principalTransitionDet_iff j i F.symm (principalInverseFrame F G) q

private abbrev p₁ : PrincipalTransitionSource i j F G C₁ :=
  principalTransitionUniversalPoint i j F G

private def p₂ : PrincipalTransitionTarget i j F G C₂ := by
  let q := IsScalarTower.toAlgHom K (SupportedChart j I t) C₂
  exact ⟨q, (inverseDet_iff i j F G q).mp (IsLocalization.Away.algebraMap_isUnit d₂)⟩

private def forward :
    C₂ →ₐ[K] C₁ :=
  let q := E₁ (p₁ i j F G)
  awaySection d₂ q.val ((inverseDet_iff i j F G q.val).mpr q.property)

private def backward :
    C₁ →ₐ[K] C₂ :=
  let p := (E₂).symm (p₂ i j F G)
  awaySection d₁ p.val ((principalTransitionDet_iff i j F G p.val).mpr p.property)

private theorem forward_eval (x : SupportedChart j I t) :
    forward i j F G (algebraMap _ C₂ x) = (E₁ (p₁ i j F G)).val x :=
  awaySection_algebraMap _ _ _ _

private theorem backward_eval (x : SupportedChart i J g) :
    backward i j F G (algebraMap _ C₁ x) = ((E₂).symm (p₂ i j F G)).val x :=
  awaySection_algebraMap _ _ _ _

private theorem backward_baseChange :
    principalTransitionSource_baseChange i j F G (p₁ i j F G) (backward i j F G) =
      (E₂).symm (p₂ i j F G) := by
  apply Subtype.ext
  apply AlgHom.ext
  intro x
  exact backward_eval i j F G x

private theorem forward_comp_p₂ :
    (forward i j F G).comp (p₂ i j F G).val = (E₁ (p₁ i j F G)).val :=
  AlgHom.ext (forward_eval i j F G)

private theorem backward_forward :
    (backward i j F G).comp (forward i j F G) = AlgHom.id K C₂ := by
  have hn := principalTransitionPoints_natural i j F G (p₁ i j F G) (backward i j F G)
  have hc := congrArg (fun p : PrincipalTransitionSource i j F G C₂ => (E₂ p).val)
    (backward_baseChange i j F G)
  have he := congrArg Subtype.val ((E₂).apply_symm_apply (p₂ i j F G))
  have hcomp : (backward i j F G).comp (E₁ (p₁ i j F G)).val = (p₂ i j F G).val :=
    hn.symm.trans (hc.trans he)
  apply IsLocalization.algHom_ext (Submonoid.powers d₂)
  change (backward i j F G).comp ((forward i j F G).comp (p₂ i j F G).val) = (p₂ i j F G).val
  exact (congrArg (backward i j F G).comp (forward_comp_p₂ i j F G)).trans hcomp

private theorem forward_baseChange :
    principalTransitionSource_baseChange i j F G ((E₂).symm (p₂ i j F G)) (forward i j F G) =
      p₁ i j F G := by
  apply (E₁).injective
  apply Subtype.ext
  have hn := principalTransitionPoints_natural i j F G ((E₂).symm (p₂ i j F G)) (forward i j F G)
  have he := congrArg Subtype.val ((E₂).apply_symm_apply (p₂ i j F G))
  exact hn.trans ((congrArg (forward i j F G).comp he).trans (forward_comp_p₂ i j F G))

private theorem forward_backward :
    (forward i j F G).comp (backward i j F G) = AlgHom.id K C₁ := by
  have hc := backward_baseChange i j F G
  have hb : (backward i j F G).comp (p₁ i j F G).val = ((E₂).symm (p₂ i j F G)).val :=
    congrArg Subtype.val hc
  have he : (forward i j F G).comp ((E₂).symm (p₂ i j F G)).val = (p₁ i j F G).val :=
    congrArg Subtype.val (forward_baseChange i j F G)
  apply IsLocalization.algHom_ext (Submonoid.powers d₁)
  change (forward i j F G).comp ((backward i j F G).comp (p₁ i j F G).val) = (p₁ i j F G).val
  exact (congrArg (forward i j F G).comp hb).trans he

/-- The two basis cuts have canonically isomorphic coordinate algebras. -/
def principalTransitionCutAlgebraEquiv : C₂ ≃ₐ[K] C₁ :=
  AlgEquiv.ofAlgHom (forward i j F G) (backward i j F G)
    (forward_backward i j F G) (backward_forward i j F G)

/-- The two principal normalized chart overlaps are isomorphic as schemes. -/
def principalTransitionCutIso : AffineTest.basic d₁ ≅ AffineTest.basic d₂ :=
  Scheme.Spec.mapIso (principalTransitionCutAlgebraEquiv i j F G).toRingEquiv.toCommRingCatIso.op

/-- Restricting the overlap isomorphism to the target support chart gives
the normalized transition morphism. -/
theorem principalTransitionCutIso_hom :
    (principalTransitionCutIso i j F G).hom ≫ AffineTest.inclusion d₂ =
      principalTransitionMorphism i j F G := by
  change Scheme.Spec.map (CommRingCat.ofHom (forward i j F G).toRingHom).op ≫
    Scheme.Spec.map (CommRingCat.ofHom (algebraMap (SupportedChart j I t) C₂)).op = _
  rw [← Functor.map_comp]
  apply congrArg (fun f : CommRingCat.of (SupportedChart j I t) ⟶ CommRingCat.of C₁ =>
    Scheme.Spec.map f.op)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact forward_eval i j F G x

instance principalTransitionMorphism_open : IsOpenImmersion (principalTransitionMorphism i j F G) := by
  rw [← principalTransitionCutIso_hom]
  infer_instance

end HilbertQuarter.QuotScheme
