import PresentedQuotAffineSheaf
import PresentedQuotPrincipalKernel

/-! # Localizing the marked affine sheaf quotient on a normalized chart -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.QuotScheme

open AffineTest AffineSheafQuotient Overlap PolyModule SmoothJets

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
    (i : Index m e n) (J : Ideal (Pol K m)) (g : Pol K m)

local notation "S" => A ⊗[K] (Pol K m ⧸ J)
local notation "T" => LocalizedTest J g A
local notation "M" => ModuleCat.of (CommRingCat.of S) (Fin e → S)

local instance : Semiring S := (show CommRing S from inferInstance).toRing.toSemiring

local instance : AddCommMonoid S := (show AddCommGroup S from inferInstance).toAddCommMonoid

local instance : AddCommMonoid (Fin e → S) :=
  (show AddCommGroup (Fin e → S) from inferInstance).toAddCommMonoid

/-- The localization map from the actual tensor-product ambient algebra,
in the polynomial presentation of the principal localization. -/
def affineSheafLocalizationMap : S →ₐ[A] T :=
  (IsScalarTower.toAlgHom A (PresentedTest (A := A) J) T).comp
    (presentedBaseChange (A := A) J).toAlgHom

/-- A normalized chart point regarded as an affine test map over the base. -/
def affinePresentedChartPoint (p : PresentedChart i J →ₐ[K] A) :
    AffinePresentedPoints (A := A) (e := e) (n := n) J :=
  ⟨presentedChartMap J i p, presentedChartMap_base J i p⟩

/-- The marked polynomial kernel of the affine test obtained from a normalized
chart is the chart's original kernel. -/
theorem affinePresentedChartPoint_kernel (p : PresentedChart i J →ₐ[K] A) :
    (affinePresentedQuotientEquiv J (affinePresentedChartPoint i J p)).val =
      presentedPolynomialKernel i J p := by
  apply affineKernel_unique J
    (affinePresentedQuotientEquiv_realizes J (affinePresentedChartPoint i J p))
  intro x
  let j := IsScalarTower.toAlgHom K A (Localization.Away (1 : A))
  refine ⟨1, by simp, i, j.comp p, ?_, (presentedKernel_comp J i p j).symm⟩
  change inclusion (1 : A) ≫ presentedChartMap J i p = presentedChartMap J i (j.comp p)
  unfold inclusion presentedChartMap spec
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- On a normalized chart with unit support determinant, the localized
kernel is the span of the coordinatewise images of the affine sheaf kernel. -/
theorem supportedKernel_eq_affineSheaf_localization (p : PresentedChart i J →ₐ[K] A)
    (hp : IsUnit (p (principalSupportDet i J g))) :
    supportedKernel i J g p hp = Submodule.span T
      (QuotPrincipal.vectors (affineSheafLocalizationMap (A := A) J g) ''
        (kernelEquiv M (presentedAffineSheafPoints J (affinePresentedChartPoint i J p)).val :
          Set (Fin e → S))) := by
  let : RingHomSurjective (presentedPolynomialToTensor (A := A) J).toRingHom :=
    ⟨(presentedBaseChange (A := A) J).symm.surjective.comp Ideal.Quotient.mk_surjective⟩
  rw [supportedKernel_span, presentedAffineSheafPoints_kernel, affinePresentedChartPoint_kernel,
    Submodule.map_coe, Set.image_image]
  apply congrArg (Submodule.span T)
  apply congrArg (fun f : Free A m e → (Fin e → T) =>
    f '' (presentedPolynomialKernel i J p : Set (Free A m e)))
  funext w j
  let loc := IsScalarTower.toAlgHom A (PresentedTest (A := A) J) T
  let E := presentedBaseChange (A := A) J
  change loc (Ideal.Quotient.mk _ (w j)) = loc (E (E.symm (Ideal.Quotient.mk _ (w j))))
  rw [AlgEquiv.apply_symm_apply]

end HilbertQuarter.QuotScheme
