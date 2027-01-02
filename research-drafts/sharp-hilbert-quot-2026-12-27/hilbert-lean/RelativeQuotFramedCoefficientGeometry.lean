import PresentedQuotAffineSheaf
import RelativeQuotFramedAffineBaseChange

/-! # The morphisms of actual ambient schemes under coefficient change -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme

open AffineTest PolyModule SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    {X : Scheme.{0}} (q : X ⟶ affine K) (j : B →ₐ[K] C)

local notation "b" => Spec.map (CommRingCat.ofHom j.toRingHom)
local notation "sB" => Spec.algebraMap K B
local notation "sC" => Spec.algebraMap K C
local notation "pB" => pullback.fst sB q
local notation "pC" => pullback.fst sC q
local notation "πB" => pullback.snd sB q
local notation "πC" => pullback.snd sC q

private theorem spec_coeff_over : b ≫ sB = sC := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact j.comp_algebraMap

/-- The morphism of base-changed ambient schemes for an affine change of coefficients. -/
def relativeCoeffAmbientMap : pullback sC q ⟶ pullback sB q :=
  pullback.lift (pC ≫ b) πC (by rw [Category.assoc, spec_coeff_over, pullback.condition])

@[reassoc]
theorem relativeCoeffAmbientMap_fst : relativeCoeffAmbientMap q j ≫ pB = pC ≫ b := by
  unfold relativeCoeffAmbientMap
  rw [pullback.lift_fst]

@[reassoc]
theorem relativeCoeffAmbientMap_snd : relativeCoeffAmbientMap q j ≫ πB = πC := by
  unfold relativeCoeffAmbientMap
  rw [pullback.lift_snd]

/-- The square with the affine coefficient map is cartesian. -/
theorem relativeCoeffAmbientMap_isPullback : IsPullback (relativeCoeffAmbientMap q j) pC pB b := by
  have H : IsPullback (relativeCoeffAmbientMap q j ≫ πB) pC q (b ≫ sB) := by
    rw [relativeCoeffAmbientMap_snd, spec_coeff_over]
    exact (IsPullback.of_hasPullback sC q).flip
  exact H.of_right (relativeCoeffAmbientMap_fst q j) (IsPullback.of_hasPullback sB q).flip

instance relativeCoeffAmbientMap_isOpenImmersion [IsOpenImmersion b] :
    IsOpenImmersion (relativeCoeffAmbientMap q j) :=
  MorphismProperty.of_isPullback (relativeCoeffAmbientMap_isPullback q j).flip inferInstance

variable {m : ℕ} (J : Ideal (Pol K m))

/-- The induced ring map on the affine tensor-spectrum chart. -/
def framedCoefficientHom :
    CommRingCat.of (B ⊗[K] (Pol K m ⧸ J)) ⟶ CommRingCat.of (C ⊗[K] (Pol K m ⧸ J)) :=
  CommRingCat.ofHom (coefficientMap (S := Pol K m ⧸ J) j).toRingHom

namespace FramedModel

variable {r e : ℕ} {N : X.Modules} (A : FramedModel (q := q) N r e)

local notation "S" => Pol K A.a ⧸ A.J
local notation "g" => Spec.map (framedCoefficientHom j A.J)
local notation "iB" => A.baseChangeAmbientMap B
local notation "iC" => A.baseChangeAmbientMap C
local notation "vB" => A.baseChangeAmbientRight B
local notation "vC" => A.baseChangeAmbientRight C
local notation "t" => relativeCoeffAmbientMap q j

@[reassoc]
theorem affineCoefficientMap_over : g ≫ Spec.algebraMap B (B ⊗[K] S) =
    Spec.algebraMap C (C ⊗[K] S) ≫ b := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (coefficientMap j : B ⊗[K] S →ₐ[K] C ⊗[K] S) ((x : B) ⊗ₜ[K] (1 : S)) = (j x) ⊗ₜ[K] (1 : S)
  simp [coefficientMap]

@[reassoc]
theorem affineCoefficientMap_right : g ≫ vB = vC := by
  unfold baseChangeAmbientRight spec
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (coefficientMap j : B ⊗[K] S →ₐ[K] C ⊗[K] S) ((1 : B) ⊗ₜ[K] x) = (1 : C) ⊗ₜ[K] x
  simp [coefficientMap]

/-- The same affine chart before and after coefficient change is a
commutative square in the actual ambient schemes. -/
@[reassoc]
theorem baseChangeAmbientMap_coefficient : g ≫ iB = iC ≫ t := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeAmbientMap_over, Category.assoc, relativeCoeffAmbientMap_fst,
      baseChangeAmbientMap_over_assoc, affineCoefficientMap_over]
  · rw [Category.assoc, baseChangeAmbientMap_comp_snd, Category.assoc, relativeCoeffAmbientMap_snd,
      baseChangeAmbientMap_comp_snd, affineCoefficientMap_right_assoc]

/-- The change of coefficients on a framed ambient open is cartesian. -/
theorem baseChangeAmbientMap_coefficient_isPullback : IsPullback g iC iB t := by
  have H : IsPullback (g ≫ vB) iC A.map (t ≫ πB) := by
    rw [affineCoefficientMap_right, relativeCoeffAmbientMap_snd]
    exact (A.baseChangeAmbient_isPullback C).flip
  exact H.of_right (A.baseChangeAmbientMap_coefficient q j)
    (A.baseChangeAmbient_isPullback B).flip

end FramedModel
end HilbertQuarter.QuotScheme
