import PresentedQuotAffineLocalizedKernel

/-! # The actual principal open of a tensor-product affine ambient -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.QuotScheme

open AffineSheafQuotient Overlap PolyModule SmoothJets

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m : ℕ}
    (J : Ideal (Pol K m)) (g : Pol K m)

local notation "S₀" => A ⊗[K] (Pol K m ⧸ J)
local notation "T₀" => LocalizedTest J g A
local notation "SR" => CommRingCat.of S₀
local notation "denom" => presentedPolynomialToTensor (A := A) J (MvPolynomial.map (algebraMap K A) g)

local instance : CommSemiring S₀ := (show CommRing S₀ from inferInstance).toCommSemiring

local instance : Semiring S₀ := (show CommRing S₀ from inferInstance).toRing.toSemiring

local instance : AddCommMonoid S₀ := (show AddCommGroup S₀ from inferInstance).toAddCommMonoid

/-- The coordinate ring map of the principal localization, bundled for `Spec`. -/
def affineSheafLocalizationHom : SR ⟶ CommRingCat.of T₀ := by
  exact CommRingCat.ofHom (affineSheafLocalizationMap (A := A) J g).toRingHom

local notation "f" => affineSheafLocalizationHom (A := A) J g

private theorem affineSheafLocalization_isAway :
    let := (affineSheafLocalizationMap (A := A) J g).toRingHom.toAlgebra
    IsLocalization.Away denom T₀ := by
  let := (affineSheafLocalizationMap (A := A) J g).toRingHom.toAlgebra
  let E := presentedBaseChange (A := A) J
  have hdenom : E denom = presentedDenominator (A := A) J g := E.apply_symm_apply _
  exact IsLocalization.of_ringEquiv_left E.toRingEquiv
    (M₁ := Submonoid.powers (presentedDenominator (A := A) J g))
    (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers hdenom) (fun _ => rfl)

/-- The polynomial localization of the tensor-product affine ambient
indeed gives an open immersion of schemes. -/
instance affineSheafLocalization_isOpenImmersion : IsOpenImmersion (Spec.map f) := by
  let := (affineSheafLocalizationMap (A := A) J g).toRingHom.toAlgebra
  let : IsLocalization.Away denom T₀ := affineSheafLocalization_isAway J g
  exact IsOpenImmersion.of_isLocalization (R := S₀) (S := T₀) denom

/-- The spectrum of the polynomial localization is exactly the expected
principal open of the actual tensor-product affine ambient. -/
theorem affineSheafLocalization_opensRange :
    (Spec.map f).opensRange = PrimeSpectrum.basicOpen denom := by
  let := (affineSheafLocalizationMap (A := A) J g).toRingHom.toAlgebra
  let : IsLocalization.Away denom T₀ := affineSheafLocalization_isAway J g
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (R := S₀) T₀ denom

end HilbertQuarter.QuotScheme
