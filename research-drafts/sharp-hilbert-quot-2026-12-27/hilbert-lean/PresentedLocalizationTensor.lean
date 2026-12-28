import PresentedQuotPrincipalKernel
import Mathlib.RingTheory.Localization.BaseChange

/-! # Base change of the presented principal ambient algebra -/

noncomputable section
open scoped TensorProduct
namespace HilbertQuarter.QuotScheme
open PolyModule SmoothJets

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {m : ℕ} (J : Ideal (Pol K m)) (g : Pol K m)

/-- The coordinate ring of the principal open over the original field. -/
abbrev PrincipalAmbient := Localization.Away (Ideal.Quotient.mk J g)

private theorem presentedBaseChange_denominator :
    presentedBaseChange (A := A) J ((1 : A) ⊗ₜ[K] Ideal.Quotient.mk J g) =
      presentedDenominator (A := A) J g := by
  rw [presentedBaseChange_tmul, one_smul]
  rfl

private theorem presentedBaseChange_powers :
    (Submonoid.powers ((1 : A) ⊗ₜ[K] Ideal.Quotient.mk J g)).map (presentedBaseChange (A := A) J) =
      Submonoid.powers (presentedDenominator (A := A) J g) := by
  rw [Submonoid.map_powers, presentedBaseChange_denominator]

/-- The principal ambient algebra over a test algebra is the actual
base change of the principal ambient algebra over the field. -/
def principalAmbientTensor : A ⊗[K] PrincipalAmbient J g ≃ₐ[A] LocalizedTest J g A :=
  (IsLocalization.Away.tensorProductEquivTMulRight K A (Ideal.Quotient.mk J g) (PrincipalAmbient J g)).trans
    (IsLocalization.algEquivOfAlgEquiv (A := A)
      (M := Submonoid.powers ((1 : A) ⊗ₜ[K] Ideal.Quotient.mk J g))
      (T := Submonoid.powers (presentedDenominator (A := A) J g))
      (Localization.Away ((1 : A) ⊗ₜ[K] Ideal.Quotient.mk J g)) (LocalizedTest J g A)
      (presentedBaseChange (A := A) J) (presentedBaseChange_powers (A := A) J g))

@[simp] theorem principalAmbientTensor_tmul (a : A) (p : Pol K m) :
    principalAmbientTensor J g (a ⊗ₜ[K] algebraMap (Pol K m ⧸ J) (PrincipalAmbient J g)
      (Ideal.Quotient.mk J p)) =
      localizedPolynomialMap J g (a • MvPolynomial.map (algebraMap K A) p) := by
  unfold principalAmbientTensor
  rw [AlgEquiv.trans_apply, IsLocalization.Away.tensorProductEquivTMulRight_tmul,
    IsLocalization.algEquivOfAlgEquiv_eq, presentedBaseChange_tmul]
  rfl

private theorem localizedTestCoefficient_algebraMap (f : A →ₐ[K] B) (a : A) :
    localizedTestCoefficient J g f (algebraMap A (LocalizedTest J g A) a) =
      algebraMap B (LocalizedTest J g B) (f a) := by
  rw [← (localizedPolynomialMap (A := A) J g).commutes a, localizedTestCoefficient_polynomial]
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq]
  exact (localizedPolynomialMap (A := B) J g).commutes (f a)

/-- The identification with the localized test ring commutes with every
map of test algebras, including nonflat maps. -/
theorem principalAmbientTensor_natural (f : A →ₐ[K] B) (w : A ⊗[K] PrincipalAmbient J g) :
    localizedTestCoefficient J g f (principalAmbientTensor J g w) =
      principalAmbientTensor J g (coefficientMap (S := PrincipalAmbient J g) f w) := by
  let F := (localizedTestCoefficient J g f).comp ((principalAmbientTensor (A := A) J g).toAlgHom.restrictScalars K)
  let G := ((principalAmbientTensor (A := B) J g).toAlgHom.restrictScalars K).comp
    (coefficientMap (S := PrincipalAmbient J g) f)
  change F w = G w
  have h : F = G := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      change localizedTestCoefficient J g f (principalAmbientTensor J g (a ⊗ₜ[K] (1 : PrincipalAmbient J g))) =
        principalAmbientTensor J g (coefficientMap f (a ⊗ₜ[K] (1 : PrincipalAmbient J g)))
      rw [show coefficientMap f (a ⊗ₜ[K] (1 : PrincipalAmbient J g)) = (f a) ⊗ₜ[K] (1 : PrincipalAmbient J g)
        by simp [coefficientMap]]
      change localizedTestCoefficient J g f (principalAmbientTensor J g (algebraMap A _ a)) =
        principalAmbientTensor J g (algebraMap B _ (f a))
      rw [AlgEquiv.commutes, AlgEquiv.commutes, localizedTestCoefficient_algebraMap]
    · apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk J g))
      apply RingHom.ext
      intro a
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
      change localizedTestCoefficient J g f (principalAmbientTensor J g ((1 : A) ⊗ₜ[K]
        algebraMap (Pol K m ⧸ J) (PrincipalAmbient J g) (Ideal.Quotient.mk J p))) =
        principalAmbientTensor J g (coefficientMap f ((1 : A) ⊗ₜ[K]
          algebraMap (Pol K m ⧸ J) (PrincipalAmbient J g) (Ideal.Quotient.mk J p)))
      rw [show coefficientMap f ((1 : A) ⊗ₜ[K] algebraMap (Pol K m ⧸ J) (PrincipalAmbient J g)
        (Ideal.Quotient.mk J p)) = (1 : B) ⊗ₜ[K] algebraMap (Pol K m ⧸ J) (PrincipalAmbient J g)
        (Ideal.Quotient.mk J p) by simp [coefficientMap]]
      rw [principalAmbientTensor_tmul, principalAmbientTensor_tmul, one_smul, one_smul,
        localizedTestCoefficient_polynomial, MvPolynomial.map_map]
      exact congrArg (fun h : K →+* B => localizedPolynomialMap J g (MvPolynomial.map h p))
        f.comp_algebraMap
  exact AlgHom.congr_fun h w

end HilbertQuarter.QuotScheme
