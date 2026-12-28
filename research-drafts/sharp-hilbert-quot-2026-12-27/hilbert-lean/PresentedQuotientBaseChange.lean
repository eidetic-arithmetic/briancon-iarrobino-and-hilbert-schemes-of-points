import PunctualJetCharts

/-! # Extending the coefficients of a presented algebra -/
noncomputable section
open scoped TensorProduct
namespace HilbertQuarter.SmoothJets

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {ι : Type*}

abbrev presentedIdeal (J : Ideal (MvPolynomial ι K)) :=
  Ideal.map (MvPolynomial.map (algebraMap K A)) J

private theorem composePolynomialTensor :
    (MvPolynomial.algebraTensorAlgEquiv (σ := ι) K A).toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := K) (A := A)).toRingHom =
        MvPolynomial.map (algebraMap K A) := by
  apply RingHom.ext
  intro p
  change MvPolynomial.algebraTensorAlgEquiv K A (1 ⊗ₜ p) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul,one_smul]

def presentedBaseChange (J : Ideal (MvPolynomial ι K)) :
    A ⊗[K] (MvPolynomial ι K ⧸ J) ≃ₐ[A] (MvPolynomial ι A ⧸ presentedIdeal (A := A) J) := by
  let E := MvPolynomial.algebraTensorAlgEquiv (σ := ι) K A
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := K) A (MvPolynomial ι K) A J).trans
    (Ideal.quotientEquivAlg _ _ E ?_)
  change Ideal.map (MvPolynomial.map (algebraMap K A)) J =
    Ideal.map E.toAlgHom.toRingHom (Ideal.map
      (Algebra.TensorProduct.includeRight (R := K) (A := A)).toRingHom J)
  rw [Ideal.map_map,show E.toAlgHom.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := K) (A := A)).toRingHom =
        MvPolynomial.map (algebraMap K A) from composePolynomialTensor]

theorem presentedBaseChange_tmul (J : Ideal (MvPolynomial ι K)) (a : A) (p : MvPolynomial ι K) :
    presentedBaseChange (A := A) J (a ⊗ₜ (Ideal.Quotient.mk J p)) =
      Ideal.Quotient.mk _ (a • MvPolynomial.map (algebraMap K A) p) := by
  unfold presentedBaseChange
  rw [AlgEquiv.trans_apply,Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul,
    Ideal.quotientEquivAlg_mk,MvPolynomial.algebraTensorAlgEquiv_tmul]

end HilbertQuarter.SmoothJets
