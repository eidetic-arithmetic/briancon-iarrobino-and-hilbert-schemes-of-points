import PresentedQuotientTensor
import PresentedQuotientCharts
import PresentedQuotPrincipal
import QuotSupportOverlap

/-! # The normalized chart representation over the actual tensor-product ring -/

noncomputable section
open scoped Classical TensorProduct

namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints MatrixChart Monomial Overlap PolyModule QuotFunctor SmoothJets

variable {K F : Type} [Field K] [Field F] [Algebra K F] {m e n : ℕ}
    (i : Index m e n) (J : Ideal (Pol K m)) (p : PresentedChart i J →ₐ[K] F)

abbrev actualChartPoint := (presentedConditions J).cutRealize i p

abbrev actualTensorKernel := (presentedTensorPoints J (actualChartPoint i J p)).val

/-- The normalized matrix action of the actual base-changed affine algebra. -/
def presentedTensorAction : F ⊗[K] (Pol K m ⧸ J) →ₐ[F] Module.End F (Space i.L F) :=
  (presentedAction i J p).comp (presentedBaseChange (A := F) J).toAlgHom

theorem presentedTensorAction_polynomial (a : Pol F m) :
    presentedTensorAction i J p (polynomialToTensor J a) = presentedPolynomialAction i J p a := by
  simp [presentedTensorAction,polynomialToTensor]

theorem polynomialToTensor_surjective : Function.Surjective (polynomialToTensor (F := F) J) :=
  (presentedBaseChange (A := F) J).symm.surjective.comp Ideal.Quotient.mk_surjective

/-- The normalized coordinate space is the actual tensor-product quotient,
with multiplication by every element of the ambient algebra intertwined. -/
theorem exists_presentedTensorChartEquiv :
    ∃ E : Space i.L F ≃ₗ[F] ((Fin e → F ⊗[K] (Pol K m ⧸ J)) ⧸ actualTensorKernel i J p),
      ∀ a z, E (presentedTensorAction i J p a z) = a • E z := by
  let q := polynomialToTensor (F := F) J
  let W := actualTensorKernel i J p
  let a := actualChartPoint i J p
  let M := points K F i.L i.h false (presentedUnderlying i J p)
  let ρ := PolyModule.read (ops i.L M.val) M.property.1 (generators i.L M.val)
  let L : Free F m e →ₗ[F] Fin e → F ⊗[K] (Pol K m ⧸ J) := {
    toFun v j := q (v j)
    map_add' v w := funext fun j => map_add q (v j) (w j)
    map_smul' c v := funext fun j => map_smul q c (v j) }
  let R := (W.mkQ.restrictScalars F).comp L
  have hR : Function.Surjective R := W.mkQ_surjective.comp (by
    intro z
    choose u hu using fun j => polynomialToTensor_surjective (F := F) J (z j)
    exact ⟨u,funext hu⟩)
  have hρ : Function.Surjective ρ := fun z =>
    ⟨sectionMap i.L F z, QuotFunctor.split i.L _ _ M.property z⟩
  have hker : LinearMap.ker ρ = LinearMap.ker R := by
    ext w
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change ρ w = 0 ↔ W.mkQ (L w) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change ρ w = 0 ↔ (fun j => polynomialToTensor J (w j)) ∈ (presentedTensorPoints J a).val
    rw [polynomial_tensor_mem, fieldPoint_eq K false F _ i (presentedUnderlying i J p)
      (presentedRealize_forget J i p).symm]
    rfl
  let E₀ := ρ.quotKerEquivOfSurjective hρ
  let E₁ := R.quotKerEquivOfSurjective hR
  let E := E₀.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans E₁)
  have hread (w : Free F m e) : E (ρ w) = R w := by
    let z := (LinearMap.ker ρ).mkQ w
    have hz : E₀ z = ρ w := rfl
    rw [← hz]
    change E₁ ((Submodule.quotEquivOfEq _ _ hker) (E₀.symm (E₀ z))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨E,?_⟩
  intro a z
  obtain ⟨w,rfl⟩ := hρ z
  obtain ⟨b,rfl⟩ := polynomialToTensor_surjective (F := F) J a
  rw [presentedTensorAction_polynomial]
  change E (PolyModule.rep (ops i.L M.val) M.property.1 b (ρ w)) = q b • E (ρ w)
  rw [← PolyModule.read_smul]
  change E (ρ (b • w)) = q b • E (ρ w)
  rw [hread,hread]
  change W.mkQ (L (b • w)) = q b • W.mkQ (L w)
  rw [← map_smul]
  congr 1
  funext j
  exact map_mul q b (w j)

/-- A presented coordinate translated by its value at the marked point. -/
def presentedCoordinateShift (x : F ⊗[K] (Pol K m ⧸ J) →ₐ[F] F) (j : Var m) :
    F ⊗[K] (Pol K m ⧸ J) :=
  let a : F ⊗[K] (Pol K m ⧸ J) := polynomialToTensor J (MvPolynomial.X j)
  a - (x a ⊗ₜ[K] (1 : Pol K m ⧸ J))

section Coordinates

open Jets Matrix MvPolynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- The multiplication matrices in the specified normalized basis. -/
def presentedCoordinateMatrix (p : PresentedChart i J →ₐ[K] A) (j : Var m) :
    Matrix (Col i.L) (Col i.L) A :=
  (presentedPolynomialAction i J p (X j)).toMatrix'

theorem presentedCoordinateMatrix_mulVec (p : PresentedChart i J →ₐ[K] A)
    (j : Var m) (z : Space i.L A) :
    presentedCoordinateMatrix i J p j *ᵥ z = presentedPolynomialAction i J p (X j) z :=
  LinearMap.toMatrix'_mulVec _ _

/-- Evaluating the coefficients of a normalized matrix is the matrix of
the normalized action after changing the coefficient algebra. -/
theorem presentedCoordinateMatrix_natural (p : PresentedChart i J →ₐ[K] A)
    (k : A →ₐ[K] B) (j : Var m) :
    (presentedCoordinateMatrix i J p j).map k = presentedCoordinateMatrix i J (k.comp p) j := by
  ext c d
  have h := presentedPolynomialAction_natural i J p k (X j)
    (Pi.single d (1 : A) : Space i.L A)
  have hv : (k ∘ (Pi.single d (1 : A) : Space i.L A)) = (Pi.single d (1 : B) : Space i.L B) := by
    funext a
    by_cases ha : a = d
    · subst a
      simp only [Function.comp_apply,Pi.single_eq_same,map_one]
    · simp only [Function.comp_apply,Pi.single_eq_of_ne ha,map_zero]
  rw [MvPolynomial.map_X,hv] at h
  simpa only [presentedCoordinateMatrix,Matrix.map_apply,LinearMap.toMatrix'_apply,
    Pi.basisFun_apply,Function.comp_apply] using congrFun h c

end Coordinates
end HilbertQuarter.QuotScheme
