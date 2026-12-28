import PresentedQuotientPoints
import SmoothKernelDescent

/-! # Natural field points over the tensor-product affine algebra -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical TensorProduct
namespace HilbertQuarter.QuotScheme
open AffineTest FieldPointDimension SmoothJets ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotFunctor

variable {K F G : Type} [Field K] [Field F] [Field G]
  [Algebra K F] [Algebra K G] {m e n : ℕ} (J : Ideal (Pol K m))

section Transport

variable {H R S : Type} [Field H] [CommRing R] [CommRing S] [Algebra H R] [Algebra H S]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private def coordinateEquiv (c : R ≃ₐ[H] S) (e : ℕ) :
    (Fin e → R) ≃ₛₗ[(c.toRingEquiv : R →+* S)] (Fin e → S) where
  toFun u a := c (u a)
  invFun u a := c.symm (u a)
  left_inv u := by funext a; simp
  right_inv u := by funext a; simp
  map_add' u v := by funext a; simp
  map_smul' r u := by funext a; exact c.map_mul r (u a)

private abbrev finiteKernels (H R : Type) [Field H] [CommRing R] [Algebra H R] (e n : ℕ) :=
  {V : Submodule R (Fin e → R) //
    Module.Finite H ((Fin e → R) ⧸ V) ∧ Module.finrank H ((Fin e → R) ⧸ V) = n}

private def transportKernels (c : R ≃ₐ[H] S) (e n : ℕ) :
    finiteKernels H R e n ≃ finiteKernels H S e n :=
  (Submodule.orderIsoMapComap (coordinateEquiv c e)).toEquiv.subtypeEquiv (fun V => by
    let E := quotientBaseLinearEquiv c (coordinateEquiv c e) V
    exact and_congr ⟨fun h => by let _ := h; exact Module.Finite.equiv E,
      fun h => by let _ := h; exact Module.Finite.equiv E.symm⟩
      (by rw [E.finrank_eq]; rfl))

end Transport

/-- The represented kernels are those on the tensor product of the
given affine algebra with the test field. -/
def presentedTensorPoints :
    FieldPointDimension.Points (presentedConditions (e := e) (n := n) J).cutBase F ≃
      finiteKernels F (F ⊗[K] (Pol K m ⧸ J)) e n :=
  (presentedFieldPoints J).trans (transportKernels (presentedBaseChange (A := F) J).symm e n)

/-- Reduce a chart polynomial in the actual base-changed affine algebra. -/
def polynomialToTensor : Pol F m →ₐ[F] F ⊗[K] (Pol K m ⧸ J) :=
  (presentedBaseChange (A := F) J).symm.toAlgHom.comp (Ideal.Quotient.mkₐ F (fiberIdeal J))

@[simp] theorem polynomialToTensor_X (j : Var m) :
    polynomialToTensor (F := F) J (MvPolynomial.X j) =
      (1:F) ⊗ₜ[K] (Ideal.Quotient.mk J (MvPolynomial.X j)) := by
  apply (presentedBaseChange (A := F) J).injective
  change (presentedBaseChange (A := F) J) ((presentedBaseChange (A := F) J).symm
    (Ideal.Quotient.mk _ (MvPolynomial.X j))) = _
  rw [AlgEquiv.apply_symm_apply,presentedBaseChange_tmul,one_smul,MvPolynomial.map_X]

theorem polynomialToTensor_natural (j : F →ₐ[K] G) (p : Pol F m) :
    coefficientMap (S := Pol K m ⧸ J) j (polynomialToTensor J p) =
      polynomialToTensor J (MvPolynomial.map j.toRingHom p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,← MvPolynomial.algebraMap_eq,← MvPolynomial.algebraMap_eq,
      AlgHom.commutes,AlgHom.commutes]
    rfl
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p x hx =>
    simp only [map_mul,MvPolynomial.map_X,polynomialToTensor_X,hx]
    simp [coefficientMap]

private abbrev pointKernel
    (a : FieldPointDimension.Points (presentedConditions (e := e) (n := n) J).cutBase F) :=
  (fieldPoint K false F ((presentedConditions J).forgetPoint a)).val

private theorem pointKernel_natural (j : F →ₐ[K] G)
    (a : FieldPointDimension.Points (presentedConditions (e := e) (n := n) J).cutBase F) :
    pointKernel J (changeField j a) = Change.extend j.toRingHom (pointKernel J a) := by
  let D := presentedConditions (e := e) (n := n) J
  obtain ⟨i,f,hf⟩ := QuotScheme.factor K false F (D.forgetPoint a)
  have hnew : realize K false i (j.comp f) = (D.forgetPoint (changeField j a)).val := by
    calc
      _ = spec j.toRingHom ≫ realize K false i f := by
        unfold realize spec
        rw [← Category.assoc,← Spec.map_comp]
        rfl
      _ = _ := by
        rw [hf]
        change spec j.toRingHom ≫ (a.val ≫ D.cutForget) =
          (spec j.toRingHom ≫ a.val) ≫ D.cutForget
        exact (Category.assoc _ _ _).symm
  unfold pointKernel
  rw [fieldPoint_eq K false G _ i _ hnew, fieldPoint_eq K false F _ i _ hf]
  exact Change.natural i.L i.h false j f

/-- Testing a polynomial vector in the actual tensor-product kernel is
equivalent to testing it in the polynomial kernel of the chart. -/
theorem polynomial_tensor_mem
    (a : FieldPointDimension.Points (presentedConditions (e := e) (n := n) J).cutBase F)
    (v : Free F m e) :
    (fun k => polynomialToTensor J (v k)) ∈ (presentedTensorPoints J a).val ↔
      v ∈ (fieldPoint K false F ((presentedConditions J).forgetPoint a)).val := by
  let f := reduceSupport (e := e) (fiberIdeal (F := F) J)
  let c := (presentedBaseChange (A := F) J).symm
  let _ := RingHomInvPair.of_ringEquiv c.toRingEquiv
  let _ := RingHomInvPair.of_ringEquiv_symm c.toRingEquiv
  let E := coordinateEquiv (H := F) (R := fiberRing (F := F) J)
    (S := F ⊗[K] (Pol K m ⧸ J)) c e
  let W := pointKernel J a
  have hW := ((presentedPolynomialPoints J) a).property
  change (fiberIdeal (F := F) J • ⊤ : Kernel F m e) ≤ W at hW
  change v ∈ Submodule.comap f (Submodule.comap E.toLinearMap
    (Submodule.map E.toLinearMap (Submodule.map f W))) ↔ _
  rw [Submodule.comap_map_eq_of_injective E.injective,Submodule.comap_map_eq,ker_reduceSupport,
    sup_eq_left.mpr hW]

/-- Extension of the actual scheme point sends the tensor-product kernel
to the span of its extended coefficient vectors. -/
theorem presentedTensorPoints_natural (j : F →ₐ[K] G)
    (a : FieldPointDimension.Points (presentedConditions (e := e) (n := n) J).cutBase F) :
    (presentedTensorPoints J (changeField j a)).val.restrictScalars G =
      Submodule.span G (coefficientVector (S := Pol K m ⧸ J) j '' (presentedTensorPoints J a).val) := by
  let W := (presentedTensorPoints J a).val
  let V := (presentedTensorPoints J (changeField j a)).val
  let _ : Module.Finite F ((Fin e → F ⊗[K] (Pol K m ⧸ J)) ⧸ W) :=
    (presentedTensorPoints J a).property.1
  let _ : Module.Finite G ((Fin e → G ⊗[K] (Pol K m ⧸ J)) ⧸ V) :=
    (presentedTensorPoints J (changeField j a)).property.1
  have hW := (presentedTensorPoints J a).property.2
  have hV := (presentedTensorPoints J (changeField j a)).property.2
  let EW := Submodule.Quotient.restrictScalarsEquiv F W
  let EV := Submodule.Quotient.restrictScalarsEquiv G V
  let : Module.Finite F ((Fin e → F ⊗[K] (Pol K m ⧸ J)) ⧸ W.restrictScalars F) :=
    Module.Finite.equiv EW.symm
  let : Module.Finite G ((Fin e → G ⊗[K] (Pol K m ⧸ J)) ⧸ V.restrictScalars G) :=
    Module.Finite.equiv EV.symm
  have hd := (EV.finrank_eq.trans hV).trans (EW.finrank_eq.trans hW).symm
  refine (span_image_eq_of_finrank (coefficientVector j) (span_coefficientVector j)
    (W.restrictScalars F) (V.restrictScalars G) ?_ hd).symm
  intro v hv
  have hs : Function.Surjective (polynomialToTensor (F := F) J) :=
    (presentedBaseChange (A := F) J).symm.surjective.comp Ideal.Quotient.mk_surjective
  choose u hu using fun k => hs (v k)
  have he : (fun k => polynomialToTensor J (u k)) = v := funext hu
  have hU := (polynomial_tensor_mem J a u).mp (he.symm ▸ hv)
  have hcoeff : coefficientVector (S := Pol K m ⧸ J) j v =
      fun k => polynomialToTensor J (Change.coeff j.toRingHom u k) := by
    funext k
    change coefficientMap j (v k) = polynomialToTensor J (MvPolynomial.map j.toRingHom (u k))
    rw [← hu k,polynomialToTensor_natural]
  change coefficientVector j v ∈ (presentedTensorPoints J (changeField j a)).val
  rw [hcoeff]
  apply (polynomial_tensor_mem J (changeField j a) _).mpr
  change Change.coeff j.toRingHom u ∈ pointKernel J (changeField j a)
  rw [pointKernel_natural]
  exact Submodule.subset_span ⟨u,hU,rfl⟩

end HilbertQuarter.QuotScheme
