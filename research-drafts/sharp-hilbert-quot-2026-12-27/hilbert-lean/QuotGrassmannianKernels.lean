import PresentedQuotientEquations
import Mathlib.RingTheory.Grassmannian

/-! # The Grassmannian of quotients as the zero-action Quot scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme
open AffineTest Monomial PolyModule QuotFunctor

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {b q : ℕ}

/-- The polynomial relation forcing the sole ambient variable to act as zero. -/
def grassmannianIdeal (K : Type) [CommRing K] : Ideal (Pol K 0) :=
  Ideal.span {MvPolynomial.X Var.last}

/-- The Grassmannian scheme of rank-`q` quotients of the fixed rank-`b` vector space. -/
def grassmannianScheme (K : Type) [Field K] (b q : ℕ) : Scheme :=
  (presentedConditions (e := b) (n := q) (grassmannianIdeal K)).cutScheme

/-- Its structure morphism to the ground field. -/
def grassmannianBase (K : Type) [Field K] (b q : ℕ) : grassmannianScheme K b q ⟶ affine K :=
  (presentedConditions (e := b) (n := q) (grassmannianIdeal K)).cutBase

private theorem grassmannianIdeal_eq_ker (R : Type) [CommRing R] :
    grassmannianIdeal R = RingHom.ker (constantCoeff : Pol R 0 →+* R) := by
  apply le_antisymm
  · rw [grassmannianIdeal, Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change constantCoeff (X Var.last : Pol R 0) = 0
    exact constantCoeff_X R Var.last
  · intro f hf
    change constantCoeff f = 0 at hf
    have h (p : Pol R 0) : p - C (constantCoeff p) ∈ grassmannianIdeal R := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p r hp hr =>
        simpa only [map_add, sub_add_sub_comm] using (grassmannianIdeal R).add_mem hp hr
      | mul_X p j _ =>
        cases j
        rw [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    simpa only [hf, map_zero, sub_zero] using h f

/-- Evaluation of a marked polynomial vector at zero in the coefficient extension
of the marked ground vector space. -/
def grassmannianEvaluate :
    Free A 0 b →ₛₗ[(constantCoeff : Pol A 0 →+* A)] (A ⊗[K] (Fin b → K)) where
  toFun f := (TensorProduct.piScalarRight K A A (Fin b)).symm (fun i => constantCoeff (f i))
  map_add' f g := by
    rw [← map_add]
    congr 1
  map_smul' a f := by
    rw [← map_smul]
    congr 1
    funext i
    exact map_mul constantCoeff a (f i)

instance grassmannianConstantCoeffSurjective : RingHomSurjective (constantCoeff : Pol A 0 →+* A) :=
  ⟨fun a => ⟨C a, constantCoeff_C (Var 0) a⟩⟩

private theorem grassmannianEvaluate_surjective :
    Function.Surjective (grassmannianEvaluate (K := K) (A := A) (b := b)) := by
  intro y
  refine ⟨fun i => C ((TensorProduct.piScalarRight K A A (Fin b)) y i), ?_⟩
  change (TensorProduct.piScalarRight K A A (Fin b)).symm
    (fun i => constantCoeff (C ((TensorProduct.piScalarRight K A A (Fin b)) y i))) = y
  simp only [constantCoeff_C, LinearEquiv.symm_apply_apply]

private theorem grassmannianEvaluate_zero_iff (x : Free A 0 b) :
    grassmannianEvaluate (K := K) x = 0 ↔ ∀ i, x i ∈ grassmannianIdeal A := by
  change (TensorProduct.piScalarRight K A A (Fin b)).symm (fun i => constantCoeff (x i)) = 0 ↔ _
  rw [← map_zero (TensorProduct.piScalarRight K A A (Fin b)).symm,
    (TensorProduct.piScalarRight K A A (Fin b)).symm.injective.eq_iff]
  simp only [grassmannianIdeal_eq_ker, RingHom.mem_ker, funext_iff, Pi.zero_apply]

private theorem grassmannian_relations_iff (W : Kernel A 0 b) :
    (∀ r ∈ grassmannianIdeal K, ∀ j : Fin b, MvPolynomial.map (algebraMap K A) r •
      gen A 0 b j ∈ W) ↔
    (grassmannianEvaluate (K := K)).ker ≤ W := by
  constructor
  · intro h x hx
    have hx' := (grassmannianEvaluate_zero_iff (K := K) x).mp hx
    rw [← (gen A 0 b).sum_repr x]
    refine W.sum_mem (fun j _ => ?_)
    have hj : (MvPolynomial.X Var.last : Pol A 0) • gen A 0 b j ∈ W := by
      simpa only [MvPolynomial.map_X] using h _ (Ideal.subset_span (Set.mem_singleton _)) j
    have ht : (gen A 0 b).repr x j ∈ grassmannianIdeal A := by
      simpa only [Pi.basisFun_repr] using hx' j
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp ht
    rw [ha, mul_comm, mul_smul]
    exact W.smul_mem a hj
  · intro h r hr j
    apply h
    change grassmannianEvaluate (K := K) (MvPolynomial.map (algebraMap K A) r • gen A 0 b j) = 0
    have hx : constantCoeff r = 0 := by
      rwa [grassmannianIdeal_eq_ker, RingHom.mem_ker] at hr
    rw [LinearMap.map_smulₛₗ, constantCoeff_map, hx, map_zero, zero_smul]

private def grassmannianEvaluateLinear :
    Free A 0 b →ₗ[A] (A ⊗[K] (Fin b → K)) where
  toFun := grassmannianEvaluate (K := K)
  map_add' := map_add _
  map_smul' a x := by
    rw [← algebraMap_smul (Pol A 0) a x, LinearMap.map_smulₛₗ,
      MvPolynomial.algebraMap_eq, constantCoeff_C]
    rfl

private def grassmannianQuotientEquiv (W : Kernel A 0 b)
    (hW : (grassmannianEvaluate (K := K)).ker ≤ W) :
    Target W ≃ₗ[A] ((A ⊗[K] (Fin b → K)) ⧸ W.map (grassmannianEvaluate (K := K))) := by
  let V := W.map (grassmannianEvaluate (K := K))
  let f := V.mkQ.comp (grassmannianEvaluateLinear (K := K))
  have hker : f.ker = W.restrictScalars A := by
    ext x
    rw [LinearMap.mem_ker]
    change V.mkQ (grassmannianEvaluate (K := K) x) = 0 ↔ x ∈ W
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change x ∈ V.comap (grassmannianEvaluate (K := K)) ↔ x ∈ W
    rw [Submodule.comap_map_eq, sup_eq_left.mpr hW]
  have hf : Function.Surjective f :=
    V.mkQ_surjective.comp (grassmannianEvaluate_surjective (K := K))
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)

/-- Marked polynomial kernels with zero action and finite projective quotient of constant rank. -/
def GrassmannianPolynomialKernels (K A : Type) [Field K] [CommRing A] [Algebra K A] (b q : ℕ) :=
  {W : Kernel A 0 b //
    (∀ r ∈ grassmannianIdeal K, ∀ j : Fin b, MvPolynomial.map (algebraMap K A) r • gen A 0 b j ∈ W) ∧
      Module.Finite A (Target W) ∧ Module.Projective A (Target W) ∧
      ∀ p : PrimeSpectrum A,
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] Target W) = q}

/-- Evaluation at zero identifies the polynomial kernels with Grassmannian kernels. -/
def grassmannianKernelEquiv :
    GrassmannianPolynomialKernels K A b q ≃
      Module.Grassmannian A (A ⊗[K] (Fin b → K)) q where
  toFun W := by
    let hW := (grassmannian_relations_iff (K := K) W.val).mp W.property.1
    let E := grassmannianQuotientEquiv W.val hW
    let := W.property.2.1
    let := W.property.2.2.1
    exact {
      toSubmodule := W.val.map (grassmannianEvaluate (K := K))
      finite_quotient := Module.Finite.equiv E
      projective_quotient := Module.Projective.of_equiv' E
      rankAtStalk_eq := fun p => by
        rw [← congrFun (Module.rankAtStalk_eq_of_equiv E) p, Module.rankAtStalk_eq]
        exact W.property.2.2.2 p }
  invFun V := by
    let W := V.toSubmodule.comap (grassmannianEvaluate (K := K))
    have hW : (grassmannianEvaluate (K := K)).ker ≤ W := Submodule.comap_mono bot_le
    have h : W.map (grassmannianEvaluate (K := K)) = V.toSubmodule :=
      Submodule.map_comap_eq_of_surjective (grassmannianEvaluate_surjective (K := K)) V.toSubmodule
    let E := (grassmannianQuotientEquiv W hW).trans (Submodule.quotEquivOfEq _ _ h)
    let hfin : Module.Finite A (Target W) := Module.Finite.equiv E.symm
    let hproj : Module.Projective A (Target W) := Module.Projective.of_equiv' E.symm
    exact ⟨W, (grassmannian_relations_iff (K := K) W).mpr hW, hfin, hproj, fun p => by
        rw [← Module.rankAtStalk_eq, congrFun (Module.rankAtStalk_eq_of_equiv E) p]
        exact V.rankAtStalk_eq p⟩
  left_inv W := by
    apply Subtype.ext
    change (W.val.map (grassmannianEvaluate (K := K))).comap (grassmannianEvaluate (K := K)) = W.val
    rw [Submodule.comap_map_eq,
      sup_eq_left.mpr ((grassmannian_relations_iff (K := K) W.val).mp W.property.1)]
  right_inv V := Module.Grassmannian.ext
    (Submodule.map_comap_eq_of_surjective (grassmannianEvaluate_surjective (K := K)) V.toSubmodule)

end HilbertQuarter.QuotScheme
