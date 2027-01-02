import PresentedQuotAffineEquivalence
import Mathlib.RingTheory.Flat.Basic

/-! # Comparing marked affine points after injective coefficient extension -/

noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme
open PolyModule QuotFunctor

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {m e n : ℕ}
    (j : A →ₐ[K] B) (hj : Function.Injective j)

include hj in
private theorem mem_of_coeff_mem_extend (W : Kernel A m e) [Module.Projective A (Target W)]
    (w : Free A m e) :
    Change.coeff j.toRingHom w ∈ Change.extend j.toRingHom W ↔ w ∈ W := by
  let _ : Algebra A B := j.toAlgebra
  have hinj : Function.Injective (fun x : Target W => (1 : B) ⊗ₜ[A] x) := by
    have ht := (Module.Flat.rTensor_preserves_injective_linearMap
      (M := Target W) (Algebra.linearMap A B) hj).comp (TensorProduct.lid A (Target W)).symm.injective
    intro x y h
    apply ht
    change (Algebra.linearMap A B).rTensor (Target W) ((TensorProduct.lid A (Target W)).symm x) =
      (Algebra.linearMap A B).rTensor (Target W) ((TensorProduct.lid A (Target W)).symm y)
    simpa only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
      Algebra.linearMap_apply, map_one] using h
  have hW : QuotPrincipal.actionKernel (quotientAction W) (quotientGenerators W) = W := by
    ext u
    rw [QuotPrincipal.mem_actionKernel, quotientRead, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective (QuotPrincipal.read (quotientAction W) (quotientGenerators W)) := by
    intro z
    obtain ⟨u, hu⟩ := W.mkQ_surjective z
    exact ⟨u, (quotientRead W u).trans hu⟩
  have hbase := quotientActionKernel_baseChange (B := B) _ _ hsurj
  rw [hW] at hbase
  change Change.coeff (algebraMap A B) w ∈ Change.extend (algebraMap A B) W ↔ _
  rw [← hbase, QuotPrincipal.mem_actionKernel, readBaseChange_coeff, quotientRead]
  rw [← TensorProduct.tmul_zero (R := A) (Target W) (1 : B), hinj.eq_iff, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

include hj in
/-- Injective coefficient extension detects equality of affine points
because the marked quotient is projective over the original coefficients. -/
theorem changeAffinePresentedPoint_injective (J : Ideal (Pol K m)) :
    Function.Injective (changeAffinePresentedPoint (e := e) (n := n) J j) := by
  intro f g h
  let E := affinePresentedQuotientEquiv (A := A) (e := e) (n := n) J
  let F := affinePresentedQuotientEquiv (A := B) (e := e) (n := n) J
  have hfg := congrArg (fun f => (F f).val) h
  change (F (changeAffinePresentedPoint J j f)).val =
    (F (changeAffinePresentedPoint J j g)).val at hfg
  rw [affinePresentedQuotientEquiv_natural, affinePresentedQuotientEquiv_natural] at hfg
  apply E.injective
  apply Subtype.ext
  let _ : Module.Projective A (Target (E f).val) := (E f).property.2.2.1
  let _ : Module.Projective A (Target (E g).val) := (E g).property.2.2.1
  ext w
  apply (mem_of_coeff_mem_extend j hj (E f).val w).symm.trans
  change Change.coeff j.toRingHom w ∈ _ ↔ w ∈ (E g).val
  rw [hfg]
  exact mem_of_coeff_mem_extend j hj (E g).val w

end HilbertQuarter.QuotScheme
