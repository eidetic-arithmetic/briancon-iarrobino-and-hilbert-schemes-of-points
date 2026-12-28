import ChartPoints
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Specialization of fixed word comparisons on a normalized chart -/

noncomputable section
open scoped Classical BigOperators TensorProduct
namespace HilbertQuarter.Mesh

open ChartRing ChartPoints MatrixChart Jets Monomial Module
attribute [local instance] varType

section ChartWords

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {m e n : ℕ} (L : Frame m e) [Finite (Col L)] (hL : Valid L n)
    (f : A →ₐ[K] B) (x : Cell L → A)

include hL in
private theorem chart_ops_map (i : Var m) (z : Space L A) :
    f ∘ ops L x i z = ops L (f ∘ x) i (f ∘ z) := by
  funext c
  simp only [Function.comp_apply, ChartPoints.apply_ops L hL, map_list_sum, List.map_map,
    Function.comp_def, map_mul]

include hL in
/-- Word expressions commute with coefficient change over arbitrary test algebras. -/
theorem chart_word_map (j : Fin e) (w : List (Var m)) :
    f ∘ applyWord (ops L x) (generators L x j) w =
      applyWord (ops L (f ∘ x)) (generators L (f ∘ x) j) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [applyWord, applyWord, chart_ops_map L hL, ih]

end ChartWords

section FixedComparison

variable {K A B N : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [AddCommGroup N] [Module K N]
    {m e n : ℕ} (L : Frame m e) [Finite (Col L)] (hL : Valid L n)
    (S : Var m → Module.End K N) (g : Fin e → N)

private def fixedWordMap : Space L A →ₗ[A] A ⊗[K] N :=
  (basis L A).constr A fun a => (1 : A) ⊗ₜ[K] applyWord S (g a.val.2) (word a.val.1)

omit hL in
private theorem fixedWordMap_apply [Fintype (Col L)] (y : Space L A) :
    fixedWordMap (A := A) L S g y =
      ∑ a : Col L, y a ⊗ₜ[K] applyWord S (g a.val.2) (word a.val.1) := by
  simp only [fixedWordMap, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
    Pi.basisFun_repr]
  exact Finset.sum_congr rfl fun a _ => (TensorProduct.tmul_eq_smul_one_tmul (y a) _).symm

omit hL in
private theorem fixedWordMap_map (f : A →ₐ[K] B) (y : Space L A) :
    f.toLinearMap.rTensor N (fixedWordMap L S g y) = fixedWordMap L S g (f ∘ y) := by
  let _ := Fintype.ofFinite (Col L)
  simp only [fixedWordMap_apply, map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    Function.comp_apply]

omit hL in
private theorem fixedWordMap_eq {x : Cell L → A} {p : Bool}
    (hn : Normal L n p (ops L x) (generators L x))
    (q : Space L A →ₗ[A] A ⊗[K] N)
    (hq : ∀ i z, q (ops L x i z) = (S i).baseChange A (q z))
    (hg : ∀ j, q (generators L x j) = (1 : A) ⊗ₜ[K] g j) :
    fixedWordMap L S g = q := by
  have hw (j : Fin e) (w : List (Var m)) :
      q (applyWord (ops L x) (generators L x j) w) =
        (1 : A) ⊗ₜ[K] applyWord S (g j) w := by
    induction w with
    | nil => exact hg j
    | cons i w ih => rw [applyWord, hq, ih, LinearMap.baseChange_tmul, applyWord]
  apply (basis L A).ext
  intro a
  rw [fixedWordMap, Module.Basis.constr_basis, ← hn.2.1 a, hw]

omit [Finite (Col L)] in
private theorem tensor_coeff_action (f : A →ₐ[K] B) (i : Var m) (z : A ⊗[K] N) :
    f.toLinearMap.rTensor N ((S i).baseChange A z) =
      (S i).baseChange B (f.toLinearMap.rTensor N z) := by
  induction z using TensorProduct.inductionOn <;>
    simp_all only [map_add, LinearMap.baseChange_tmul, LinearMap.rTensor_tmul]

include hL in
/-- A marked comparison to a fixed module is determined by the chart's
word basis. Its equations descend from an injective coefficient extension
and specialize over any test algebra. -/
theorem fixedWordComparison_specializes {G : Type} [CommRing G] [Algebra K G]
    (j : A →ₐ[K] G) (hj : Function.Injective j) (f : A →ₐ[K] B)
    (x : Cell L → A) {p : Bool}
    (hn : Normal L n p (ops L (j ∘ x)) (generators L (j ∘ x)))
    (q : Space L G →ₗ[G] G ⊗[K] N)
    (hq : ∀ i z, q (ops L (j ∘ x) i z) = (S i).baseChange G (q z))
    (hg : ∀ l, q (generators L (j ∘ x) l) = (1 : G) ⊗ₜ[K] g l) :
    ∃ Q : Space L B →ₗ[B] B ⊗[K] N,
      (∀ i z, Q (ops L (f ∘ x) i z) = (S i).baseChange B (Q z)) ∧
      (∀ l, Q (generators L (f ∘ x) l) = (1 : B) ⊗ₜ[K] g l) := by
  let QA := fixedWordMap (A := A) L S g
  let QB := fixedWordMap (A := B) L S g
  have hj' := Module.Flat.rTensor_preserves_injective_linearMap (M := N) j.toLinearMap hj
  have heq := fixedWordMap_eq L S g hn q hq hg
  have hc (i : Var m) (z : Space L A) : QA (ops L x i z) = (S i).baseChange A (QA z) := by
    apply hj'
    change j.toLinearMap.rTensor N (fixedWordMap L S g (ops L x i z)) =
      j.toLinearMap.rTensor N ((S i).baseChange A (fixedWordMap L S g z))
    rw [tensor_coeff_action S, fixedWordMap_map, fixedWordMap_map, chart_ops_map L hL, heq, hq]
  have hm (l : Fin e) : QA (generators L x l) = (1 : A) ⊗ₜ[K] g l := by
    apply hj'
    change j.toLinearMap.rTensor N (fixedWordMap L S g (generators L x l)) = _
    rw [fixedWordMap_map, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
    change fixedWordMap L S g (generators L (j ∘ x) l) = _
    rw [heq, hg]
  refine ⟨QB, ?_, ?_⟩
  · intro i
    suffices hh : (QB.comp (ops L (f ∘ x) i)) = ((S i).baseChange B).comp QB from
      DFunLike.congr_fun hh
    apply (basis L B).ext
    intro a
    have hb : f ∘ basis L A a = basis L B a := by
      funext z
      classical
      simp [ChartPoints.basis, Pi.single_apply]
    have h := congrArg (f.toLinearMap.rTensor N) (hc i (basis L A a))
    change f.toLinearMap.rTensor N (fixedWordMap L S g (ops L x i (basis L A a))) =
      f.toLinearMap.rTensor N ((S i).baseChange A (fixedWordMap L S g (basis L A a))) at h
    rw [tensor_coeff_action S, fixedWordMap_map, fixedWordMap_map, chart_ops_map L hL, hb] at h
    exact h
  · intro l
    have h := congrArg (f.toLinearMap.rTensor N) (hm l)
    change f.toLinearMap.rTensor N (fixedWordMap L S g (generators L x l)) = _ at h
    rw [fixedWordMap_map, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h
    exact h

end FixedComparison
end HilbertQuarter.Mesh
