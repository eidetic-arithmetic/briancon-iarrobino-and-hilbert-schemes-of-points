import MeshChartWordSpecialization
import MeshChartFirstLayer
import MeshPolynomialModule

/-! # The block obstruction on a prime chart closure -/

noncomputable section
open scoped Classical BigOperators TensorProduct
namespace HilbertQuarter.Mesh

open Box ChartRing ChartPoints MatrixChart Jets Monomial Module MvPolynomial
attribute [local instance] varType

private def monomialWord {m : ℕ} (a : Var m →₀ ℕ) : List (Var m) :=
  a.support.toList.flatMap fun i => List.replicate (a i) i

private theorem monomialWord_prod {F : Type} [CommRing F] {m : ℕ} (a : Var m →₀ ℕ) :
    ((monomialWord a).map (X : Var m → MvPolynomial (Var m) F)).prod = monomial a 1 := by
  have h (l : List (Var m)) :
      ((l.flatMap fun i => List.replicate (a i) i).map
        (X : Var m → MvPolynomial (Var m) F)).prod =
      (l.map fun i => (X i : MvPolynomial (Var m) F) ^ a i).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [List.flatMap_cons, List.map_replicate, List.prod_replicate, ih]
  rw [monomialWord, h, Finset.prod_map_toList, prod_X_pow_eq_monomial]

private theorem word_smul {F M : Type} [Field F] [AddCommGroup M]
    [Module F M] {m : ℕ} [Module (MvPolynomial (Var m) F) M]
    [IsScalarTower F (MvPolynomial (Var m) F) M] (z : M) (w : List (Var m)) :
    applyWord (moduleCoordinates F M m) z w =
      (w.map (X : Var m → MvPolynomial (Var m) F)).prod • z := by
  induction w with
  | nil => simp [applyWord]
  | cons i w ih => rw [applyWord, List.map_cons, List.prod_cons, mul_smul, ih]; rfl

variable {K J B : Type} [Field K] [Fintype J] [DecidableEq J] [DecidableEq B]
    {m e n d : ℕ} (L : Frame m e) [Finite (Col L)]
    (E : J ≃ Fin e) (block : J → B) (exp : J → Var m →₀ ℕ)

/-- The original homogeneous block relations as equations in the chart
entries over a test ring. -/
def BlockWordRelations {A : Type} [CommRing A] (x : Cell L → A) : Prop :=
  ∀ b : B, ∑ j ∈ Finset.univ.filter (fun j => block j = b),
      applyWord (ops L x) (generators L x (E j)) (monomialWord (exp j)) = 0

omit [DecidableEq J] in
/-- Fixed block equations that hold at a chart point also hold through any
specialization of its coefficient algebra. -/
theorem blockWordRelations_specialize {A F G : Type} [CommRing A] [CommRing F] [CommRing G]
    [Algebra K A] [Algebra K F] [Algebra K G] (hL : Valid L n)
    (j : A →ₐ[K] G) (hj : Function.Injective j) (f : A →ₐ[K] F)
    (x : Cell L → A) (hr : BlockWordRelations L E block exp (j ∘ x)) :
    BlockWordRelations L E block exp (f ∘ x) := by
  have hmap {D : Type} [CommRing D] [Algebra K D] (φ : A →ₐ[K] D) (b : B) :
      φ ∘ (∑ k ∈ Finset.univ.filter (fun k => block k = b),
        applyWord (ops L x) (generators L x (E k)) (monomialWord (exp k))) =
      ∑ k ∈ Finset.univ.filter (fun k => block k = b),
        applyWord (ops L (φ ∘ x)) (generators L (φ ∘ x) (E k)) (monomialWord (exp k)) := by
    funext c
    simp only [Function.comp_apply, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => congrFun
      (chart_word_map L hL φ x (E k) (monomialWord (exp k))) c
  intro b
  rw [← hmap]
  have hzero : (∑ k ∈ Finset.univ.filter (fun k => block k = b),
        applyWord (ops L x) (generators L x (E k)) (monomialWord (exp k))) = 0 := by
    funext c
    apply hj
    have h := congrFun ((hmap j b).trans (hr b)) c
    simpa using h
  rw [hzero]
  funext c
  exact f.map_zero

/-- A comparison from the original block presentation transfers each block
relation to a polynomial equation on the normalized chart entries. -/
theorem blockWordRelations_of_comparison {M F : Type} [Field F] [Algebra K F]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial (Var m) K) M]
    [IsScalarTower K (MvPolynomial (Var m) K) M]
    (p : (J → MvPolynomial (Var m) K) →ₗ[MvPolynomial (Var m) K] M)
    (hp : ∀ b, p (jetBlockRelation block exp b) = 0) (x : Cell L → F)
    (R : (F ⊗[K] M) →ₗ[F] Space L F)
    (hR : ∀ i z, R ((moduleCoordinates K M m i).baseChange F z) = ops L x i (R z))
    (hG : ∀ j, R ((1 : F) ⊗ₜ[K] moduleGenerators E p j) = generators L x j) :
    BlockWordRelations L E block exp x := by
  let q : M →ₗ[K] Space L F := (R.restrictScalars K).comp (TensorProduct.mk K F M 1)
  have hw (j : Fin e) (w : List (Var m)) :
      q (applyWord (moduleCoordinates K M m) (moduleGenerators E p j) w) =
        applyWord (ops L x) (generators L x j) w := by
    induction w with
    | nil => exact hG j
    | cons i w ih =>
      rw [applyWord, applyWord, ← ih]
      change R ((1 : F) ⊗ₜ[K] moduleCoordinates K M m i
        (applyWord (moduleCoordinates K M m) (moduleGenerators E p j) w)) = _
      rw [← LinearMap.baseChange_tmul, hR]
      rfl
  have heq (j : J) : q ((monomial (exp j) 1 : MvPolynomial (Var m) K) • p (Pi.single j 1)) =
      applyWord (ops L x) (generators L x (E j)) (monomialWord (exp j)) := by
    have hgen : moduleGenerators E p (E j) = p (Pi.single j 1) := by
      unfold moduleGenerators
      rw [Equiv.symm_apply_apply]
      congr 1
      funext k
      by_cases hk : k = j <;> simp [hk]
    rw [← hgen, ← monomialWord_prod, ← word_smul, hw]
  intro b
  have h := congrArg q (hp b)
  simpa only [jetBlockRelation, map_sum, map_smul, map_zero, heq] using h

/-- The preserved block equations prevent a scalar quotient at depth
`d+1` over the specialized residue field itself. -/
theorem blockWordRelations_no_scalar {F : Type} [Field F] {x : Cell L → F}
    (hx : Normal L n true (ops L x) (generators L x))
    (hr : BlockWordRelations L E block exp x)
    (hd : ∀ j, (exp j).degree = d)
    (hu : ∀ j k, block j = block k → exp j = exp k → j = k) :
    let _ := chartPolynomialModule L hx
    ∀ (f : Space L F →ₗ[MvPolynomial (Var m) F] JetAlgebra F (Var m) (d+1)),
      ¬ Function.Surjective f := by
  let _ := chartPolynomialModule L hx
  let _ := chartPolynomialModule_scalarTower L hx
  let q := chartMarkedPresentation L hx E
  have hcoord : moduleCoordinates F (Space L F) m = ops L x := by
    funext i
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (PolyModule.rep_X (ops L x) hx.1 i) z
  have hword (j : J) : q ((monomial (exp j) 1 : MvPolynomial (Var m) F) • Pi.single j 1) =
      applyWord (ops L x) (generators L x (E j)) (monomialWord (exp j)) := by
    unfold q
    rw [map_smul, chartMarkedPresentation_generator L hx E j,
      ← monomialWord_prod, ← word_smul, hcoord]
  have hq : ∀ b, q (jetBlockRelation block exp b) = 0 := by
    intro b
    simpa only [jetBlockRelation, map_sum, hword] using hr b
  exact jet_block_no_surjection block exp q (chartMarkedPresentation_surjective L hx E) hd hu hq

end HilbertQuarter.Mesh
