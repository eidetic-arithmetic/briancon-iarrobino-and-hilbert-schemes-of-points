import MeshBasisGraphChart
import NormalizedBlockObstruction

/-! # An obstructed normalized chart from a graph in a polynomial module -/

noncomputable section
open scoped Classical BigOperators TensorProduct Cardinal
namespace HilbertQuarter.Mesh

open Algebra Box ChartRing ChartPoints MatrixChart Jets Monomial CoordinateChart Module MvPolynomial
attribute [local instance] varType

/-- A finite polynomial module whose block relations obstruct scalar jets
retains that obstruction after taking a graph quotient of its socle. -/
theorem blockGraphChart (K : Type) [Field K] {H M J B : Type} {m d a : ℕ}
    [AddCommGroup H] [Module K H] [Module.Finite K H]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [Module (MvPolynomial (Var m) K) M] [IsScalarTower K (MvPolynomial (Var m) K) M]
    [Fintype J] [DecidableEq J] [DecidableEq B]
    (block : J → B) (exponent : J → Var m →₀ ℕ)
    (hd : ∀ j, (exponent j).degree = d)
    (hu : ∀ j l, block j = block l → exponent j = exponent l → j = l)
    (p : (J → MvPolynomial (Var m) K) →ₗ[MvPolynomial (Var m) K] M)
    (hp : Function.Surjective p)
    (hrel : ∀ b, p (jetBlockRelation block exponent b) = 0)
    (cap : ℕ)
    (hcap : ∀ z ∈ (idealOfVars (Var m) K)^cap, ∀ x : M, z • x = 0)
    (f : H →ₗ[K] M) (hf : Function.Injective f)
    (hzero : ∀ r : Var m, ∀ z : H, (X r : MvPolynomial (Var m) K) • f z = 0)
    (ha : a ≤ finrank K H) :
    let b := finrank K H
    let n := finrank K M-a
    ∃ (L : Frame m (Fintype.card J)) (hL : Valid L n),
      let _ := colType L hL
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : Cell L → F),
        Normal L n true (ops L x) (generators L x) ∧
        Parameters.count K x = ((a*(b-a) : ℕ) : Cardinal) ∧
        (∀ f : Space L F →ₗ[F] JetAlgebra F (Var m) (d+1),
          (∀ j z, f (ops L x j z) = (X j : MvPolynomial (Var m) F) • f z) → ¬ Function.Surjective f) ∧
        ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) := by
  let b := finrank K H
  let E := Fintype.equivFin J
  let T := moduleCoordinates K M m
  let g := moduleGenerators E p
  have hg : Generates T g := moduleCoordinates_generates E p hp
  have hends : Ends T g := moduleCoordinates_ends g cap hcap
  obtain ⟨L,hL,x,R,hN,hR,hG,hCount,hDim⟩ :=
    basisGraphChart K (H := H) (M := M) T g
      (moduleCoordinates_commute (K := K) (M := M)) hg hends f hf hzero ha
  let _ := colType L hL
  refine ⟨L,hL,GraphField K (Fin a) (Fin (b-a)),inferInstance,inferInstance,x,hN,?_,?_,hDim⟩
  · have hupper := trdeg_le_of_injective (Algebra.adjoin K (Set.range x)).val Subtype.val_injective
    exact le_antisymm (hupper.trans_eq (graphField_trdeg K a (b-a))) hCount
  · intro g' hg'
    exact normalized_block_no_scalar_quotient E p _ _ hd hu hrel hN R hR hG g' hg'

end HilbertQuarter.Mesh
