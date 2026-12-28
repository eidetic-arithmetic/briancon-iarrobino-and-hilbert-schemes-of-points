import ChartRank
import ParameterField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Recovering coefficients in a marked graph from its normalized chart -/

noncomputable section
open scoped Classical
namespace HilbertQuarter.Parameters
open Matrix

/-- An injective matrix system over a subfield uniquely determines its
solution over the same subfield, even when read over an extension. -/
theorem graph_solution_descends {E F I J : Type} [Field E] [Field F] [Fintype I] [Fintype J]
    (f : E →+* F) (A : Matrix I J E) (b : I → E) (u : J → F)
    (hi : Function.Injective (A.map f).mulVec)
    (hu : A.map f *ᵥ u = f ∘ b) : ∃ v : J → E, u = f ∘ v := by
  classical
  have hA : Function.Injective A.mulVec := by
    intro v w h
    have he := hi (show (A.map f) *ᵥ (f ∘ v) = (A.map f) *ᵥ (f ∘ w) from by
      funext i
      rw [← f.map_mulVec,← f.map_mulVec,h])
    exact funext (fun j => f.injective (congrFun he j))
  obtain ⟨g,hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  let G := LinearMap.toMatrix' g
  have hGA : G*A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' g)).comp (Matrix.toLin' A) = LinearMap.id
    rw [Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
    exact hg
  have hMap : G.map f*A.map f = 1 := by
    rw [← Matrix.map_mul (f := f),hGA]
    exact Matrix.map_one f f.map_zero f.map_one
  refine ⟨G *ᵥ b,?_⟩
  have hsol := congrArg (fun w => G.map f *ᵥ w) hu
  change G.map f *ᵥ (A.map f *ᵥ u) = G.map f *ᵥ (f ∘ b) at hsol
  rw [Matrix.mulVec_mulVec,hMap,one_mulVec] at hsol
  exact hsol.trans (funext (fun j => (f.map_mulVec G b j).symm))

/-- In graph coordinates, the independent surviving columns of a chart
recover every coefficient of a killed relation over its field of definition. -/
theorem graph_coefficients_mem {K F I J A : Type} [Field K] [Field F] [Algebra K F]
    [Fintype I] [Fintype J] (E : IntermediateField K F)
    (T : Matrix I J F) (v : A → I → F) (x : A → J → F)
    (hT : ∀ i j, T i j ∈ E) (hv : ∀ a i, v a i ∈ E)
    (hi : Function.Injective T.mulVec) (hx : ∀ a, T *ᵥ x a = v a) : ∀ a j, x a j ∈ E := by
  intro a j
  let T₀ : Matrix I J E := fun i j => ⟨T i j,hT i j⟩
  let v₀ : I → E := fun i => ⟨v a i,hv a i⟩
  have hmat : T₀.map E.subtype = T := rfl
  obtain ⟨q,hq⟩ := graph_solution_descends (E.subtype : E →+* F) T₀ v₀ (x a)
    (hmat.symm ▸ hi) (hmat.symm ▸ hx a)
  rw [hq]
  exact (q j).property

end HilbertQuarter.Parameters

namespace HilbertQuarter.ChartRank
open ChartRing ChartPoints MatrixChart Jets Matrix
open scoped Cardinal
attribute [local instance] varType

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {m e n : ℕ} {L : Frame m e} [Finite (Col L)]

omit [Finite (Col L)] in
private theorem eval_mem_chartField (x : Cell L → F) (p : MvPolynomial (Cell L) K) :
    MvPolynomial.aeval x p ∈ Parameters.generated K x := by
  let E := Parameters.generated K x
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using E.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul,MvPolynomial.aeval_X]; exact E.mul_mem hp (Parameters.mem K x i)

omit [Finite (Col L)] in
/-- Independent surviving graph columns make every graph coefficient
recoverable from the normalized chart entries. -/
theorem graph_count {A J : Type} [Fintype A] [Fintype J]
    (hL : Valid L n) (x : Cell L → F)
    (T : Matrix (Col L) J (MvPolynomial (Cell L) K)) (b : A → Col L → MvPolynomial (Cell L) K)
    (u : A × J → F) (hAI : AlgebraicIndependent K u)
    (hT : Function.Injective (T.map (MvPolynomial.aeval x)).mulVec)
    (hrel : ∀ a, (T.map (MvPolynomial.aeval x)) *ᵥ (fun j => u (a,j)) = fun i => MvPolynomial.aeval x (b a i)) :
    ((Fintype.card (A × J) : ℕ) : Cardinal) ≤ Parameters.count K x := by
  let _ := colType L hL
  have hu : ∀ a j, u (a,j) ∈ Parameters.generated K x :=
    Parameters.graph_coefficients_mem _ _ _ _ (fun i j => eval_mem_chartField x (T i j))
      (fun a i => eval_mem_chartField x (b a i)) hT hrel
  rw [← Cardinal.mk_fintype,← Parameters.count_independent hAI]
  exact Parameters.rational (fun ⟨a,j⟩ => hu a j)

/-- The reconstructed algebraically independent parameters give a
Krull-dimension lower bound on the normalized chart. -/
theorem graph_detect {A J : Type} [Fintype A] [Fintype J]
    (hL : Valid L n) (punctual : Bool) (x : Cell L → F)
    (hx : Normal L n punctual (ops L x) (generators L x))
    (T : Matrix (Col L) J (MvPolynomial (Cell L) K)) (b : A → Col L → MvPolynomial (Cell L) K)
    (u : A × J → F) (hAI : AlgebraicIndependent K u)
    (hT : Function.Injective (T.map (MvPolynomial.aeval x)).mulVec)
    (hrel : ∀ a, (T.map (MvPolynomial.aeval x)) *ᵥ (fun j => u (a,j)) = fun i => MvPolynomial.aeval x (b a i)) :
    ((Fintype.card (A × J) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n punctual) :=
  (detect K L hL punctual).mpr ⟨F,inferInstance,inferInstance,x,hx,graph_count hL x T b u hAI hT hrel⟩

end HilbertQuarter.ChartRank
