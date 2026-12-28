import MeshGraphQuotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Generic graph parameters over an arbitrary base field -/

noncomputable section
open scoped Classical TensorProduct Cardinal
namespace HilbertQuarter.Mesh
open ChartPoints CoordinateChart ChartRing MatrixChart Jets Module Monomial
attribute [local instance] varType

abbrev GraphField (K A J : Type) [Field K] := FractionRing (MvPolynomial (A × J) K)

def graphParameters (K A J : Type) [Field K] : A × J → GraphField K A J :=
  algebraMap (MvPolynomial (A × J) K) _ ∘ MvPolynomial.X

private theorem graphParameters_independent (K A J : Type) [Field K] :
    AlgebraicIndependent K (graphParameters K A J) :=
  (MvPolynomial.algebraicIndependent_X (A × J) K).map'
    (f := IsScalarTower.toAlgHom K (MvPolynomial (A × J) K) (GraphField K A J))
    (IsFractionRing.injective _ _)

variable {K M A J : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [Fintype A] [Fintype J] {m e : ℕ} (T : Var m → Module.End K M) (g : Fin e → M)

/-- A socle graph with fixed ground-field vectors has the expected generic
parameter count after scalar extension, over every base field. -/
theorem generic_graph_chart
    (_hc : ∀ i j, Commute (T i) (T j)) (_hg : Generates T g) (_he : Ends T g)
    (u : A → M) (v : J → M) (_hlin : LinearIndependent K (Sum.elim u v))
    (_hu : ∀ i a, T i (u a) = 0) (_hv : ∀ i j, T i (v j) = 0)
    (U : A → WordCombination K m e) (V : J → WordCombination K m e)
    (_hU : ∀ a, wordRead T g (U a) = u a) (_hV : ∀ j, wordRead T g (V j) = v j) :
    let F := GraphField K A J
    let n := finrank K M-Fintype.card A
    ∃ (L : Frame m e) (hL : Valid L n),
      let _ := colType L hL
      ∃ (x : Cell L → F) (R : (F ⊗[K] M) →ₗ[F] Space L F),
        Normal L n true (ops L x) (generators L x) ∧ Function.Surjective R ∧
        LinearMap.ker R = GraphRelationSubmodule (fun a => (1:F) ⊗ₜ[K] u a)
          (fun j => (1:F) ⊗ₜ[K] v j) (graphParameters K A J) ∧
        (∀ i y, R ((T i).baseChange F y) = ops L x i (R y)) ∧
        (∀ j, R ((1:F) ⊗ₜ[K] g j) = generators L x j) ∧
        ((Fintype.card (A × J) : ℕ) : Cardinal) ≤ Parameters.count K x ∧
        ((Fintype.card (A × J) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) := by
  let F := GraphField K A J
  let η : M →ₗ[K] F ⊗[K] M := TensorProduct.mk K F M 1
  let Tq (i : Var m) := (T i).baseChange F
  let gq (j : Fin e) := η (g j)
  have hT (i : Var m) (x : M) : Tq i (η x) = η (T i x) := LinearMap.baseChange_tmul _ _ _
  have hcomm (i j) : Commute (Tq i) (Tq j) := by
    change (T i).baseChange F * (T j).baseChange F = _
    rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul,(_hc i j).eq]
  have hgen : Generates Tq gq := by
    intro W hW hstable
    have hpre : (W.restrictScalars K).comap η = ⊤ := by
      apply _hg _ hW
      intro i y hy
      change η (T i y) ∈ W
      rw [← hT]
      exact hstable i _ hy
    have hmem : ∀ z, z ∈ W := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul f x =>
        rw [TensorProduct.tmul_eq_smul_one_tmul]
        exact W.smul_mem f (show x ∈ (W.restrictScalars K).comap η from hpre.symm ▸ Submodule.mem_top)
      | add a b ha hb => exact W.add_mem ha hb
    exact top_unique fun z _ => hmem z
  have hw (j : Fin e) (w : List (Var m)) :
      applyWord Tq (gq j) w = η (applyWord T (g j) w) := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [applyWord,applyWord,ih,hT]
  obtain ⟨cap,hcap⟩ := _he
  have hends : Ends Tq gq := ⟨cap,fun j w h => by rw [hw,hcap j w h,map_zero]⟩
  have hlin : LinearIndependent F (Sum.elim (η ∘ u) (η ∘ v)) := by
    have he : Sum.elim (η ∘ u) (η ∘ v) = fun i => (1:F) ⊗ₜ[K] Sum.elim u v i := by
      funext i; cases i <;> rfl
    rw [he]
    exact Module.Flat.linearIndependent_one_tmul _hlin
  have hU (w : WordCombination K m e) : wordRead Tq gq w = η (wordRead T g w) := by
    induction w with
    | nil => simp [wordRead]
    | cons a w ih =>
      simp only [wordRead,List.map_cons,List.sum_cons,map_add,map_smul,hw,
        IsScalarTower.algebraMap_smul F,Algebra.algebraMap_self,RingHom.id_apply] at ih ⊢
      rw [ih]
  let b := (finBasis K M).baseChange F
  let _ : Module.Finite F (F ⊗[K] M) := Module.Finite.of_basis b
  have hr : finrank F (F ⊗[K] M) = finrank K M := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have huo (i a) : Tq i ((η ∘ u) a) = 0 := by rw [Function.comp_apply,hT,_hu,map_zero]
  have hvo (i j) : Tq i ((η ∘ v) j) = 0 := by rw [Function.comp_apply,hT,_hv,map_zero]
  have hUo (a) : wordRead Tq gq (U a) = (η ∘ u) a := by rw [hU,_hU]; rfl
  have hVo (j) : wordRead Tq gq (V j) = (η ∘ v) j := by rw [hU,_hV]; rfl
  have h := graph_quotient_chart Tq gq hcomm hgen hends (η ∘ u) (η ∘ v) hlin huo hvo U V hUo hVo
    (graphParameters K A J) (graphParameters_independent K A J)
  rw [hr] at h
  exact h

end HilbertQuarter.Mesh
