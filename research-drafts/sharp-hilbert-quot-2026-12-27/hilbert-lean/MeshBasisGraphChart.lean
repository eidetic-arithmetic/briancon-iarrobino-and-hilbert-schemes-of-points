import MeshGraphBaseChange
import MeshPolynomialModule

/-! # Generic graph charts from a basis of a socle subspace -/

noncomputable section
open scoped Classical BigOperators TensorProduct Cardinal
namespace HilbertQuarter.Mesh

open Algebra ChartRing ChartPoints MatrixChart Jets Monomial CoordinateChart Module MvPolynomial
attribute [local instance] varType

private theorem graphBasis_independent
    {F H M A : Type} [Field F] [AddCommGroup H] [Module F H] [AddCommGroup M] [Module F M]
    {b : ℕ} (basis : Basis (Fin b) F H) (index : A ≃ Fin b)
    (f : H →ₗ[F] M) (hf : Function.Injective f) :
    LinearIndependent F (fun z => f (basis (index z))) :=
  (basis.linearIndependent.comp index index.injective).map' f (LinearMap.ker_eq_bot.mpr hf)

theorem basisGraphChart (K : Type) [Field K] {H M : Type}
    [AddCommGroup H] [Module K H] [Module.Finite K H]
    [AddCommGroup M] [Module K M] [Module.Finite K M] {m e a : ℕ}
    (T : Var m → Module.End K M) (g : Fin e → M)
    (hc : ∀ i j, Commute (T i) (T j)) (hg : Generates T g) (he : Ends T g)
    (f : H →ₗ[K] M) (hf : Function.Injective f) (hzero : ∀ i z, T i (f z) = 0)
    (ha : a ≤ finrank K H) :
    let b := finrank K H
    let n := finrank K M-a
    let F := GraphField K (Fin a) (Fin (b-a))
    ∃ (L : Frame m e) (hL : Valid L n),
      let _ := colType L hL
      ∃ (x : Cell L → F) (R : (F ⊗[K] M) →ₗ[F] Space L F),
        Normal L n true (ops L x) (generators L x) ∧
        (∀ i y, R ((T i).baseChange F y) = ops L x i (R y)) ∧
        (∀ j, R ((1:F) ⊗ₜ[K] g j) = generators L x j) ∧
        ((a*(b-a) : ℕ) : Cardinal) ≤ Parameters.count K x ∧
        ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) := by
  let b := finrank K H
  let C : Fin a ⊕ Fin (b-a) ≃ Fin b := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ha))
  let Hbasis : Basis (Fin b) K H := finBasis K H
  let w : Fin a ⊕ Fin (b-a) → M := fun z => f (Hbasis (C z))
  let u := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  have hw : LinearIndependent K w :=
    graphBasis_independent (F := K) (H := H) (M := M) Hbasis C f hf
  have hlin : LinearIndependent K (Sum.elim u v) := by
    have h : Sum.elim u v = w := by funext z; cases z <;> rfl
    exact h.symm ▸ hw
  choose U hU using fun j => wordRead_surjective T g hg (u j)
  choose V hV using fun j => wordRead_surjective T g hg (v j)
  have hu (r : Var m) (j : Fin a) : T r (u j) = 0 := hzero r (Hbasis (C (.inl j)))
  have hv (r : Var m) (j : Fin (b-a)) : T r (v j) = 0 := hzero r (Hbasis (C (.inr j)))
  obtain ⟨L,hL,x,R,hN,_,_,hR,hG,hCount,hDim⟩ :=
    generic_graph_chart T g hc hg he u v hlin hu hv U V hU hV
  simp only [Fintype.card_fin] at hL hN
  refine ⟨L,hL,x,R,hN,hR,hG,?_,?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using hCount
  · have hr : ringKrullDim (ChartRing.Ring K L (finrank K M-Fintype.card (Fin a)) true) =
        ringKrullDim (ChartRing.Ring K L (finrank K M-a) true) :=
      congrArg (fun n : ℕ => ringKrullDim (ChartRing.Ring K L n true)) (by rw [Fintype.card_fin])
    rw [← hr]
    simpa only [Fintype.card_prod, Fintype.card_fin] using hDim

theorem graphField_trdeg (K : Type) [Field K] (a b : ℕ) :
    trdeg K (GraphField K (Fin a) (Fin b)) = ((a*b : ℕ) : Cardinal) := by
  have hAlg : Algebra.IsAlgebraic (MvPolynomial (Fin a × Fin b) K)
      (GraphField K (Fin a) (Fin b)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  rw [← trdeg_add_eq K (MvPolynomial (Fin a × Fin b) K),
    trdeg_eq_zero_iff.mpr hAlg, add_zero, MvPolynomial.trdeg_of_isDomain]
  simp

end HilbertQuarter.Mesh
