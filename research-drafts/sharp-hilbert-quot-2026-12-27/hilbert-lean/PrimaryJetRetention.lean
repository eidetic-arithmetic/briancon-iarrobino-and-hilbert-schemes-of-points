import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Recovering a free module from retained jet columns -/

noncomputable section
open scoped Classical BigOperators

namespace HilbertQuarter.PrimaryCertificate

variable {F A M J B : Type*}
  [Field F] [CommRing A] [Algebra F A] [FiniteDimensional F A]
  [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
  [Fintype J] [Nonempty J] [Fintype B]

/-- If the products of the proposed generators with a full set of jet
coefficients are linearly independent over the field, the generators
span a free module over the jet algebra itself. -/
theorem free_of_independent_columns (b : B → A) (w : J → M)
    (hB : Fintype.card B = Module.finrank F A)
    (h : LinearIndependent F (fun p : J × B => b p.2 • w p.1)) :
    ∃ f : (J → A) →ₗ[A] M, Function.Injective f := by
  let j₀ : J := Classical.choice ‹Nonempty J›
  let g : A →ₗ[F] M := (LinearMap.toSpanSingleton A M (w j₀)).restrictScalars F
  have hlinear : LinearIndependent F (g ∘ b) := by
    exact h.comp (fun k => (j₀,k)) (fun k l hkl => congrArg Prod.snd hkl)
  let B₀ := basisOfLinearIndependentOfCardEqFinrank' b (hlinear.of_comp g) hB
  have hB₀ (i : B) : B₀ i = b i := by simp [B₀]
  let f := Fintype.linearCombination A w
  have hf (v : J → A) :
      f v = Fintype.linearCombination F (fun p : J × B => b p.2 • w p.1)
        (fun p => B₀.repr (v p.1) p.2) := by
    simp only [f, Fintype.linearCombination_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    conv_lhs => rw [← B₀.sum_repr (v j)]
    simp [Finset.sum_smul, smul_assoc, hB₀]
  refine ⟨f,fun v v' he => ?_⟩
  rw [hf, hf] at he
  have hrepr := h.fintypeLinearCombination_injective he
  funext j
  apply B₀.repr.injective
  ext i
  exact congrFun hrepr (j,i)

end HilbertQuarter.PrimaryCertificate
