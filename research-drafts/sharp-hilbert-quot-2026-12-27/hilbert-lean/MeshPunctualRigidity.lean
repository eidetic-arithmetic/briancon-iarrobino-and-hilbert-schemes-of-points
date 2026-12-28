import MeshUniformRigidity
import MeshCentralSharp
import MeshChartJetAlgebra

/-! # Uniform rigidity for normalized punctual affine charts -/

noncomputable section
open scoped Classical
namespace HilbertQuarter.Mesh
open Box ChartRing ChartPoints MatrixChart Jets Monomial
attribute [local instance] varType

/-- Near-maximal parameter count yields a free submodule of the original
punctual chart jet over its truncated polynomial algebra. The rank and
field are arbitrary after the tolerance and mean length cutoff are chosen. -/
theorem punctual_rigidity_up_to {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H₀ : ℕ, ∀ e n : ℕ, 0 < e → H₀*e ≤ n → 0 < n →
      ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (L : Frame m e) [Finite (Col L)],
      ∀ (_hL : Valid L n) (x : Cell L → F),
        ∀ hx : Normal L n true (ops L x) (generators L x),
          (1-ζ)*rankDimension m e n ≤ ((Parameters.count K x).toNat : ℝ) →
          ∀ s : ℕ, s ≤ ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊ →
          letI := chartJetModule L hx s
          ∃ P : Finset (Fin e), (1-ε)*(e : ℝ) ≤ (P.card : ℝ) ∧
            ∃ f : (P → JetAlgebra F (Var m) s) →ₗ[JetAlgebra F (Var m) s] ChartJet L x s,
              Function.Injective f := by
  obtain ⟨ζ,hζ,H₀,h⟩ := uniform_punctual_rigidity_up_to hm (strict_scalar_mesh hm) hε hε₁
  refine ⟨ζ,hζ,H₀,?_⟩
  intro e n he hn hn0 K F _ _ _ L _ hL x hx hnear s hs
  let _ : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨hsn,P,hP,hi,_⟩ := h e n he hn hn0 K F L hL x hx hnear s hs
  exact ⟨P,hP,chartPositionJetAlgebraMap L hx hL P hsn,
    chartPositionJetAlgebraMap_injective L hx hL P hsn hi⟩

/-- The uniform punctual rigidity conclusion at the reference depth. -/
theorem punctual_rigidity {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H₀ : ℕ, ∀ e n : ℕ, 0 < e → H₀*e ≤ n → 0 < n →
      ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (L : Frame m e) [Finite (Col L)],
      ∀ (_hL : Valid L n) (x : Cell L → F),
        ∀ hx : Normal L n true (ops L x) (generators L x),
          (1-ζ)*rankDimension m e n ≤ ((Parameters.count K x).toNat : ℝ) →
          let s := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
          letI := chartJetModule L hx s
          ∃ P : Finset (Fin e), (1-ε)*(e : ℝ) ≤ (P.card : ℝ) ∧
            ∃ f : (P → JetAlgebra F (Var m) s) →ₗ[JetAlgebra F (Var m) s] ChartJet L x s,
              Function.Injective f := by
  obtain ⟨ζ,hζ,H₀,h⟩ := punctual_rigidity_up_to hm hε hε₁
  exact ⟨ζ,hζ,H₀,fun e n he hn hn0 K F _ _ _ L _ hL x hx hnear =>
    h e n he hn hn0 K F L hL x hx hnear _ le_rfl⟩

end HilbertQuarter.Mesh
