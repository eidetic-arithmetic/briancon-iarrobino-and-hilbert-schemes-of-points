import MeshFatPoint
import MeshCentralSharp
import MeshUniformRigidity

/-! # The near-maximal bounded-rank kernel -/
noncomputable section
open scoped Classical
namespace HilbertQuarter.Mesh
open Box ChartRing ChartPoints MatrixChart Jets Monomial PolyModule
attribute [local instance] varType

theorem punctual_bounded_rank_kernel {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, ∀ e n : ℕ, 0 < e → ε*e < 1 → H*e ≤ n →
      ∀ _hn : 0 < n, ∀ (K F : Type) [Field K] [Field F] [Algebra K F]
        (L : Frame m e) [Finite (Col L)] (_hL : Valid L n) (x : Cell L → F),
      ∀ hx : Normal L n true (ops L x) (generators L x),
        (1-ζ)*rankDimension m e n ≤ ((Parameters.count K x).toNat : ℝ) →
        PolyModule.kernel (ops L x) hx.1 (generators L x) ≤
          power F m e ⌊(1-ε)*baseRadius m ((n:ℝ)/e)⌋₊ := by
  obtain ⟨ζ,hζ,H,hR⟩ := uniform_punctual_rigidity_up_to hm (strict_scalar_mesh hm) hε hε₁
  refine ⟨ζ,hζ,H,?_⟩
  intro e n he heε hH hn K F _ _ _ L _ hL x hx hNear
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hs,P,hP,hinj,_⟩ := hR e n he hH hn K F L hL x hx hNear _ le_rfl
  have hfull : P = Finset.univ := full_positions_of_rank_bound hP heε
  subst P
  exact kernel_le_power_of_full_jet L hL hx hs
    (chartPositionJetAlgebraMap_injective L hx hL _ hs hinj)

theorem punctual_hilbert_fat_point {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, ∀ n : ℕ, H ≤ n →
      ∀ _hn : 0 < n, ∀ (K F : Type) [Field K] [Field F] [Algebra K F]
        (L : Frame m 1) [Finite (Col L)] (_hL : Valid L n) (x : Cell L → F),
      ∀ hx : Normal L n true (ops L x) (generators L x),
        (1-ζ)*rankDimension m 1 n ≤ ((Parameters.count K x).toNat : ℝ) →
        HilbertScheme.ideals F m (PolyModule.kernel (ops L x) hx.1 (generators L x)) ≤
          maximal F m ^ ⌊(1-ε)*baseRadius m n⌋₊ := by
  obtain ⟨ζ,hζ,H,hR⟩ := punctual_bounded_rank_kernel hm hε hε₁
  refine ⟨ζ,hζ,H,?_⟩
  intro n hn hn0 K F _ _ _ L _ hL x hx hNear
  rw [← HilbertScheme.power_eq]
  apply (HilbertScheme.ideals F m).monotone
  have h := hR 1 n (by decide) (by simp; linarith) (by simpa) hn0 K F L hL x hx hNear
  simpa only [Nat.cast_one,div_one] using h

end HilbertQuarter.Mesh
