import MeshSupportNear
import MeshSupportRadius
import MeshUniformRigidity
import MeshCentralSharp
import MeshChartJetAlgebra

/-!
# Rigidity at the dominant support of an unrestricted affine quotient
-/
noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.MeshSupport
open Mesh Lower ChartRing ChartPoints MatrixChart Parameters Module Monomial Jets Box
attribute [local instance] varType

/-- Over the geometric extension of a near-maximal chart there is a
local summand of almost full length. The retained generators give
independent jets at the depth computed using the original full length. -/
theorem uniform_moving_rigidity {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧
      ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K F : Type) [Field K] [Field F] [Algebra K F]
        (L : Frame m e) [Finite (Col L)] (_hL : Valid L n) (x : Cell L → F),
      ∀ _hx : Normal L n false (ops L x) (generators L x),
        (1-ζ)*rankDimension m e n ≤ ((count K x).toNat : ℝ) →
        ∃ (G : Type) (_ : Field G) (_ : IsAlgClosed G) (_ : Algebra K G)
          (_ : Algebra F G) (_ : IsScalarTower K F G) (_ : Algebra.IsAlgebraic F G)
          (z : Cell L → G) (p : Point (ops L z)),
          ∃ hz : Normal L n false (ops L z) (generators L z),
          z = algebraMap F G ∘ x ∧
          let v := finrank G (block (ops L z) p)
          (1-ε)*(n:ℝ) < v ∧
          ∃ (hv : 0 < v) (Q : Frame m e) (hQ : Valid Q v),
            let _ := colType Q hQ
            let _ : NeZero v := ⟨hv.ne'⟩
            ∃ (y : Cell Q → G) (g : block (ops L z) p ≃ₗ[G] Space Q G)
              (hy : Normal Q v true (ops Q y) (generators Q y)),
              (∀ i a, g (restrictBlock (ops L z) hz.1 p i a) =
                ops Q y i (g a) + p.val i • g a) ∧
              (∀ k, g (projected (ops L z) (generators L z) hz.1 p k) = generators Q y k) ∧
              let s := ⌊(1-ε)*baseRadius m ((n:ℝ)/e)⌋₊
              ∃ (hs : s ≤ v) (P : Finset (Fin e)),
                (1-ε)*(e:ℝ) ≤ (P.card:ℝ) ∧
                Function.Injective (chartPositionJetAlgebraMap Q hy hQ P hs) := by
  have hε₀ : 0 < ε/4 := by positivity
  have hε₁ : ε/4 ≤ 1/2 := by linarith
  obtain ⟨a,ha,A,hA⟩ := uniform_punctual_rigidity_up_to hm (strict_scalar_mesh hm) hε₀ hε₁
  obtain ⟨ζ,hζ,B,hB,hLocal⟩ := uniform_support_near hm hε₀ ha
  let H := max B (2*A)
  have hH : 0 < H := hB.trans_le (le_max_left _ _)
  refine ⟨ζ,hζ,H,hH,?_⟩
  intro e n he hn K F _ _ _ L _ hL x hx hNear
  have hBn : B*e ≤ n := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hn
  have hAn : 2*A*e ≤ n := (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hn
  obtain ⟨G,_,_,_,_,_,_,z,p,hz,hzmap,_,hsize,hhalf,Q,hQ,y,g,hy,hg,hgen,hCost⟩ :=
    hLocal e n he hBn K F L hL x hx hNear
  let v := finrank G (block (ops L z) p)
  have hn0 : 0 < n := (Nat.mul_pos hH he).trans_le hn
  have hv : 0 < v := by omega
  have hAv : A*e ≤ v := by
    rw [Nat.mul_assoc] at hAn
    omega
  let s := ⌊(1-ε)*baseRadius m ((n:ℝ)/e)⌋₊
  have hs : s ≤ ⌊(1-ε/4)*baseRadius m ((v:ℝ)/e)⌋₊ := dominant_depth hε.le hε' hsize.le
  let _ := colType Q hQ
  let _ : NeZero v := ⟨hv.ne'⟩
  obtain ⟨hsv,P,hP,hI,_⟩ := hA e v he hAv hv K G Q hQ y hy hCost s hs
  have hsize' : (1-ε)*(n:ℝ) < v :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans_lt hsize
  have hP' : (1-ε)*(e:ℝ) ≤ (P.card:ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hP
  exact ⟨G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    z,p,hz,hzmap,hsize',hv,Q,hQ,y,g,hy,hg,hgen,hsv,P,hP',
    chartPositionJetAlgebraMap_injective Q hy hQ P hsv hI⟩

end HilbertQuarter.MeshSupport
