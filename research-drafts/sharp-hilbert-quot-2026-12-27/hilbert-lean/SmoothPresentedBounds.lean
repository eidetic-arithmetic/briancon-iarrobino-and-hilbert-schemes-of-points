import SmoothTruncatedCut
import AffineKernelIso
import SmoothPresentedUpper

open AlgebraicGeometry

namespace HilbertQuarter.QuotScheme

open SmoothJets PolyModule Mesh

/-- An order-`n` finite neighborhood of a rational point gives the verified
punctual lower bound inside the actual smooth affine quotient scheme. -/
theorem punctual_le_standard_smooth_presented {K : Type} [Field K] {a m e n : ℕ}
    (J : Ideal (Pol K a))
    [Algebra.IsStandardSmoothOfRelativeDimension (m+1) K (Pol K a ⧸ J)]
    (s : (Pol K a ⧸ J) →ₐ[K] K) (hn : 0 < n) :
    topologicalKrullDim (scheme K true m e n) ≤
      topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme := by
  let J₁ := rationalJetCut J s n
  let J₂ := maximal K m ^ n
  let D₁ := presentedConditions (e := e) (n := n) J₁
  let D₂ := presentedConditions (e := e) (n := n) J₂
  obtain ⟨E⟩ := presentedSmoothJet (m := m) s hn
  have he : topologicalKrullDim D₁.cutScheme = topologicalKrullDim D₂.cutScheme :=
    representedKernel_dimension_eq D₁.cutPresentation D₂.cutPresentation
      (presentedRepresents J₁) (presentedRepresents J₂) E
  exact (punctual_le_presented.trans_eq he.symm).trans (presented_cut_mono (rationalJetCut_le s n))

/-- The sharp two-sided dimension estimate for the actual affine Quot scheme of a
standard-smooth presented scheme with a rational point and a free bundle. -/
theorem standard_smooth_presented_dimension_bounds {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (a : ℕ) (J : Ideal (Pol K a))
        [Algebra.IsStandardSmoothOfRelativeDimension r K (Pol K a ⧸ J)],
        ((Pol K a ⧸ J) →ₐ[K] K) →
        (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤
          topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme ∧
        topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme ≤
          ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C₁,h₁⟩ := affine_dimension_bounds hr hε
  obtain ⟨C₂,h₂⟩ := standard_smooth_presented_upper hr hε
  let C := max (max C₁ C₂) 1
  refine ⟨C,?_⟩
  intro e n he hC K _ a J _ s
  have h₁C : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ _)
  have h₂C : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ _)
  have hn : 0 < n := (Nat.mul_pos (Nat.succ_le_iff.mp (le_max_right (max C₁ C₂) 1)) he).trans_le hC
  let : Algebra.IsStandardSmoothOfRelativeDimension ((r-1)+1) K (Pol K a ⧸ J) := by
    rwa [show r-1+1 = r by omega]
  refine ⟨?_, h₂ e n he ((Nat.mul_le_mul_right e h₂C).trans hC) K a J⟩
  exact ((h₁ e n he ((Nat.mul_le_mul_right e h₁C).trans hC) K true).1).trans
    (punctual_le_standard_smooth_presented (m := r-1) J s hn)

end HilbertQuarter.QuotScheme
