import SmoothPresentedBounds
import SmoothAffinePrincipalDescent

/-! # Sharp bounds for a smooth presented affine scheme -/

open AlgebraicGeometry
open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

/-- Extending coefficients to the base field itself does not change the
augmented jet algebra. -/
noncomputable def selfBaseJetEquiv (x : S →ₐ[K] K) (n : ℕ) :
    Jet (relativeAugmentation x) n ≃ₐ[K] Jet x n := by
  let E := Algebra.TensorProduct.lid K S
  have he : x.comp E.toAlgHom = relativeAugmentation x := by
    apply Algebra.TensorProduct.ext'
    intro a s
    change x (a • s) = relativeAugmentation x (a ⊗ₜ[K] s)
    rw [relativeAugmentation_tmul, map_smul, smul_eq_mul]
  have hk : RingHom.ker (relativeAugmentation x).toRingHom =
      (RingHom.ker x.toRingHom).comap E.toRingHom := by
    rw [← he]
    rw [RingHom.comap_ker]
    rfl
  refine Ideal.quotientEquivAlg _ _ E ?_
  change _ = Ideal.map E.toRingHom _
  rw [Ideal.map_pow, hk, Ideal.map_comap_of_surjective E.toRingHom E.surjective]

end HilbertQuarter.SmoothJets

namespace HilbertQuarter.QuotScheme

open SmoothJets PolyModule Mesh AffineTest

/-- A rational point on a smooth presented affine scheme contributes the
punctual lower bound via its finite neighborhood, even when the ambient
presentation is only standard smooth on principal neighborhoods. -/
theorem punctual_le_smooth_presented {K : Type} [Field K] {a m e n : ℕ}
    (J : Ideal (Pol K a))
    [SmoothOfRelativeDimension (m+1) (Spec.algebraMap K (Pol K a ⧸ J))]
    (s : (Pol K a ⧸ J) →ₐ[K] K) (hn : 0 < n) :
    topologicalKrullDim (scheme K true m e n) ≤
      topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme := by
  let J₁ := rationalJetCut J s n
  let J₂ := maximal K m ^ n
  let D₁ := presentedConditions (e := e) (n := n) J₁
  let D₂ := presentedConditions (e := e) (n := n) J₂
  obtain ⟨g,hg,hs⟩ := smoothAffine_local_chart (m+1) s
  let := hs
  obtain ⟨c,hc⟩ := exists_etale_smooth_variables (K := K) (S := Localization.Away g) (m := m)
  let E : (Pol K a ⧸ J₁) ≃ₐ[K] Pol K m ⧸ J₂ :=
    (presentedJetEquiv J s n).trans
      ((selfBaseJetEquiv s n).symm.trans (awayPointedJetEquiv g c hc s hg hn).symm)
  have he : topologicalKrullDim D₁.cutScheme = topologicalKrullDim D₂.cutScheme :=
    representedKernel_dimension_eq D₁.cutPresentation D₂.cutPresentation
      (presentedRepresents J₁) (presentedRepresents J₂) E
  exact (punctual_le_presented.trans_eq he.symm).trans (presented_cut_mono (rationalJetCut_le s n))

/-- The sharp dimension upper bound for the actual Quot atlas of any smooth
presented affine scheme with a free rank-e bundle. -/
theorem smooth_presented_upper {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (a : ℕ) (J : Ideal (Pol K a))
        [SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J))],
        topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme ≤
          ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C,hC⟩ := quot_support_upper_of_presentation (m := r-1) (by omega) hε
  refine ⟨C,?_⟩
  intro e n he hn K _ a J _
  let D := presentedConditions (e := e) (n := n) J
  let : SmoothOfRelativeDimension ((r-1)+1) (Spec.algebraMap K (Pol K a ⧸ J)) := by
    rwa [show r-1+1 = r by omega]
  rw [affineLeadingDimension_eq (by omega) he]
  exact hC e n he hn K D.cutScheme D.cutBase D.cutPresentation
    (smooth_affine_quotientSupportDescent D.cutBase (presentedRepresents J))

/-- Uniform sharp two-sided dimension estimates for the actual affine Quot
scheme of a smooth presented affine scheme with a rational point. -/
theorem smooth_presented_dimension_bounds {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (a : ℕ) (J : Ideal (Pol K a))
        [SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J))],
        ((Pol K a ⧸ J) →ₐ[K] K) →
        (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤
          topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme ∧
        topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme ≤
          ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C₁,h₁⟩ := affine_dimension_bounds hr hε
  obtain ⟨C₂,h₂⟩ := smooth_presented_upper hr hε
  let C := max (max C₁ C₂) 1
  refine ⟨C,?_⟩
  intro e n he hC K _ a J _ s
  have h₁C : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ _)
  have h₂C : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ _)
  have hn : 0 < n := (Nat.mul_pos (Nat.succ_le_iff.mp (le_max_right (max C₁ C₂) 1)) he).trans_le hC
  let : SmoothOfRelativeDimension ((r-1)+1) (Spec.algebraMap K (Pol K a ⧸ J)) := by
    rwa [show r-1+1 = r by omega]
  refine ⟨?_, h₂ e n he ((Nat.mul_le_mul_right e h₂C).trans hC) K a J⟩
  exact ((h₁ e n he ((Nat.mul_le_mul_right e h₁C).trans hC) K true).1).trans
    (punctual_le_smooth_presented (m := r-1) J s hn)

end HilbertQuarter.QuotScheme
