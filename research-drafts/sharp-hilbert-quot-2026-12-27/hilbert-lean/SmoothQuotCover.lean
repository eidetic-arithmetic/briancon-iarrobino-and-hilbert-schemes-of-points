import SmoothAffineGeometricBounds

/-! # Uniform dimension on open chart covers -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HilbertQuarter.QuotScheme
open Mesh PolyModule

/-- Open covers by the affine Quot models inherit the same upper cutoff,
independently of the number of opens and the ambient presentations. -/
theorem standard_smooth_covered_upper {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (Y : Scheme.{0}) (U : Y.OpenCover),
        (∀ i : U.I₀, ∃ (a : ℕ) (J : Ideal (Pol K a))
          (_ : Algebra.IsStandardSmoothOfRelativeDimension r K (Pol K a ⧸ J)),
          Nonempty (U.X i ≅ (presentedConditions (e := e) (n := n) J).cutScheme)) →
        topologicalKrullDim Y ≤ ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C,hC⟩ := standard_smooth_presented_upper hr hε
  refine ⟨C,?_⟩
  intro e n he hn K _ Y U hU
  rw [OpenAtlas.dim_points]
  refine iSup_le fun x => ?_
  let i := U.idx x
  obtain ⟨a,J,_,⟨f⟩⟩ := hU i
  obtain ⟨y,hy⟩ := U.covers x
  have hf : topologicalKrullDim (U.X i) ≤ _ :=
    f.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le
  rw [← hy]
  rw [coheight_eq_of_isOpenImmersion]
  exact (le_iSup (fun z : U.X i => (Order.coheight z : WithBot ℕ∞)) y).trans
    ((OpenAtlas.dim_points (U.X i)).symm.le.trans (hf.trans (hC e n he hn K a J)))

/-- A scheme covered by actual Quot models of smooth affine opens,
with free frames, has both sharp bounds. The same cutoff works on all
charts and over all fields. -/
theorem smooth_covered_dimension_bounds {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (Y : Scheme.{0}) [Nonempty Y] (U : Y.OpenCover),
        (∀ i : U.I₀, ∃ (a : ℕ) (J : Ideal (Pol K a))
          (_ : Nontrivial (Pol K a ⧸ J))
          (_ : SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J))),
          Nonempty (U.X i ≅ (presentedConditions (e := e) (n := n) J).cutScheme)) →
        (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤ topologicalKrullDim Y ∧
          topologicalKrullDim Y ≤ ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C,hC⟩ := smooth_presented_dimension_bounds_nontrivial hr hε
  refine ⟨C,?_⟩
  intro e n he hn K _ Y hy U hU
  have hc (i : U.I₀) :
      (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤ topologicalKrullDim (U.X i) ∧
        topologicalKrullDim (U.X i) ≤ ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
    obtain ⟨a,J,_,_,⟨f⟩⟩ := hU i
    have h := hC e n he hn K a J
    exact ⟨h.1.trans f.inv.isOpenEmbedding.isInducing.topologicalKrullDim_le,
      f.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans h.2⟩
  let i := U.idx (Classical.choice hy)
  refine ⟨(hc i).1.trans (U.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le,?_⟩
  rw [OpenAtlas.dim_points]
  refine iSup_le fun x => ?_
  obtain ⟨y,hy⟩ := U.covers x
  rw [← hy,coheight_eq_of_isOpenImmersion]
  exact (le_iSup (fun z : U.X (U.idx x) => (Order.coheight z : WithBot ℕ∞)) y).trans
    ((OpenAtlas.dim_points (U.X (U.idx x))).symm.le.trans (hc (U.idx x)).2)

end HilbertQuarter.QuotScheme
