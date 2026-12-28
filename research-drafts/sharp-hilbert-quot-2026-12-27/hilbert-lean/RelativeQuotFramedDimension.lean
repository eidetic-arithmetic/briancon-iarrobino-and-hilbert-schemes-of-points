import RelativeQuotFramedAtlas
import SmoothQuotCover

/-! # Dimension bounds for the glued scheme of framed Quot models -/
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule Mesh

/-- A nonempty glued scheme of framed Quot models satisfies the sharp
smooth affine bounds with the same uniform length-to-rank cutoff. -/
theorem framed_quot_atlas_dimension_bounds {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (X : Scheme.{0}) (q : X ⟶ affine K) (N : X.Modules),
        let D := framedQuotGlueData (q := q) (N := N) (r := r) (e := e) n
        Nonempty D.glued →
        (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤ topologicalKrullDim D.glued ∧
          topologicalKrullDim D.glued ≤ ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C,hC⟩ := smooth_covered_dimension_bounds hr hε
  refine ⟨C,?_⟩
  intro e n he hn K _ X q N D h
  let _ := h
  exact hC e n he hn K D.glued D.openCover fun a =>
    ⟨a.a,a.J,a.nontrivial,a.smooth,⟨Iso.refl _⟩⟩

end HilbertQuarter.QuotScheme
