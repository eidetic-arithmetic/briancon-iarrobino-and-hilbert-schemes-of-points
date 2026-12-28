import SmoothMovingBounds
import SmoothSupportCost
import MeshAffineBounds

/-! # Smooth support descent and the dimension squeeze -/
noncomputable section
open scoped Classical BigOperators Cardinal
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.SmoothJets
open FieldPointDimension AffineTest Mesh

/-- The marked supports and local lengths of a geometric quotient.
Over a field defining the marked supports, the normalized local
quotients reconstruct the point over their common coefficient field. -/
def MarkedQuotientReconstruction {K : Type} [Field K] {X Y : Scheme.{0}}
    (f : X ⟶ affine K) (q : Y ⟶ affine K) (m e n : ℕ) : Prop :=
  ∀ (G : Type) [Field G] [IsAlgClosed G] [Algebra K G] (p : Points q G),
    ∃ (l : ℕ) (v : Fin l → ℕ) (z : Fin l → Points f G),
      (∀ i, 0 < v i) ∧ (∑ i, v i) = n ∧
      ∀ E : IntermediateField K G,
        (∀ i, ∃ y : Points f E, changeField E.val y = z i) →
        LocalQuotientReconstruction p m e l v E

theorem marked_support_descent {K : Type} [Field K] {X Y : Scheme.{0}}
    (f : X ⟶ affine K) (q : Y ⟶ affine K) {m e n : ℕ}
    [SmoothOfRelativeDimension (m+1) f] (h : MarkedQuotientReconstruction f q m e n) :
    QuotientSupportDescent q m e n := by
  intro G _ _ _ p
  obtain ⟨l,v,z,hv,hvol,hz⟩ := h G p
  obtain ⟨E,hE,hq⟩ := smooth_support_descends f (m+1) z
  exact ⟨l,v,E,hv,hvol,by simpa only [Fintype.card_fin] using hE,hz E hq⟩


/-- Sharp bounds on a smooth Quot parameter scheme with marked support
reconstruction and a closed punctual atlas. -/
theorem smooth_dimension_bounds_from_support_charts {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (X Y : Scheme.{0}) (f : X ⟶ affine K) (q : Y ⟶ affine K)
        [SmoothOfRelativeDimension r f] [LocallyOfFiniteType q],
        MarkedQuotientReconstruction f q (r-1) e n →
        ∀ (ι : QuotScheme.scheme K true (r-1) e n ⟶ Y) (_hι : Topology.IsInducing ι),
          (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤ topologicalKrullDim Y ∧
            topologicalKrullDim Y ≤ ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C₁,h₁⟩ := QuotScheme.affine_dimension_bounds hr hε
  obtain ⟨C₂,h₂⟩ := quot_support_upper (m := r-1) (by omega) hε
  refine ⟨max C₁ C₂,?_⟩
  intro e n he hn K _ X Y f q _ _ h ι hι
  have h₁n := (Nat.mul_le_mul_right e (le_max_left C₁ C₂)).trans hn
  have h₂n := (Nat.mul_le_mul_right e (le_max_right C₁ C₂)).trans hn
  let : SmoothOfRelativeDimension ((r-1)+1) f := by rwa [show (r-1)+1 = r by omega]
  refine ⟨((h₁ e n he h₁n K true).1).trans ?_,?_⟩
  · exact hι.topologicalKrullDim_le
  · rw [affineLeadingDimension_eq (by omega) he]
    exact h₂ e n he h₂n K Y q (marked_support_descent f q h)

end HilbertQuarter.SmoothJets
