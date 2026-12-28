import SmoothQuotCover

/-! # Gluing whole-support quotient models -/
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme

open PolyModule Mesh

/-- A chart overlap is specified by comparison on all scheme-valued
points. The equivalence relation includes the triple-overlap identity. -/
structure QuotOverlapAtlas (K : Type) [Field K] (r e n : ℕ) where
  J : Type
  ambientVariables : J → ℕ
  relations : ∀ i, Ideal (Pol K (ambientVariables i))
  nontrivial : ∀ i, Nontrivial (Pol K (ambientVariables i) ⧸ relations i)
  smooth : ∀ i, SmoothOfRelativeDimension r
    (Spec.algebraMap K (Pol K (ambientVariables i) ⧸ relations i))
  compare : ∀ {T : Scheme.{0}}, Setoid
    ((i : J) × (T ⟶ (presentedConditions (e := e) (n := n) (relations i)).cutScheme))
  own : ∀ {T i} (a b : T ⟶ (presentedConditions (e := e) (n := n) (relations i)).cutScheme),
    compare.r ⟨i,a⟩ ⟨i,b⟩ → a = b
  restrict : ∀ {T S i j} (a : T ⟶ (presentedConditions (e := e) (n := n) (relations i)).cutScheme)
      (b : T ⟶ (presentedConditions (e := e) (n := n) (relations j)).cutScheme),
    compare.r ⟨i,a⟩ ⟨j,b⟩ → ∀ k : S ⟶ T, compare.r ⟨i,k ≫ a⟩ ⟨j,k ≫ b⟩
  intersection : ∀ i (_j : J), (presentedConditions (e := e) (n := n) (relations i)).cutScheme.Opens
  other : ∀ i j, ∃ a : (intersection i j).toScheme ⟶
      (presentedConditions (e := e) (n := n) (relations j)).cutScheme,
    compare.r ⟨i,(intersection i j).ι⟩ ⟨j,a⟩
  factor : ∀ {T i j} (a : T ⟶ (presentedConditions (e := e) (n := n) (relations i)).cutScheme)
      (b : T ⟶ (presentedConditions (e := e) (n := n) (relations j)).cutScheme),
    compare.r ⟨i,a⟩ ⟨j,b⟩ → ∃ k : T ⟶ (intersection i j).toScheme, k ≫ (intersection i j).ι = a

namespace QuotOverlapAtlas

variable {K : Type} [Field K] {r e n : ℕ} (D : QuotOverlapAtlas K r e n)

def atlas : OpenAtlas.{0} where
  I := D.J
  U i := (presentedConditions (e := e) (n := n) (D.relations i)).cutScheme
  value T := Quotient (D.compare (T := T))
  point i a := Quotient.mk _ ⟨i,a⟩
  injective i a b h := D.own a b (Quotient.exact h)
  stable a b h g := Quotient.sound (D.restrict a b (Quotient.exact h) g)
  V i j := (D.intersection i j).toScheme
  ι i j := (D.intersection i j).ι
  isOpen i j := inferInstance
  other i j := by obtain ⟨a,h⟩ := D.other i j; exact ⟨a,Quotient.sound h⟩
  lift a b h := D.factor a b (Quotient.exact h)

def glued : Scheme.{0} := D.atlas.glue.glued

theorem glued_equal_iff {T : Scheme.{0}} (i j : D.J)
    (a : T ⟶ D.atlas.U i) (b : T ⟶ D.atlas.U j) :
    a ≫ D.atlas.glue.ι i = b ≫ D.atlas.glue.ι j ↔ D.compare.r ⟨i,a⟩ ⟨j,b⟩ :=
  (D.atlas.glue_iff i j a b).trans ⟨Quotient.exact,Quotient.sound⟩

theorem dimension_bounds {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (D : QuotOverlapAtlas K r e n) [Nonempty D.glued],
        (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤ topologicalKrullDim D.glued ∧
          topologicalKrullDim D.glued ≤ ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C,hC⟩ := smooth_covered_dimension_bounds hr hε
  refine ⟨C,?_⟩
  intro e n he hn K _ D _
  exact hC e n he hn K D.glued D.atlas.glue.openCover
    (fun i => ⟨D.ambientVariables i,D.relations i,D.nontrivial i,D.smooth i,⟨Iso.refl _⟩⟩)

end QuotOverlapAtlas
end HilbertQuarter.QuotScheme
