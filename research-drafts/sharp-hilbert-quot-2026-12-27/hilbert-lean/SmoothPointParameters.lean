import FieldPointDimension

/-! # Descent of the parameter field of an affine chart point -/
open AlgebraicGeometry CategoryTheory
open scoped Cardinal

namespace HilbertQuarter.FieldPointDimension.AffinePresentation
open AffineTest
variable {K G E : Type} [Field K] [Field G] [Field E] [Algebra K G] [Algebra K E]
    {Y : Scheme.{0}} {q : Y ⟶ affine K}

theorem realize_trdeg_le_of_descent (P : AffinePresentation q) (i : P.I)
    (g : letI := P.chartAlgebra i; P.ring i →ₐ[K] G)
    (j : E →ₐ[K] G) (u : Points q E)
    (h : changeField j u = P.realize i g) :
    let := P.chartAlgebra i
    Algebra.trdeg K g.range ≤ Algebra.trdeg K E := by
  let := P.chartAlgebra i
  have hr : u.val (default : affine E) ∈ Set.range (P.map i) := by
    have he := congrArg (fun (p : Points q G) => p.val (default : affine G)) h
    change u.val (spec j.toRingHom (default : affine G)) =
      P.map i (spec g.toRingHom (default : affine G)) at he
    rw [show spec j.toRingHom (default : affine G) = (default : affine E) from Subsingleton.elim _ _] at he
    exact ⟨_,he.symm⟩
  obtain ⟨b,hb⟩ := P.factor_in i u hr
  rw [← hb, P.changeField_realize] at h
  have hc := P.realize_injective i h
  let f := (j.comp b.range.val).rangeRestrict
  have hrange : (j.comp b.range.val).range = g.range := by
    rw [← hc]
    exact (AffineRank.range_comp _ b.rangeRestrict_surjective (j.comp b.range.val)).symm
  rw [← hrange]
  exact (trdeg_le_of_surjective f (j.comp b.range.val).rangeRestrict_surjective).trans
    (trdeg_le_of_injective b.range.val Subtype.val_injective)

end HilbertQuarter.FieldPointDimension.AffinePresentation
