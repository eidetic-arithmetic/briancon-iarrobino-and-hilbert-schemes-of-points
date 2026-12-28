import ChartRank

/-! # The affine closure of a normalized chart point -/

noncomputable section
open scoped Cardinal
namespace HilbertQuarter.Mesh

open Algebra ChartRing ChartPoints MatrixChart Jets Monomial

attribute [local instance] varType

/-- The prime ideal of the generic chart evaluation defines a closed
irreducible affine subscheme of exactly the tuple's parameter dimension. -/
theorem punctualChartClosure_dimension (K : Type) [Field K] {m e n D : ℕ}
    (L : Frame m e) [Finite (Col L)] (hL : Valid L n) {F : Type} [Field F] [Algebra K F]
    (x : Cell L → F) (hx : Normal L n true (ops L x) (generators L x))
    (hD : Parameters.count K x = (D : Cardinal)) :
    let f := (ChartPoints.points K F L hL true).symm ⟨x, hx⟩
    let P := RingHom.ker (f.toRingHom)
    P.IsPrime ∧ ringKrullDim (ChartRing.Ring K L n true ⧸ P) = (D : WithBot ℕ∞) := by
  let f := (ChartPoints.points K F L hL true).symm ⟨x, hx⟩
  let _ := Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hx' : ChartPoints.points K F L hL true f = ⟨x, hx⟩ :=
    (ChartPoints.points K F L hL true).apply_symm_apply ⟨x, hx⟩
  have ht : trdeg K f.range = (D : Cardinal) := by
    rw [← ChartRank.entries K L hL true f, hx']
    exact hD
  refine ⟨RingHom.ker_isPrime f, ?_⟩
  change ringKrullDim (ChartRing.Ring K L n true ⧸ RingHom.ker (f.toRingHom)) = _
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange f).toRingEquiv,
    (AffineRank.normal K f.range).1, ht, Cardinal.toNat_natCast]

end HilbertQuarter.Mesh
