import SmoothAwayJets
import SmoothSchemeJets

/-! # Principal standard-smooth charts of a smooth affine scheme -/

open scoped TensorProduct
open AlgebraicGeometry

namespace HilbertQuarter.SmoothJets

universe u

variable {K S : Type u} [CommRing K] [CommRing S] [Algebra K S]

local notation "structuralMap" => Spec.map (CommRingCat.ofHom (algebraMap K S))

/-- A smooth affine morphism of fixed relative dimension admits a cover by
principal opens whose coordinate rings are standard smooth of that dimension. -/
theorem smoothAffine_principalCover (r : ℕ) [SmoothOfRelativeDimension r structuralMap] :
    ∃ U : Set S, Ideal.span U = ⊤ ∧
      ∀ g ∈ U, Algebra.IsStandardSmoothOfRelativeDimension r K (Localization.Away g) := by
  have h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension r) (algebraMap K S) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension r)
      (φ := CommRingCat.ofHom (algebraMap K S))).mp inferInstance
  obtain ⟨U,hU,h⟩ := h
  refine ⟨U,hU,fun g hg => ?_⟩
  apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap r).mp
  rw [IsScalarTower.algebraMap_eq K S (Localization.Away g)]
  exact h g hg

/-- A field-valued point of a smooth affine scheme lies in a principal
standard-smooth chart of the same relative dimension, defined over the base. -/
theorem smoothAffine_local_chart (r : ℕ) [SmoothOfRelativeDimension r structuralMap]
    {F : Type u} [Field F] [Algebra K F] (x : S →ₐ[K] F) :
    ∃ g : S, IsUnit (x g) ∧
      Algebra.IsStandardSmoothOfRelativeDimension r K (Localization.Away g) := by
  obtain ⟨U,hU,h⟩ := smoothAffine_principalCover (K := K) (S := S) r
  by_contra! hc
  have hker : Ideal.span U ≤ RingHom.ker x.toRingHom := Ideal.span_le.mpr fun g hg =>
    RingHom.mem_ker.mpr (not_ne_iff.mp (fun hne => hc g (isUnit_iff_ne_zero.mpr hne) (h g hg)))
  rw [hU] at hker
  have he := RingHom.mem_ker.mp (hker (show (1 : S) ∈ (⊤ : Ideal S) from trivial))
  exact one_ne_zero ((map_one x).symm.trans he)

/-- At a field-valued point, a smooth affine algebra has a pointed
jet with the given number of polynomial parameters. The coordinates come
from a principal chart defined over the original base. -/
theorem smoothAffine_pointedJet (r : ℕ) [SmoothOfRelativeDimension r structuralMap]
    {F : Type u} [Field F] [Algebra K F] (x : S →ₐ[K] F)
    {n : ℕ} (hn : 0 < n) :
    Nonempty (Jet (relativeAugmentation x) n ≃ₐ[F]
      (MvPolynomial (Fin r) F ⧸ MvPolynomial.idealOfVars (Fin r) F ^ n)) := by
  obtain ⟨g,hg,hs⟩ := smoothAffine_local_chart r x
  let := hs
  obtain ⟨E⟩ := standardSmooth_relativeJet r (awaySection g x hg) hn
  exact ⟨(awayJetEquiv g x hg hn).trans E⟩

end HilbertQuarter.SmoothJets
