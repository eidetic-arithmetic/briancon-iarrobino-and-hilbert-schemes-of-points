import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Finiteness of support from its restrictions to a cover of the base -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.RelativeQuotRestriction

universe u

variable {X T U Z : Scheme.{u}} (I : X.IdealSheafData)
    (f : X ⟶ T) (j : U ⟶ T)

/-- A closed support embedding into the restricted ambient scheme has the
canonical pullback square over the base if its kernel is the pulled-back
ambient ideal. The factorization also identifies its map to the ambient scheme. -/
theorem support_isPullback_of_comap_eq_ker
    (i : Z ⟶ pullback f j) [IsClosedImmersion i]
    (h : I.comap (pullback.fst f j) = i.ker) :
    ∃ k : Z ⟶ I.subscheme,
      k ≫ I.subschemeι = i ≫ pullback.fst f j ∧
      IsPullback k (i ≫ pullback.snd f j) (I.subschemeι ≫ f) j := by
  let p := pullback.fst f j
  let v := pullback.fst p I.subschemeι
  have hv : v.ker = i.ker := h
  let l := IsClosedImmersion.lift v i hv.le
  let k := l ≫ pullback.snd p I.subschemeι
  have hk : k ≫ I.subschemeι = i ≫ p := by
    rw [Category.assoc, ← pullback.condition, IsClosedImmersion.lift_fac_assoc]
  have htop : IsPullback i k p I.subschemeι :=
    isPullback_of_isClosedImmersion i I.subschemeι k p hk.symm
      (by rw [I.ker_subschemeι]; exact h)
  exact ⟨k, hk, htop.flip.paste_vert (IsPullback.of_hasPullback f j)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A scheme-theoretic support is finite over the base if it is identified
with finite closed support embeddings over the members of a base open cover. -/
theorem finite_subscheme_of_openCover (𝒰 : T.OpenCover)
    (Z : 𝒰.I₀ → Scheme.{u}) (i : ∀ a, Z a ⟶ pullback f (𝒰.f a))
    [∀ a, IsClosedImmersion (i a)]
    (hker : ∀ a, I.comap (pullback.fst f (𝒰.f a)) = (i a).ker)
    (hfin : ∀ a, IsFinite (i a ≫ pullback.snd f (𝒰.f a))) :
    IsFinite (I.subschemeι ≫ f) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsFinite.{u}) 𝒰
  intro a
  obtain ⟨_, _, h⟩ := support_isPullback_of_comap_eq_ker I f (𝒰.f a) (i a) (hker a)
  let := hfin a
  have hcomp : IsFinite (h.isoPullback.inv ≫ i a ≫ pullback.snd f (𝒰.f a)) := inferInstance
  simpa only [h.isoPullback_inv_snd, Scheme.Cover.pullbackHom] using hcomp

end HilbertQuarter.RelativeQuotRestriction
