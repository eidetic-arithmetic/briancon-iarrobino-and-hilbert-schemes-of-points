import RelativeQuotPushforwardMate
import RelativeQuotAffinePushforwardNaturality

/-! # The affine pushforward base-change mate on marked maps -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HilbertQuarter.RelativeQuotRestriction

variable (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C]

private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap A B))
private abbrev g := Spec.map (CommRingCat.ofHom (algebraMap A C))
private abbrev i := Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] C)))
private abbrev j := Spec.map (CommRingCat.ofHom
  (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom)

/-- The canonical affine base-change map given by the pullback–pushforward adjunctions. -/
abbrev affinePushforwardCanonicalComparison (M : ModuleCat.{0} B) :
    (Scheme.Modules.pullback (g A C)).obj
        ((Scheme.Modules.pushforward (f A B)).obj (tilde M)) ⟶
      (Scheme.Modules.pushforward (j A B C)).obj
        ((Scheme.Modules.pullback (i A B C)).obj (tilde M)) :=
  modulePushforwardBaseChangeMate (affineTensor_isPullback A B C).w (tilde M)

/-- The equality of the affine base-change mate and the explicit tensor-product comparison. -/
def AffinePushforwardCanonicalComparisonGoal (M : ModuleCat.{0} B) : Prop :=
  affinePushforwardCanonicalComparison A B C M =
    (affineTildePushforwardBaseChange A B C M).hom

/-- Transport of an ambient marking through the canonical affine base-change map. -/
abbrev affinePushforwardCanonicalComparison_marked (M : ModuleCat.{0} B)
    {E : (Spec (CommRingCat.of A)).Modules}
    (q : E ⟶ (Scheme.Modules.pushforward (f A B)).obj (tilde M)) :=
  @modulePushforwardBaseChangeMate_marked _ _ _ _ (i A B C) (j A B C) (f A B) (g A C)
    (affineTensor_isPullback A B C).w (tilde M) E q

end HilbertQuarter.RelativeQuotRestriction
