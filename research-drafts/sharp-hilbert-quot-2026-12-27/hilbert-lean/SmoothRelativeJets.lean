import SmoothJets
import Mathlib.RingTheory.TensorProduct.Maps

open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

variable {K S A : Type*} [CommRing K] [CommRing S] [CommRing A] [Algebra K S] [Algebra K A]

/-- The augmentation of a base-changed algebra specified by a point over the test ring. -/
noncomputable def relativeAugmentation (x : S →ₐ[K] A) : A ⊗[K] S →ₐ[A] A :=
  Algebra.TensorProduct.lift (R := K) (A := A) (AlgHom.id A A) x (fun _ _ => .all ..)

@[simp] theorem relativeAugmentation_tmul (x : S →ₐ[K] A) (a : A) (s : S) :
    relativeAugmentation x (a ⊗ₜ[K] s) = a * x s := rfl

/-- The finite neighborhood of a section of an arbitrary affine base change.
It retains the given relative dimension over a possibly nonreduced test ring. -/
theorem standardSmooth_relativeJet (r : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension r K S]
    (x : S →ₐ[K] A) {n : ℕ} (hn : 0 < n) :
    Nonempty (Jet (relativeAugmentation x) n ≃ₐ[A]
      (MvPolynomial (Fin r) A ⧸ MvPolynomial.idealOfVars (Fin r) A ^ n)) :=
  standardSmooth_jet r (relativeAugmentation x) hn

end HilbertQuarter.SmoothJets
