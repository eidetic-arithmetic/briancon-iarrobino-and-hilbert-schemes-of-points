import SmoothAffineLocalChart
import PunctualJetCharts
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Constancy of the dimensions used in primary-jet spreading -/

noncomputable section
open scoped TensorProduct
open AlgebraicGeometry

namespace HilbertQuarter.SmoothJets

variable {K F G S : Type} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]
    [CommRing S] [Algebra K S] {r : ℕ}
    [smooth : SmoothOfRelativeDimension r (Spec.algebraMap K S)]

include smooth in
/-- Intrinsic jets at any two field-valued points of the same smooth
relative dimension have the same dimension over their respective fields. -/
theorem smoothAffine_jet_finrank_eq (p : S →ₐ[K] F) (q : S →ₐ[K] G) {d : ℕ} (hd : 0 < d) :
    Module.finrank F (Jet (relativeAugmentation p) d) =
      Module.finrank G (Jet (relativeAugmentation q) d) := by
  obtain ⟨E⟩ := smoothAffine_pointedJet r p hd
  obtain ⟨E'⟩ := smoothAffine_pointedJet r q hd
  let P := MvPolynomial (Fin r) K ⧸ MvPolynomial.idealOfVars (Fin r) K ^ d
  calc
    Module.finrank F (Jet (relativeAugmentation p) d) =
        Module.finrank F (F ⊗[K] P) :=
      (E.trans (polynomialJetBaseChange (K := K) F (Fin r) d).symm).toLinearEquiv.finrank_eq
    _ = Module.finrank K P := Module.finrank_baseChange
    _ = Module.finrank G (G ⊗[K] P) := Module.finrank_baseChange.symm
    _ = Module.finrank G (Jet (relativeAugmentation q) d) :=
      (E'.trans (polynomialJetBaseChange (K := K) G (Fin r) d).symm).toLinearEquiv.finrank_eq.symm

include smooth in
/-- Finite-dimensionality of the jet can be transferred from one
field-valued point to every other point of a smooth affine algebra. -/
theorem smoothAffine_jet_finite_of_point (p : S →ₐ[K] F) (q : S →ₐ[K] G) {d : ℕ} (hd : 0 < d)
    [FiniteDimensional F (Jet (relativeAugmentation p) d)] :
    FiniteDimensional G (Jet (relativeAugmentation q) d) := by
  let _ : Nontrivial (Jet (relativeAugmentation p) d) :=
    (residue_surjective (relativeAugmentation p) hd).nontrivial
  apply FiniteDimensional.of_finrank_pos
  rw [← smoothAffine_jet_finrank_eq (r := r) p q hd]
  exact Module.finrank_pos

end HilbertQuarter.SmoothJets
