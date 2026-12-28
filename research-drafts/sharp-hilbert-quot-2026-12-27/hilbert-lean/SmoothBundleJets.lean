import SmoothSchemeJets
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.LocalRing.Module

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

universe u v

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- The coordinate ring of the finite neighborhood at a point. -/
abbrev StalkJet (X : Scheme.{u}) (z : X) (n : ℕ) :=
  X.presheaf.stalk z ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk z) ^ n

/-- A fiberwise trivialization over a local ring restricts to every finite neighborhood.
Finite flatness is enough to obtain the basis at the stalk. -/
theorem finite_flat_stalk_jet_basis (z : X) (n : ℕ) (M : Type v) [AddCommGroup M]
    [Module (X.presheaf.stalk z) M] [Module.Finite (X.presheaf.stalk z) M]
    [Module.Flat (X.presheaf.stalk z) M] :
    Nonempty (Module.Basis (Fin (Module.finrank (X.presheaf.stalk z) M))
      (StalkJet X z n) (StalkJet X z n ⊗[X.presheaf.stalk z] M)) := by
  let : Module.Free (X.presheaf.stalk z) M := Module.free_of_flat_of_isLocalRing
  exact ⟨(Module.finBasis (X.presheaf.stalk z) M).baseChange (StalkJet X z n)⟩

/-- Transport coordinates of a finite free module across an algebra isomorphism. -/
noncomputable def coordinatesEquiv {B R S M : Type*} [CommRing B] [CommRing R] [CommRing S] [Algebra B R]
    [Algebra B S] [AddCommGroup M] [Module R M] {e : ℕ}
    (F : R ≃ₐ[B] S) (b : Module.Basis (Fin e) R M) :
    letI := RingHomInvPair.of_ringEquiv F.toRingEquiv
    letI := RingHomInvPair.of_ringEquiv_symm F.toRingEquiv
    M ≃ₛₗ[(F.toRingEquiv : R →+* S)] (Fin e → S) := by
  letI := RingHomInvPair.of_ringEquiv F.toRingEquiv
  letI := RingHomInvPair.of_ringEquiv_symm F.toRingEquiv
  exact {
    toFun m i := F (b.equivFun m i)
    invFun p := b.equivFun.symm (fun i => F.symm (p i))
    left_inv m := by simp
    right_inv p := by
      funext i
      change F ((b.equivFun (b.equivFun.symm (fun j => F.symm (p j)))) i) = p i
      rw [LinearEquiv.apply_symm_apply, F.apply_symm_apply]
    map_add' m t := by ext i; simp
    map_smul' r m := by ext i; simp }

/-- A finite-flat bundle stalk of a prescribed rank, restricted to a rational smooth
finite neighborhood, is the corresponding free module over truncated polynomials. -/
theorem smooth_bundle_jet (f : X ⟶ Spec (CommRingCat.of K)) (r : ℕ)
    [SmoothOfRelativeDimension r f] (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : s ≫ f = 𝟙 _) {n : ℕ} (hn : 0 < n)
    (M : Type v) [AddCommGroup M] [Module (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) M]
    [Module.Finite (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) M]
    [Module.Flat (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) M]
    (e : ℕ) (he : Module.finrank (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) M = e) :
    let z := s (IsLocalRing.closedPoint K)
    letI := (stalkScalars f z).toAlgebra
    let T := StalkJet X z n
    let P := MvPolynomial (Fin r) K ⧸ MvPolynomial.idealOfVars (Fin r) K ^ n
    ∃ F : T ≃ₐ[K] P,
      letI := RingHomInvPair.of_ringEquiv F.toRingEquiv
      letI := RingHomInvPair.of_ringEquiv_symm F.toRingEquiv
      Nonempty ((T ⊗[X.presheaf.stalk z] M) ≃ₛₗ[(F.toRingEquiv : T →+* P)] (Fin e → P)) := by
  let z := s (IsLocalRing.closedPoint K)
  let : Algebra K (X.presheaf.stalk z) := (stalkScalars f z).toAlgebra
  obtain ⟨F⟩ := smooth_stalk_jet f r s hs hn
  obtain ⟨b⟩ := finite_flat_stalk_jet_basis z n M
  exact ⟨F, ⟨coordinatesEquiv F (he ▸ b)⟩⟩

end HilbertQuarter.SmoothJets
