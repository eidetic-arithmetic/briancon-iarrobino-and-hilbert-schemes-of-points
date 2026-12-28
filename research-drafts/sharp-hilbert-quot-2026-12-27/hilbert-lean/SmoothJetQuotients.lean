import SmoothBundleJets
import Mathlib.LinearAlgebra.Quotient.Basic

namespace HilbertQuarter.SmoothJets

section Transport

variable {K R S M N : Type*} [CommRing K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    [Module K M] [Module K N] [IsScalarTower K R M] [IsScalarTower K S N]
    (F : R ≃ₐ[K] S)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Semilinear transport over an algebra isomorphism preserves the action of the base. -/
def baseLinearEquiv (E : M ≃ₛₗ[(F.toRingEquiv : R →+* S)] N) : M ≃ₗ[K] N where
  __ := E.toAddEquiv
  map_smul' c m := by
    change E (c • m) = c • E m
    rw [← algebraMap_smul R c m, E.map_smulₛₗ]
    change F (algebraMap K R c) • E m = _
    rw [F.commutes, algebraMap_smul]

/-- The order isomorphism on kernels induced by semilinear transport also induces
a linear equivalence of the corresponding quotients over the base. -/
def quotientBaseLinearEquiv (E : M ≃ₛₗ[(F.toRingEquiv : R →+* S)] N) (L : Submodule R M) :
    (M ⧸ L) ≃ₗ[K] (N ⧸ Submodule.orderIsoMapComap E L) :=
  baseLinearEquiv F (Submodule.Quotient.equiv L (Submodule.orderIsoMapComap E L) E rfl)

/-- Kernels whose quotient is free of a specified finite rank over the base algebra.
This includes field-valued punctual quotient points and affine test-ring points
with a free target. -/
def FreeQuotientKernels (K : Type*) (R : Type*) (M : Type*) [CommRing K] [CommRing R]
    [Algebra K R] [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M] (q : ℕ) :=
  { L : Submodule R M // Nonempty (Module.Basis (Fin q) K (M ⧸ L)) }

/-- The equivalence of pointed jet modules preserves quotients with a free
rank-`q` target over any base algebra. -/
def freeQuotientKernelsEquiv (E : M ≃ₛₗ[(F.toRingEquiv : R →+* S)] N) (q : ℕ) :
    FreeQuotientKernels K R M q ≃ FreeQuotientKernels K S N q :=
  Equiv.subtypeEquiv (Submodule.orderIsoMapComap E).toEquiv (fun L => by
    let L' := quotientBaseLinearEquiv F E L
    exact ⟨fun ⟨b⟩ => ⟨b.map L'⟩, fun ⟨b⟩ => ⟨b.map L'.symm⟩⟩)

end Transport

end HilbertQuarter.SmoothJets
