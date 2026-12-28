import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Finite support for affine families of finite modules -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.AffineSheafQuotient

universe u
variable (A S V : Type u) [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup V] [Module S V] [Module A V] [IsScalarTower A S V]
    [Module.Finite A V] [Algebra.FiniteType A S]

/-- The annihilator cuts out a finite scheme over the coefficient ring.
No Noetherian hypothesis on the coefficient ring is required. -/
theorem finite_annihilator_quotient : Module.Finite A (S ⧸ Module.annihilator S V) := by
  let ρ : S →ₐ[A] Module.End A V := Algebra.lsmul (A := S) A A V
  have hk : RingHom.ker ρ.toRingHom = Module.annihilator S V := by
    ext a
    rw [RingHom.mem_ker, Module.mem_annihilator]
    change ρ a = 0 ↔ _
    rw [LinearMap.ext_iff]
    simp only [ρ, Algebra.lsmul_apply, LinearMap.zero_apply]
  let B := S ⧸ Module.annihilator S V
  let φ : B →ₐ[A] Module.End A V := Ideal.Quotient.liftₐ _ ρ (fun r h =>
    RingHom.mem_ker.mp (hk.symm ▸ h))
  have hφ : Function.Injective φ :=
    RingHom.lift_injective_of_ker_le_ideal _ _ hk.le
  let h : Algebra.IsIntegral A B := Algebra.IsIntegral.of_injective φ hφ
  exact h.finite

/-- The scheme-theoretic annihilator support is finite over the affine test scheme. -/
theorem finite_annihilator_support :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (S ⧸ Module.annihilator S V)))) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (finite_annihilator_quotient A S V))

end HilbertQuarter.AffineSheafQuotient
