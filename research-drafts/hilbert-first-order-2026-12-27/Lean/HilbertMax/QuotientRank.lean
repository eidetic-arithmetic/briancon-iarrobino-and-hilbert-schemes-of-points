import HilbertMax.FlatGraph

/-!
# Free quotient and presentation

The presentation condition used in constructing deformations is
equivalent to the ordinary linear isomorphism on the quotient.
-/

noncomputable section
namespace HilbertMax.FirstOrder
open Module
open scoped DualNumber

variable {n : ℕ}

def FreeQuotient (D : Type*) [CommRing D] {A : Type*} [CommRing A] [Algebra D A]
    (J : Ideal A) (n : ℕ) : Prop := Nonempty ((A ⧸ J) ≃ₗ[D] (Fin n → D))

theorem free_quotient_iff (D : Type*) [CommRing D] {A : Type*} [CommRing A] [Algebra D A]
    (J : Ideal A) :
    FreeQuotient D J n ↔ ∃ q : A →ₗ[D] (Fin n → D), Function.Surjective q ∧
      LinearMap.ker q = J.restrictScalars D := by
  let e := Submodule.Quotient.restrictScalarsEquiv D J
  let P := J.restrictScalars D
  constructor
  · rintro ⟨f⟩
    let g := e.trans f
    refine ⟨g.toLinearMap.comp P.mkQ,g.surjective.comp P.mkQ_surjective,?_⟩
    ext x
    rw [LinearMap.mem_ker,LinearMap.comp_apply]
    exact (map_eq_zero_iff g.toLinearMap g.injective).trans (Submodule.Quotient.mk_eq_zero P)
  rintro ⟨q,hq,he⟩
  have h := q.quotKerEquivOfSurjective hq
  rw [he] at h
  exact ⟨e.symm.trans h⟩

theorem freeFiber_iff {r : ℕ} {K : Type*} [Field K] (J : Ideal (Thick K r)) :
    FreeFiber J n ↔ FreeQuotient K[ε] (A := Thick K r) J n :=
  (@free_quotient_iff n K[ε] inferInstance (Thick K r) inferInstance inferInstance J).symm

end HilbertMax.FirstOrder
