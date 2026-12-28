import SmoothPunctualCharts
import FieldQuotients

open AlgebraicGeometry CategoryTheory HilbertQuarter.Overlap
open scoped TensorProduct

namespace HilbertQuarter.SmoothJets.Coordinates

open PolyModule QuotFunctor Coverage

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
  Algebra.TensorProduct.rightAlgebra

variable {K : Type} [Field K] {X : Scheme.{0}} {z : X} {m e n : ℕ}
    {M : Type} [AddCommGroup M] [Module (X.presheaf.stalk z) M]
    [Algebra K (X.presheaf.stalk z)]
    (D : Coordinates K X z m e n M) (A : Type) [CommRing A] [Algebra K A]

local notation "T" => StalkJet X z n
local notation "B" => (A ⊗[K] T)
local notation "V" => baseModule (K := K) (X := X) (z := z) (n := n) (M := M) A

/-- The common value of a normalized chart in the actual finite-neighborhood module. -/
noncomputable def actualKernel (N : Kernel A m e) : Submodule B V :=
  (Submodule.orderIsoMapComap (D.baseEquiv A)).symm (N.map reduceFree)

theorem actualKernel_eq_iff (N N' : Kernel A m e)
    (hN : power A m e n ≤ N) (hN' : power A m e n ≤ N') :
    D.actualKernel A N = D.actualKernel A N' ↔ N = N' := by
  unfold actualKernel
  rw [(Submodule.orderIsoMapComap (D.baseEquiv A)).symm.injective.eq_iff]
  constructor
  · intro h
    have h₁ := Submodule.comap_map_eq_self (ker_reduceFree.trans_le hN)
    have h₂ := Submodule.comap_map_eq_self (ker_reduceFree.trans_le hN')
    exact h₁.symm.trans ((congrArg (Submodule.comap reduceFree) h).trans h₂)
  · exact congrArg (Submodule.map reduceFree)

theorem chartEquiv_val (i : Index m e n) (h : R i K true →ₐ[K] A) :
    ((D.chartEquiv A i) h).val = D.actualKernel A (obj i h) := rfl

/-- The glued maps agree exactly when they define the same quotient kernel of
the actual smooth finite-neighborhood bundle. This holds over arbitrary test rings. -/
theorem glue_eq_iff (i j : Index m e n) (a : R i K true →ₐ[K] A) (b : R j K true →ₐ[K] A) :
    QuotScheme.realize K true i a = QuotScheme.realize K true j b ↔
      ((D.chartEquiv A i) a).val = ((D.chartEquiv A j) b).val := by
  rw [QuotScheme.realize_eq, D.chartEquiv_val, D.chartEquiv_val, D.actualKernel_eq_iff]
  · exact (QuotFunctor.represents i.L K A i.h true a).property.2 rfl
  · exact (QuotFunctor.represents j.L K A j.h true b).property.2 rfl

section Field

variable {F : Type} [Field F] [Algebra K F]

private theorem reducedFiber_iff (N : Submodule (PolynomialJet F m n)
    (Fin e → PolynomialJet F m n)) :
    Nonempty (Module.Basis (Fin n) F ((Fin e → PolynomialJet F m n) ⧸ N)) ↔
      QuotPoint n true (N.comap reduceFree) := by
  let Q := reducedQuotientEquiv N
  constructor
  · rintro ⟨b⟩
    let b' := b.map Q.symm
    refine ⟨Module.Finite.of_basis b', by simpa using Module.finrank_eq_card_basis b', ?_⟩
    intro _
    rw [← ker_reduceFree]
    intro a ha
    change reduceFree a ∈ N
    rw [LinearMap.mem_ker.mp ha]
    exact N.zero_mem
  · intro h
    let : Module.Finite F (Target (N.comap reduceFree)) := h.1
    exact ⟨(Module.finBasisOfFinrankEq F _ h.2.1).map Q⟩

private noncomputable def reducedFiberEquiv :
    FreeQuotientKernels F (PolynomialJet F m n) (Fin e → PolynomialJet F m n) n ≃
      {N : Kernel F m e // QuotPoint n true N} where
  toFun N := ⟨N.val.comap reduceFree, (reducedFiber_iff N.val).mp N.property⟩
  invFun N := ⟨N.val.map reduceFree, (reducedFiber_iff _).mpr (by
    rw [Submodule.comap_map_eq_self (ker_reduceFree.trans_le (N.property.2.2 rfl))]
    exact N.property)⟩
  left_inv N := Subtype.ext (Submodule.map_comap_eq_of_surjective reduceFree_surjective N.val)
  right_inv N := Subtype.ext
    (Submodule.comap_map_eq_self (ker_reduceFree.trans_le (N.property.2.2 rfl)))

/-- Every field point of the actual glued punctual scheme classifies a quotient of
the smooth finite-neighborhood bundle, and every length-`n` quotient occurs. -/
noncomputable def fieldEquiv :
    QuotScheme.Points K true F m e n ≃ FreeQuotientKernels F (F ⊗[K] T)
      (baseModule (K := K) (X := X) (z := z) (n := n) (M := M) F) n := by
  let P := (QuotScheme.fieldEquiv K true F m e n).trans reducedFiberEquiv.symm
  let Q := freeQuotientKernelsEquiv (K := F) (R := F ⊗[K] T)
    (M := baseModule (K := K) (X := X) (z := z) (n := n) (M := M) F)
    (D.baseAlg F) (D.baseEquiv F) n
  exact P.trans Q.symm

end Field

end HilbertQuarter.SmoothJets.Coordinates
