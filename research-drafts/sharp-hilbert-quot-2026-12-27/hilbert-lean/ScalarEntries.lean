import FlagCost
import Subquotient

/-!
# Coefficient-field linear images of graphs
-/
noncomputable section
namespace HilbertQuarter
open Plucker Matrix

variable {K L I J H : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [DecidableEq I]
   [Fintype J] [DecidableEq J]

namespace Plucker

def remainder (W : Submodule L (I → L)) : (I → L) →ₗ[L] (I → L) :=
  LinearMap.id - (basis W).mulVecLin.comp (LinearMap.funLeft L L Subtype.val)

theorem residual (W : Submodule L (I → L)) (v : I → L) :
    v - remainder W v ∈ W := by
  change v - (v - (basis W).mulVecLin (v ∘ Subtype.val)) ∈ W
  rw [sub_sub_cancel]
  exact (space_basis W).le (show (basis W).mulVecLin (v ∘ Subtype.val) ∈ space (basis W)
    from ⟨_,rfl⟩)

theorem remainder_zero {W : Submodule L (I → L)} {v : I → L} :
    remainder W v = 0 ↔ v ∈ W := by
  constructor
  · intro hv
    simpa only [hv,sub_zero] using residual W v
  · intro hv
    exact sub_eq_zero.mpr (expand (pivot_basis W) ((space_basis W).ge hv)).symm

variable {E : IntermediateField K L} {A : Submodule L (I → L)}

theorem Defined.entry (h : Defined E A) (i : I) (j : pivots A) : basis A i j ∈ E :=
  (over_iff _ A).mp h (i,j)

theorem Defined.commute_remainder (h : Defined E A) (f : L →ₗ[E] L) (v : I → L) :
    f ∘ remainder A v = remainder A (f ∘ v) := by
  have he := commute_matrix (X := basis A) h.entry f (v ∘ Subtype.val)
  ext i
  change f (v i - ((basis A) *ᵥ (v ∘ Subtype.val)) i) =
    f (v i) - ((basis A) *ᵥ ((f ∘ v) ∘ Subtype.val)) i
  rw [map_sub]
  exact congrArg (f (v i) - ·) (congrFun he i)

omit [Fintype J] [DecidableEq J] in
theorem Defined.test (h : Defined E A) (Z : (I → L) →ₗ[L] (J → L)) (B : Submodule L (J → L))
    (hv : ∀ v ∈ A, (∀ i, v i ∈ E) → Z v ∈ B) : A ≤ B.comap Z := by
  have hm (j : pivots A) : (basis A).col j ∈ B.comap Z :=
    hv _ ((space_basis A).le (column _ j)) (fun i => h.entry i j)
  exact (space_basis A).ge.trans (space_le hm)

end Plucker

namespace Invariant

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem Rational.values {T : (I → L) →ₗ[L] (J → L)} (h : Rational K T)
    {E : IntermediateField K L} {v : I → L} (hv : ∀ i, v i ∈ E) (j : J) :
    T v j ∈ E := by
  apply (scalar_mem _ _).mpr
  intro f
  have he : f ∘ v = f 1 • v :=
    funext fun i => ((scalar_mem _ _).mp (hv i) f).trans (mul_comm _ _)
  have hh := h E f v
  rw [he,map_smul] at hh
  exact (congrFun hh j).trans (mul_comm _ _)

def onEntries {E : IntermediateField K L} (f : L →ₗ[E] L)
    (Z : (I → L) →ₗ[L] (J → L)) : (I → L) →ₗ[L] (J → L) :=
  (Pi.basisFun L I).constr L fun i => f ∘ Z (Pi.single i 1)

omit [Fintype J] [DecidableEq J] in
theorem entries_apply {E : IntermediateField K L} (f : L →ₗ[E] L)
    (Z : (I → L) →ₗ[L] (J → L)) {v : I → L} (hv : ∀ i, v i ∈ E) :
    onEntries f Z v = f ∘ Z v := by
  have hv' := (Pi.basisFun L I).sum_repr v
  calc
    _ = onEntries f Z (∑ i, (Pi.basisFun L I).repr v i • Pi.basisFun L I i) :=
      congrArg _ hv'.symm
    _ = f ∘ Z (∑ i, (Pi.basisFun L I).repr v i • Pi.basisFun L I i) := by
      ext j
      simp only [map_sum,map_smul,Pi.basisFun_repr,onEntries,Module.Basis.constr_basis,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
      simp only [Pi.basisFun_apply]
      exact Finset.sum_congr rfl fun i _ => (commute_scalar f (hv i) _).symm
    _ = _ := by rw [hv']

end Invariant
end HilbertQuarter
