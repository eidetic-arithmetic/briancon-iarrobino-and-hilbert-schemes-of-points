import Mathlib.RingTheory.Grassmannian
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Grassmannian base change as the span of coefficient images -/

noncomputable section
open scoped TensorProduct
open Module LinearMap TensorProduct.AlgebraTensorModule

namespace HilbertQuarter

variable {K H A B : Type} [Field K] [AddCommGroup H] [Module K H]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] {q : ℕ} (φ : A →ₐ[K] B)

/-- The relation plane after base change is the span of the coefficient
images, with no flatness requirement on the coefficient map. -/
theorem grassmannianMap_span (N : Grassmannian A (A ⊗[K] H) q) :
    (Grassmannian.map φ N).toSubmodule =
      Submodule.span B (φ.toLinearMap.rTensor H '' (N.toSubmodule : Set (A ⊗[K] H))) := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq K A B)
  let E := cancelBaseChange K A B B H
  have hker : (N.toSubmodule.mkQ.baseChange B).ker = N.toSubmodule.baseChange B := by
    ext x
    change x ∈ (N.toSubmodule.mkQ.lTensor B).ker ↔ x ∈ (N.toSubmodule.subtype.lTensor B).range
    rw [lTensor_mkQ]
  have hE (x : A ⊗[K] H) : E ((1 : B) ⊗ₜ[A] x) = φ.toLinearMap.rTensor H x := by
    induction x using TensorProduct.inductionOn <;>
      simp_all [E, cancelBaseChange_tmul, Algebra.smul_def, TensorProduct.tmul_add]
    rfl
  rw [Grassmannian.map_toSubmodule, Grassmannian.baseChangeMkQ, LinearMap.ker_comp, hker]
  change (N.toSubmodule.baseChange B).comap E.symm.toLinearMap = _
  rw [← Submodule.map_equiv_eq_comap_symm E, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, TensorProduct.mk_apply]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (hE z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, hE z⟩

end HilbertQuarter
