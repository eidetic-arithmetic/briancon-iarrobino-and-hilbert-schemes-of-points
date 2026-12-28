import GrassmannianBaseChangeSpan
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-! # Extending a Grassmannian relation plane into a fixed ambient module -/

noncomputable section
open scoped TensorProduct
open Module LinearMap

namespace HilbertQuarter

variable {K H M : Type} [Field K]
    [AddCommGroup H] [Module K H] [Module.Finite K H]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    {A : Type} [CommRing A] [Algebra K A]
    {q : ℕ} (i : H →ₗ[K] M) (hi : Function.Injective i)

omit [Module.Finite K H] [Module.Finite K M] in
include hi in
private theorem injection_baseChange : Function.Injective (i.baseChange A) := by
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap i hi

/-- Extending a chosen relation plane into a finite-dimensional vector
space preserves finite projectivity. Its quotient rank grows by the
dimension of a ground-field complement. -/
def grassmannianExtend (N : Grassmannian A (A ⊗[K] H) q) :
    Grassmannian A (A ⊗[K] M) (q + (finrank K M - finrank K H)) := by
  classical
  let C := (Submodule.exists_isCompl i.range).choose
  have hC := (Submodule.exists_isCompl i.range).choose_spec
  let E₀ : (H × C) ≃ₗ[K] M :=
    ((LinearEquiv.ofInjective i hi).prodCongr (LinearEquiv.refl K C)).trans
      (Submodule.prodEquivOfIsCompl i.range C hC)
  have hE₀ (x : H) : E₀ (x, 0) = i x := by
    simp [E₀, Submodule.coe_prodEquivOfIsCompl']
  have hdim : finrank K C = finrank K M - finrank K H := by
    have hh := E₀.finrank_eq
    rw [Module.finrank_prod] at hh
    omega
  let E := (TensorProduct.prodRight K A A H C).symm.trans (E₀.baseChange K A)
  have hE (x : A ⊗[K] H) : E (x, 0) = i.baseChange A x := by
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      calc
        _ = E (a ⊗ₜ[K] x, a ⊗ₜ[K] (0 : C)) := by rw [TensorProduct.tmul_zero]
        _ = _ := by
          dsimp only [E]
          rw [LinearEquiv.trans_apply, TensorProduct.prodRight_symm_tmul,
            LinearEquiv.baseChange_tmul, hE₀, LinearMap.baseChange_tmul]
    | add x y hx hy =>
      rw [show (x + y, (0 : A ⊗[K] C)) = (x, 0) + (y, 0) by simp,
        map_add, map_add, hx, hy]
  let Q := (N.toSubmodule.mkQ.prodMap (LinearMap.id (R := A) (M := A ⊗[K] C))).comp E.symm.toLinearMap
  have hQ : Function.Surjective Q := fun ⟨y, z⟩ => by
    obtain ⟨x, hx⟩ := N.toSubmodule.mkQ_surjective y
    exact ⟨E (x, z), by simp [Q, hx]⟩
  have hker : Q.ker = N.toSubmodule.map (i.baseChange A) := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := E.surjective z
    change Q (E (x, y)) = 0 ↔ E (x, y) ∈ N.toSubmodule.map (i.baseChange A)
    simp only [Q, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk_eq_zero, N.toSubmodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_map, ← hE]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨u, hu, hxy⟩
      have h := E.injective hxy
      cases h
      exact ⟨hu, rfl⟩
  let V := (A ⊗[K] H) ⧸ N.toSubmodule
  let _ : Module.Free A (A ⊗[K] C) := Module.Free.of_basis ((finBasis K C).baseChange A)
  let _ : Module.Finite A (A ⊗[K] C) := Module.Finite.of_basis ((finBasis K C).baseChange A)
  let W := Q.quotKerEquivOfSurjective hQ
  have hV (p : PrimeSpectrum A) : rankAtStalk (R := A) (V × (A ⊗[K] C)) p =
      q + (finrank K M - finrank K H) := by
    rw [rankAtStalk_prod, Pi.add_apply, N.rankAtStalk_eq, rankAtStalk_baseChange,
      rankAtStalk_eq_finrank_of_free, hdim]
    rfl
  exact
    { toSubmodule := N.toSubmodule.map (i.baseChange A)
      finite_quotient := hker ▸ Module.Finite.equiv W.symm
      projective_quotient := hker ▸ Module.Projective.of_equiv W.symm
      rankAtStalk_eq := fun p => hker ▸
        (congrFun (rankAtStalk_eq_of_equiv W) p).trans (hV p) }

/-- Taking the inverse image of the extended kernel recovers the chosen
Grassmannian relation plane over every coefficient algebra. -/
theorem grassmannianExtend_recovers (N : Grassmannian A (A ⊗[K] H) q) :
    (grassmannianExtend i hi N).toSubmodule.comap (i.baseChange A) = N.toSubmodule := by
  apply Submodule.comap_map_eq_of_injective (injection_baseChange i hi)

/-- If the fixed operators annihilate the inserted space, they
annihilate every extended Grassmannian relation plane. -/
theorem grassmannianExtend_annihilated (N : Grassmannian A (A ⊗[K] H) q)
    (T : Module.End K M) (hT : T.comp i = 0) :
    (grassmannianExtend i hi N).toSubmodule ≤ LinearMap.ker (T.baseChange A) := by
  change N.toSubmodule.map (i.baseChange A) ≤ LinearMap.ker (T.baseChange A)
  rintro _ ⟨x, _, rfl⟩
  change ((T.baseChange A).comp (i.baseChange A)) x = 0
  rw [← LinearMap.baseChange_comp, hT, LinearMap.baseChange_zero, LinearMap.zero_apply]


section BaseChange

open TensorProduct.AlgebraTensorModule

variable {B : Type} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)

/-- Extension of the ambient module commutes with every coefficient
change on the Grassmannian. -/
theorem grassmannianExtend_natural (N : Grassmannian A (A ⊗[K] H) q) :
    Grassmannian.map φ (grassmannianExtend i hi N) =
      grassmannianExtend i hi (Grassmannian.map φ N) := by
  apply Grassmannian.ext
  rw [grassmannianMap_span]
  change Submodule.span B
    (φ.toLinearMap.rTensor M '' (N.toSubmodule.map (i.baseChange A) : Set (A ⊗[K] M))) =
    (Grassmannian.map φ N).toSubmodule.map (i.baseChange B)
  rw [grassmannianMap_span, Submodule.map_span]
  have h (x : A ⊗[K] H) :
      φ.toLinearMap.rTensor M (i.baseChange A x) = i.baseChange B (φ.toLinearMap.rTensor H x) := by
    induction x using TensorProduct.inductionOn <;>
      simp_all only [map_add, LinearMap.baseChange_tmul, LinearMap.rTensor_tmul]
  congr 1
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (h x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, h x⟩

end BaseChange

end HilbertQuarter
