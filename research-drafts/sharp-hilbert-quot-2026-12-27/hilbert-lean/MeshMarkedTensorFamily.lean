import MeshPolynomialModule
import QuotPrincipalAction
import BaseChange

/-! # The fixed marked polynomial presentation after coefficient change -/

noncomputable section
open scoped Classical BigOperators TensorProduct
open MvPolynomial Module

namespace HilbertQuarter.Mesh
open ChartRing Monomial PolyModule QuotFunctor
attribute [local instance] varType

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {m e : ℕ}
  [Module (Pol K m) M] [IsScalarTower K (Pol K m) M]
  (p : (Fin e → Pol K m) →ₗ[Pol K m] M)

variable (A : Type) [CommRing A] [Algebra K A]

abbrev tensorCoordinates (j : Var m) : Module.End A (A ⊗[K] M) :=
  (moduleCoordinates K M m j).baseChange A

theorem tensorCoordinates_commute (i j : Var m) :
    Commute (tensorCoordinates (K := K) (M := M) A i) (tensorCoordinates A j) := by
  change Commute ((moduleCoordinates K M m i).baseChange A)
    ((moduleCoordinates K M m j).baseChange A)
  unfold Commute SemiconjBy
  rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, (moduleCoordinates_commute i j).eq]

def tensorMarkedAction : Pol A m →ₐ[A] Module.End A (A ⊗[K] M) :=
  PolyModule.rep (tensorCoordinates A) (tensorCoordinates_commute A)

def tensorMarkedGenerators (j : Fin e) : A ⊗[K] M :=
  (1 : A) ⊗ₜ[K] moduleGenerators (Equiv.refl (Fin e)) p j

def tensorMarkedRead : Free A m e →ₗ[A] A ⊗[K] M :=
  QuotPrincipal.read (tensorMarkedAction A) (tensorMarkedGenerators p A)

theorem tensorMarkedRead_generator (j : Fin e) :
    tensorMarkedRead p A (gen A m e j) = tensorMarkedGenerators p A j := by
  change (∑ k, tensorMarkedAction (K := K) (M := M) A (gen A m e j k)
    (tensorMarkedGenerators p A k)) = _
  rw [Finset.sum_eq_single j]
  · simp [gen, Pi.basisFun_apply]
  · intro k _ hkj
    simp [gen, Pi.basisFun_apply, hkj]
  · simp

theorem tensorMarkedRead_coord (j : Var m) (w : Free A m e) :
    tensorMarkedRead p A ((X j : Pol A m) • w) =
      tensorCoordinates A j (tensorMarkedRead p A w) := by
  rw [tensorMarkedRead, QuotPrincipal.read_smul, tensorMarkedAction, PolyModule.rep_X]

theorem tensorMarkedRead_surjective (hp : Function.Surjective p) :
    Function.Surjective (tensorMarkedRead p A) := by
  let W := (tensorMarkedRead p A).range
  let η := TensorProduct.mk K A M 1
  have hpre : (W.restrictScalars K).comap η = ⊤ := by
    apply moduleCoordinates_generates (Equiv.refl (Fin e)) p hp
    · intro j
      change η (moduleGenerators (Equiv.refl (Fin e)) p j) ∈ W
      have hj : η (moduleGenerators (Equiv.refl (Fin e)) p j) =
          tensorMarkedGenerators p A j := rfl
      rw [hj]
      exact ⟨gen A m e j, tensorMarkedRead_generator p A j⟩
    · intro j y hy
      have hTy : (1 : A) ⊗ₜ[K] moduleCoordinates K M m j y =
          tensorCoordinates A j (η y) := rfl
      change (1 : A) ⊗ₜ[K] moduleCoordinates K M m j y ∈ W
      rw [hTy]
      obtain ⟨w, hw⟩ := hy
      exact ⟨X j • w, (tensorMarkedRead_coord p A j w).trans (congrArg (tensorCoordinates A j) hw)⟩
  have hW (x : A ⊗[K] M) : x ∈ W := by
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      exact W.smul_mem a (show x ∈ (W.restrictScalars K).comap η from hpre.symm ▸ Submodule.mem_top)
    | add u v hu hv => exact W.add_mem hu hv
  exact LinearMap.range_eq_top.mp (top_unique fun x _ => hW x)

theorem tensorMarkedAction_ground (r : Pol K m) (a : A) (z : M) :
    tensorMarkedAction A (MvPolynomial.map (algebraMap K A) r) (a ⊗ₜ[K] z) =
      a ⊗ₜ[K] (r • z) := by
  induction r using MvPolynomial.induction_on generalizing z with
  | C c =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      ← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul (Pol K m)]
    calc
      _ = c • ((a : A) ⊗ₜ[K] z) := by rw [IsScalarTower.algebraMap_smul A]
      _ = _ := (TensorProduct.tmul_smul c a z).symm
  | add r s hr hs =>
    rw [map_add, map_add, LinearMap.add_apply, hr, hs, add_smul, TensorProduct.tmul_add]
  | mul_X r j hr =>
    rw [map_mul, map_X, map_mul, mul_apply_eq_comp, tensorMarkedAction,
      PolyModule.rep_X, LinearMap.baseChange_tmul]
    rw [mul_smul]
    exact hr _

variable {A}
variable {B : Type} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)

theorem tensorMarkedAction_natural (r : Pol A m) (z : A ⊗[K] M) :
    φ.toLinearMap.rTensor M (tensorMarkedAction A r z) =
      tensorMarkedAction B (MvPolynomial.map φ.toRingHom r) (φ.toLinearMap.rTensor M z) := by
  have hsemilin (a : A) (x : A ⊗[K] M) :
      φ.toLinearMap.rTensor M (a • x) = φ a • φ.toLinearMap.rTensor M x := by
    induction x using TensorProduct.inductionOn <;>
      simp_all [smul_add, TensorProduct.smul_tmul', smul_eq_mul]
  have hcoord (j : Var m) (x : A ⊗[K] M) :
      φ.toLinearMap.rTensor M (tensorCoordinates A j x) =
        tensorCoordinates B j (φ.toLinearMap.rTensor M x) := by
    induction x using TensorProduct.inductionOn <;>
      simp_all only [map_add, LinearMap.baseChange_tmul, LinearMap.rTensor_tmul]
  induction r using MvPolynomial.induction_on generalizing z with
  | C a =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, AlgHom.commutes]
    simpa [Algebra.algebraMap_eq_smul_one] using hsemilin a z
  | add r s hr hs => simp only [map_add, LinearMap.add_apply, hr, hs]
  | mul_X r j hr =>
    rw [map_mul, map_mul, map_X, map_mul]
    simp only [tensorMarkedAction, PolyModule.rep_X, mul_apply_eq_comp] at hr ⊢
    rw [hr, hcoord]

theorem tensorMarkedRead_natural (w : Free A m e) :
    φ.toLinearMap.rTensor M (tensorMarkedRead p A w) =
      tensorMarkedRead p B (Change.coeff φ.toRingHom w) := by
  simp only [tensorMarkedRead, QuotPrincipal.read, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [tensorMarkedAction_natural]
  simp [tensorMarkedGenerators, Change.coeff]

end HilbertQuarter.Mesh
