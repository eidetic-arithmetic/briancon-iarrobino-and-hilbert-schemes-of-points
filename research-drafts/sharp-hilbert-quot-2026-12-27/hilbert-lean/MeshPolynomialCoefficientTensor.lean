import MeshPolynomialModule
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Extending maps of polynomial modules to a coefficient field -/

noncomputable section
open scoped TensorProduct
namespace HilbertQuarter.Mesh
open ChartRing Monomial MvPolynomial
attribute [local instance] varType

variable {K F M N : Type} [Field K] [Field F] [Algebra K F] {m : ℕ}
  [AddCommGroup M] [Module K M] [Module (MvPolynomial (Var m) K) M]
  [IsScalarTower K (MvPolynomial (Var m) K) M]
  [AddCommGroup N] [Module F N]
  [Module (MvPolynomial (Var m) F) N] [IsScalarTower F (MvPolynomial (Var m) F) N]

local notation "R₀" => MvPolynomial (Var m) K
local notation "R₁" => MvPolynomial (Var m) F
local notation "σ" => (MvPolynomial.map (σ := Var m) (algebraMap K F))

private def coefficientLinear (f : LinearMap (σ : R₀ →+* R₁) M N) :
    let _ := Module.restrictScalars K F N
    M →ₗ[K] N := by
  letI := Module.restrictScalars K F N
  letI := IsScalarTower.restrictScalars K F N
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro a z
        change f (a • z) = a • f z
        rw [← IsScalarTower.algebraMap_smul R₀ a z, f.map_smulₛₗ,
          MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
          IsScalarTower.algebraMap_smul R₁, IsScalarTower.algebraMap_smul F] }

/-- A semilinear coefficient map induces a linear map from the tensor
extension of the source. -/
def polynomialCoefficientTensor (f : LinearMap (σ : R₀ →+* R₁) M N) : (F ⊗[K] M) →ₗ[F] N :=
  let _ := Module.restrictScalars K F N
  let _ := IsScalarTower.restrictScalars K F N
  let q : M →ₗ[K] N := coefficientLinear (F := F) (m := m) f
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a : F => a • q
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }

@[simp]
theorem polynomialCoefficientTensor_tmul (f : LinearMap (σ : R₀ →+* R₁) M N) (a : F) (y : M) :
    polynomialCoefficientTensor (F := F) (N := N) (m := m) f (a ⊗ₜ[K] y) = a • f y := rfl

theorem polynomialCoefficientTensor_coord (f : LinearMap (σ : R₀ →+* R₁) M N) (i : Var m) (y : F ⊗[K] M) :
    polynomialCoefficientTensor (F := F) (N := N) (m := m) f ((moduleCoordinates K M m i).baseChange F y) =
      (X i : R₁) • polynomialCoefficientTensor (F := F) (N := N) (m := m) f y := by
  induction y using TensorProduct.inductionOn with
  | tmul a z =>
    change a • f ((X i : R₀) • z) = (X i : R₁) • a • f z
    rw [f.map_smulₛₗ, map_X]
    exact smul_comm _ _ _
  | add a b ha hb => rw [map_add, map_add, map_add, smul_add, ha, hb]

end HilbertQuarter.Mesh
