import MeshMarkedTensorFamily

/-! # The polynomial kernel of a normalized marked comparison -/

noncomputable section
open scoped Classical BigOperators TensorProduct
open MvPolynomial

namespace HilbertQuarter.Mesh
open ChartPoints ChartRing Jets MatrixChart Monomial PolyModule
attribute [local instance] varType

variable {K M A : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {m e : ℕ}
    [Module (Pol K m) M] [IsScalarTower K (Pol K m) M]

private theorem markedAction_intertwines
    (L : Frame m e) [Finite (Col L)] (x : Cell L → A)
    (hc : ∀ i j, Commute (ops L x i) (ops L x j))
    (R : (A ⊗[K] M) →ₗ[A] Space L A)
    (hcoord : ∀ i z, R (tensorCoordinates A i z) = ops L x i (R z))
    (r : Pol A m) (z : A ⊗[K] M) :
    R (tensorMarkedAction A r z) = PolyModule.rep (ops L x) hc r (R z) := by
  induction r using MvPolynomial.induction_on generalizing z with
  | C c =>
    have h₁ : tensorMarkedAction (K := K) (M := M) (m := m) A (C c) =
        c • (1 : Module.End A (A ⊗[K] M)) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    have h₂ : PolyModule.rep (ops L x) hc (C c) =
        c • (1 : Module.End A (Space L A)) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [h₁, h₂, LinearMap.smul_apply, one_apply_eq_self, map_smul]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p i hp =>
    have hX : tensorMarkedAction (K := K) (M := M) A (X i) = tensorCoordinates A i :=
      PolyModule.rep_X _ _ _
    simp only [map_mul, mul_apply_eq_comp, hX, PolyModule.rep_X, hp, hcoord]

/-- A normalized marked quotient pulls its polynomial relations back from
the kernel of the quotient of the scalar-extended finite presentation. -/
theorem normalizedMarkedKernel_eq_comap
    (p : (Fin e → Pol K m) →ₗ[Pol K m] M)
    (L : Frame m e) [Finite (Col L)] {n : ℕ} (x : Cell L → A)
    (hx : Normal L n true (ops L x) (generators L x))
    (R : (A ⊗[K] M) →ₗ[A] Space L A)
    (hcoord : ∀ i z, R (tensorCoordinates A i z) = ops L x i (R z))
    (hgen : ∀ j, R (tensorMarkedGenerators p A j) = generators L x j)
    (W : Submodule A (A ⊗[K] M)) (hker : LinearMap.ker R = W) :
    (PolyModule.kernel (ops L x) hx.1 (generators L x)).restrictScalars A =
      W.comap (tensorMarkedRead p A) := by
  have hread (w : Free A m e) :
      R (tensorMarkedRead p A w) = PolyModule.read (ops L x) hx.1 (generators L x) w := by
    change R (∑ j, tensorMarkedAction A (w j) (tensorMarkedGenerators p A j)) =
      ∑ j, PolyModule.rep (ops L x) hx.1 (w j) (generators L x j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [markedAction_intertwines L x hx.1 R hcoord, hgen]
  ext w
  change PolyModule.read (ops L x) hx.1 (generators L x) w = 0 ↔
    tensorMarkedRead p A w ∈ W
  rw [← hker, LinearMap.mem_ker, hread]

end HilbertQuarter.Mesh
