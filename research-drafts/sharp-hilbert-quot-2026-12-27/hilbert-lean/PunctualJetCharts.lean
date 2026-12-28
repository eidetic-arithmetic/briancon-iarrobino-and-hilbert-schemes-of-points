import SmoothJetQuotients
import QuotFunctor
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

variable {K : Type*} [CommRing K]
variable (A : Type*) [CommRing A] [Algebra K A]

/-- Truncating by powers of the coordinate ideal commutes with arbitrary scalar extension. -/
noncomputable def polynomialJetBaseChange (ι : Type*) (n : ℕ) :
    A ⊗[K] (MvPolynomial ι K ⧸ MvPolynomial.idealOfVars ι K ^ n) ≃ₐ[A]
      (MvPolynomial ι A ⧸ MvPolynomial.idealOfVars ι A ^ n) := by
  let E := MvPolynomial.algebraTensorAlgEquiv (σ := ι) K A
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := K) A (MvPolynomial ι K) A _).trans
    (Ideal.quotientEquivAlg _ _ E ?_)
  change _ = Ideal.map E.toRingHom (Ideal.map
    (Algebra.TensorProduct.includeRight (R := K) (A := A)).toRingHom (_ ^ n))
  rw [Ideal.map_map, Ideal.map_pow]
  congr 1
  unfold MvPolynomial.idealOfVars
  rw [Ideal.map_span]
  congr 1
  have hx (i : ι) : E (Algebra.TensorProduct.includeRight (MvPolynomial.X i)) =
      MvPolynomial.X i := by simp [E]
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, ⟨i, rfl⟩, hx i⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (hx i).symm⟩

section PolynomialKernel

open PolyModule QuotFunctor

variable {A : Type*} [CommRing A] {m e n : ℕ}

/-- The scalar jet of the polynomial algebra, expressed in the project's chart variables. -/
abbrev PolynomialJet (A : Type*) [CommRing A] (m n : ℕ) :=
  Pol A m ⧸ maximal A m ^ n

/-- Reduce the coefficients of the free polynomial module modulo the coordinate power. -/
noncomputable def reduceFree : Free A m e →ₛₗ[Ideal.Quotient.mk (maximal A m ^ n)]
    (Fin e → PolynomialJet A m n) where
  toFun p j := Ideal.Quotient.mk _ (p j)
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

theorem reduceFree_surjective :
    Function.Surjective (reduceFree (A := A) (m := m) (e := e) (n := n)) := by
  intro x
  choose p hp using fun j => Ideal.Quotient.mk_surjective (x j)
  exact ⟨p, funext hp⟩

theorem ker_reduceFree :
    LinearMap.ker (reduceFree (A := A) (m := m) (e := e) (n := n)) = power A m e n := by
  apply le_antisymm
  · intro p hp
    have he : (∑ j, p j • gen A m e j) = p := (gen A m e).sum_repr p
    rw [← he]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ trivial
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hp j)
  · apply Submodule.smul_le.mpr
    intro r hr p _
    rw [LinearMap.mem_ker, LinearMap.map_smulₛₗ, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    exact zero_smul (PolynomialJet A m n) (reduceFree p : Fin e → PolynomialJet A m n)

/-- Reduction of the free module is linear over the base algebra. -/
noncomputable def reduceFreeLinear : Free A m e →ₗ[A] (Fin e → PolynomialJet A m n) where
  toFun := reduceFree
  map_add' := reduceFree.map_add
  map_smul' a p := by
    ext j
    exact (Ideal.Quotient.mkₐ A (maximal A m ^ n)).toLinearMap.map_smul a (p j)

variable (L : MatrixChart.Frame m e) [Finite (Jets.Col L)]

/-- The term frame mapped into the finite free module and then into a quotient. -/
noncomputable def reducedBasisMap (N : Submodule (PolynomialJet A m n)
    (Fin e → PolynomialJet A m n)) : ChartPoints.Space L A →ₗ[A] ((Fin e → PolynomialJet A m n) ⧸ N) :=
  (N.mkQ.restrictScalars A).comp (reduceFreeLinear.comp (sectionMap L A))

/-- Punctual quotients of the finite free module in the given term frame. -/
def ReducedKernels (A : Type*) [CommRing A] (n : ℕ) :=
  { N : Submodule (PolynomialJet A m n) (Fin e → PolynomialJet A m n) //
    Function.Bijective (reducedBasisMap L N) }

/-- Reduction preserves the quotient by the inverse-image kernel. -/
noncomputable def reducedQuotientEquiv (N : Submodule (PolynomialJet A m n)
    (Fin e → PolynomialJet A m n)) : Target (N.comap reduceFree) ≃ₗ[A] ((Fin e → PolynomialJet A m n) ⧸ N) := by
  let q := (N.mkQ.restrictScalars A).comp (reduceFreeLinear (e := e))
  have hq : Function.Surjective q := N.mkQ_surjective.comp reduceFree_surjective
  have hk : (N.comap reduceFree).restrictScalars A = LinearMap.ker q := by
    ext p
    change reduceFree p ∈ N ↔ N.mkQ (reduceFree p) = 0
    exact (Submodule.Quotient.mk_eq_zero N).symm
  exact ((Submodule.Quotient.restrictScalarsEquiv A _).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans (q.quotKerEquivOfSurjective hq)

private theorem reducedBasisMap_bijective (N : Submodule (PolynomialJet A m n)
    (Fin e → PolynomialJet A m n)) :
    Function.Bijective (reducedBasisMap L N) ↔
      Function.Bijective (basisMap L (N.comap reduceFree)) := by
  have he : (reducedQuotientEquiv N).toLinearMap.comp (basisMap L (N.comap reduceFree)) =
      reducedBasisMap L N := by
    ext p
    rfl
  rw [← he]
  exact (reducedQuotientEquiv N).bijective.of_comp_iff' (basisMap L (N.comap reduceFree))

/-- The project's punctual chart condition is equivalent to the corresponding chart
of quotients of the truncated free module. -/
noncomputable def reducedKernelsEquiv : ReducedKernels L A n ≃ Kernels L A n true where
  toFun N := ⟨N.val.comap reduceFree, (reducedBasisMap_bijective L N.val).mp N.property,
    fun _ => by
      rw [← ker_reduceFree]
      intro p hp
      change reduceFree p ∈ N.val
      rw [LinearMap.mem_ker.mp hp]
      exact N.val.zero_mem⟩
  invFun N := ⟨N.val.map reduceFree, (reducedBasisMap_bijective L _).mpr (by
    rw [Submodule.comap_map_eq_self (ker_reduceFree.trans_le (N.property.2 rfl))]
    exact N.property.1)⟩
  left_inv N := Subtype.ext (Submodule.map_comap_eq_of_surjective reduceFree_surjective N.val)
  right_inv N := Subtype.ext
    (Submodule.comap_map_eq_self (ker_reduceFree.trans_le (N.property.2 rfl)))

variable (K : Type) [Field K] [Algebra K A]

/-- The existing punctual affine chart represents the actual quotients of the
truncated free module with the stated term basis over any test algebra. -/
noncomputable def represents_reduced (h : ChartRing.Valid L n) :
    (ChartRing.Ring K L n true →ₐ[K] A) ≃ ReducedKernels L A n :=
  (QuotFunctor.represents L K A h true).trans (reducedKernelsEquiv L).symm

end PolynomialKernel

end HilbertQuarter.SmoothJets
