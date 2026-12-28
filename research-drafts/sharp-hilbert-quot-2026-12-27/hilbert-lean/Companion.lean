import BoxAction
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# A quotient in a box of commuting companion shifts

Cayley–Hamilton is used separately for each variable. It introduces
exactly n coefficients per variable, with no eigenvalue assumption.
-/
noncomputable section
namespace HilbertQuarter.Box
open Matrix Module
variable {L U V : Type} [Field L] [AddCommGroup V] [Module L V]
    {e n : ℕ} (T : U → Module.End L V)

def coefficients (n : ℕ) [FiniteDimensional L V] : U × Fin n → L :=
  fun a => -(T a.1).charpoly.coeff a.2.val

theorem relation [FiniteDimensional L V] (hd : finrank L V = n) (i : U) :
    T i ^ n = ∑ k : Fin n, coefficients T n (i,k) • T i ^ k.val := by
  have h := (T i).aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ,
    (T i).charpoly_monic.coeff_natDegree,one_smul,(T i).charpoly_natDegree,hd,
    ← Fin.sum_univ_eq_sum_range] at h
  have he := eq_neg_of_add_eq_zero_right h
  simpa [coefficients,Finset.sum_neg_distrib] using he

open MvPolynomial in
def polynomialAction (h : ∀ i j, Commute (T i) (T j)) :
    {f : MvPolynomial U L →ₐ[L] Module.End L V // ∀ i, f (X i) = T i} := by
  have hw : (Set.range T).Pairwise Commute := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact h i j
  let B := Algebra.adjoin L (Set.range T)
  letI : IsMulCommutative B := Algebra.isMulCommutative_adjoin L hw
  letI : CommSemiring B := { (inferInstance : Semiring B) with mul_comm := mul_comm' }
  refine ⟨B.val.comp (aeval (fun i => (⟨T i,Algebra.subset_adjoin (Set.mem_range_self _)⟩ : B))), ?_⟩
  intro i
  rw [AlgHom.comp_apply,aeval_X]
  rfl

variable [Fintype U] [DecidableEq U]
    (h : ∀ i j, Commute (T i) (T j)) (v : Fin e → V)

def value (a : Idx U e n) :=
  (polynomialAction T h).val (∏ i, MvPolynomial.X i ^ (a.2 i).val) (v a.1)

def read (n : ℕ) : (Idx U e n → L) →ₗ[L] V :=
  (Pi.basisFun L (Idx U e n)).constr L (value T h v)

omit [DecidableEq U] in
theorem single (a : Idx U e n) :
    read T h v n (Pi.single a 1) = value T h v a :=
  by rw [← Pi.basisFun_apply,read,Module.Basis.constr_basis]

theorem factor (b : Idx U e n) (i : U) (k : Fin n) :
    value T h v (set b i k) =
      (T i ^ k.val) ((polynomialAction T h).val
        (∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ (b.2 j).val) (v b.1)) := by
  have he : ∏ j, (MvPolynomial.X j : MvPolynomial U L) ^ ((set b i k).2 j).val =
      MvPolynomial.X i ^ k.val * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ (b.2 j).val := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [set]
    · exact Finset.prod_congr rfl fun j hj => by simp [set,(Finset.mem_erase.mp hj).1]
  rw [value,he,map_mul,map_pow,(polynomialAction T h).property]
  rfl

omit [DecidableEq U] in
theorem generator [NeZero n] (j : Fin e) :
    read T h v n (Pi.single (j,0) 1) = v j := by
  rw [single]
  simp [value]

theorem column_read [FiniteDimensional L V] (hd : finrank L V = n) (i : U) (b : Idx U e n) :
    read T h v n (column (coefficients T n) i b) = T i (value T h v b) := by
  have he := factor T h v b i (b.2 i)
  rw [show set b i (b.2 i) = b by simp [set]] at he
  rw [column,he]
  split
  · rw [single,factor]
    simp only [pow_succ']
    rfl
  · have hn : n = (b.2 i).val + 1 := by omega
    rw [map_sum]
    simp only [map_smul,single,factor]
    rw [← mul_apply_eq_comp,← pow_succ',← hn,relation T hd]
    simp [LinearMap.sum_apply]

theorem compatible [FiniteDimensional L V] (hd : finrank L V = n) (i : U)
    (w : Idx U e n → L) :
    read T h v n (shift e (coefficients T n) i *ᵥ w) = T i (read T h v n w) := by
  let R := read T h v n
  suffices he : R.comp (shift e (coefficients T n) i).mulVecLin = (T i).comp R from
    LinearMap.congr_fun he w
  apply (Pi.basisFun L (Idx U e n)).ext
  intro b
  rw [Pi.basisFun_apply]
  change read T h v n (shift e (coefficients T n) i *ᵥ Pi.single b 1) =
    T i (read T h v n (Pi.single b 1))
  rw [step,column_read T h v hd,single]

end HilbertQuarter.Box
