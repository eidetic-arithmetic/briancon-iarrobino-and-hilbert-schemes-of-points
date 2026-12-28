import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Polynomial jets and their finite coefficient spaces -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open MvPolynomial Finset

/-- Finite exponent arrays of total degree strictly below the jet depth. -/
def jetExponents (U : Type) [Fintype U] [DecidableEq U] (n d : ℕ) : Finset (U → Fin n) :=
  univ.filter fun x => (∑ i, (x i).val) < d

section Coefficients

variable {F : Type} [Field F] {U : Type} [Fintype U] [DecidableEq U] {n d : ℕ}

abbrev JetAlgebra (F U : Type) [Field F] (d : ℕ) :=
  MvPolynomial U F ⧸ (MvPolynomial.idealOfVars U F)^d

def jetExponentVector (b : U → Fin n) : U →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (b i).val)

omit [DecidableEq U] in
theorem jetExponentVector_apply (b : U → Fin n) (i : U) : jetExponentVector b i = (b i).val := by
  simp [jetExponentVector]

omit [DecidableEq U] in
theorem jetExponentVector_injective :
    Function.Injective (jetExponentVector (U := U) (n := n)) := by
  intro a b h
  funext i
  apply Fin.ext
  simpa only [jetExponentVector_apply] using congrFun (congrArg DFunLike.coe h) i

def jetCoeff (n d : ℕ) : MvPolynomial U F →ₗ[F] (jetExponents U n d → F) where
  toFun f b := f.coeff (jetExponentVector b.val)
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp

theorem jetCoeff_in_power (h : d ≤ n) (f : MvPolynomial U F) :
    jetCoeff n d f = 0 ↔ f ∈ idealOfVars U F ^ d := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro hf a ha
    have hal : (∑ i, a i) < d := by rwa [Finsupp.degree_eq_sum] at ha
    let b (i : U) : Fin n :=
      ⟨a i, (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt
        (hal.trans_le h)⟩
    let c : jetExponents U n d := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal⟩⟩
    have he : jetExponentVector b = a := by ext i; simp [jetExponentVector_apply, b]
    have hz := congrFun hf c
    change f.coeff (jetExponentVector b) = 0 at hz
    rwa [he] at hz
  · intro hf
    funext b
    change f.coeff (jetExponentVector b.val) = 0
    apply hf
    rw [Finsupp.degree_eq_sum]
    simpa only [jetExponentVector_apply] using (Finset.mem_filter.mp b.property).2

theorem jetCoeff_surjective (n d : ℕ) : Function.Surjective (jetCoeff (U := U) (F := F) n d) := by
  intro x
  refine ⟨∑ b : jetExponents U n d, MvPolynomial.monomial (jetExponentVector b.val) (x b), ?_⟩
  funext b
  change (∑ i : jetExponents U n d, MvPolynomial.monomial (jetExponentVector i.val) (x i)).coeff
    (jetExponentVector b.val) = x b
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    have he : jetExponentVector i.val ≠ jetExponentVector b.val :=
      jetExponentVector_injective.ne (Subtype.val_injective.ne hi)
    simp [MvPolynomial.coeff_monomial, he]
  · simp

/-- The coefficient space below the jet depth is the actual quotient
of the polynomial algebra by the coordinate ideal power. -/
def jetAlgebraCoeffs (h : d ≤ n) : JetAlgebra F U d ≃ₗ[F] (jetExponents U n d → F) := by
  let f := jetCoeff (U := U) (F := F) n d
  have he : (idealOfVars U F ^ d).restrictScalars F = LinearMap.ker f := by
    ext x
    exact (jetCoeff_in_power h x).symm
  exact (Submodule.quotEquivOfEq _ _ he).trans (f.quotKerEquivOfSurjective (jetCoeff_surjective n d))

end Coefficients

section Constant
variable {F U : Type} [Field F]

/-- Constant coefficient descends to every positive-depth coordinate jet. -/
def jetConstant (d : ℕ) : JetAlgebra F U (d+1) →+* F :=
  Ideal.Quotient.lift _ MvPolynomial.constantCoeff (fun f hf => by
    rw [mem_pow_idealOfVars_iff'] at hf
    exact hf 0 (by simp))

end Constant

end HilbertQuarter.Box
