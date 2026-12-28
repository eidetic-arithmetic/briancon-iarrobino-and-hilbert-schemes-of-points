import MeshChartJetAlgebra

/-! # Block relations obstruct free quotients at the next jet depth -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open MvPolynomial Finset

variable {F U : Type} [Field F] [Fintype U] [DecidableEq U] {d : ℕ}

private abbrev R := MvPolynomial U F
private abbrev A (d : ℕ) := JetAlgebra F U (d+1)

/-- Constant coefficient descends to every positive-depth coordinate jet. -/
def jetConstant (d : ℕ) : A (F := F) (U := U) d →+* F :=
  Ideal.Quotient.lift _ MvPolynomial.constantCoeff (fun f hf => by
    rw [mem_pow_idealOfVars_iff'] at hf
    exact hf 0 (by simp))

private def boundedExponent (a : U →₀ ℕ) (ha : a.degree ≤ d) : jetExponents U (d+1) (d+1) := by
  have hsum : ∑ i, a i < d+1 := by rw [← Finsupp.degree_eq_sum]; omega
  refine ⟨fun i => ⟨a i,(single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt hsum⟩,
    mem_filter.mpr ⟨mem_univ _,hsum⟩⟩

private theorem boundedExponent_vector (a : U →₀ ℕ) (ha : a.degree ≤ d) :
    jetExponentVector (boundedExponent a ha).val = a := by
  ext i
  rw [jetExponentVector_apply]
  rfl

private def jetCoeffAt (a : U →₀ ℕ) (ha : a.degree ≤ d) : A (F := F) (U := U) d →ₗ[F] F :=
  (LinearMap.proj (boundedExponent a ha)).comp (jetAlgebraCoeffs le_rfl).toLinearMap

private theorem jetCoeffAt_mk (a : U →₀ ℕ) (ha : a.degree ≤ d) (f : R (F := F) (U := U)) :
    jetCoeffAt a ha (Ideal.Quotient.mk _ f) = f.coeff a := by
  change f.coeff (jetExponentVector (boundedExponent a ha).val) = _
  rw [boundedExponent_vector]

private theorem jetCoeffAt_monomial_mul (a b : U →₀ ℕ) (ha : a.degree = d) (hb : b.degree = d)
    (z : A (F := F) (U := U) d) :
    jetCoeffAt a ha.le ((monomial b (1:F) : R) • z) = if b = a then jetConstant d z else 0 := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
  change jetCoeffAt a ha.le (Ideal.Quotient.mk _ (monomial b 1) * Ideal.Quotient.mk _ f) = _
  rw [← map_mul,jetCoeffAt_mk,coeff_monomial_mul']
  have hle : b ≤ a ↔ b = a := by
    constructor
    · intro h
      by_contra hn
      have hh := Finsupp.degree_strictMono (lt_of_le_of_ne h hn)
      omega
    · rintro rfl
      exact le_rfl
  by_cases h : b = a
  · subst b
    simp only [le_refl,ite_eq_left,one_mul,tsub_self]
    rfl
  · rw [ite_eq_right h,ite_eq_right (fun hb => h (hle.mp hb))]

section Module

variable {J B : Type} [Fintype J] [DecidableEq J] [DecidableEq B]
  (block : J → B) (exponent : J → U →₀ ℕ)
local notation "R₀" => MvPolynomial U F
local notation "A₀" => JetAlgebra F U (d+1)

def jetBlockRelation (b : B) : J → R (F := F) (U := U) :=
  ∑ k ∈ univ.filter (fun j => block j = b), (monomial (exponent k) 1 : R₀) • Pi.single k 1

omit [DecidableEq J] in
/-- Any scalar jet values satisfying the block equations have zero
constant coefficient. -/
theorem jet_block_value_residue (z : J → A₀)
    (hdegree : ∀ j, (exponent j).degree = d)
    (hunique : ∀ j k, block j = block k → exponent j = exponent k → j = k)
    (hrel : ∀ b, ∑ k ∈ univ.filter (fun j => block j = b), (monomial (exponent k) 1 : R₀) • z k = 0)
    (j : J) : jetConstant d (z j) = 0 := by
  let c := jetCoeffAt (F := F) (exponent j) (hdegree j).le
  have h := congrArg c (hrel (block j))
  simp only [map_sum,map_zero] at h
  rw [sum_eq_single j] at h
  · rw [jetCoeffAt_monomial_mul _ _ (hdegree j) (hdegree j),ite_eq_left rfl] at h
    exact h
  · intro k hk hne
    have hbk := (mem_filter.mp hk).2
    have hneq : exponent k ≠ exponent j := fun he => hne (hunique k j hbk he)
    exact (jetCoeffAt_monomial_mul _ _ (hdegree j) (hdegree k) _).trans (ite_eq_right hneq)
  · simp

/-- If each block has a relation with distinct degree-`d` coefficients,
then every map to the depth-`d+1` scalar jet has zero residue on every
presented generator. Singletons are allowed among the blocks. -/
theorem jet_block_generator_residue {M : Type*} [AddCommGroup M] [Module (R (F := F) (U := U)) M]
    (q : (J → R₀) →ₗ[R₀] M) (f : M →ₗ[R₀] A₀)
    (hdegree : ∀ j, (exponent j).degree = d)
    (hunique : ∀ j k, block j = block k → exponent j = exponent k → j = k)
    (hrel : ∀ b, q (jetBlockRelation (F := F) block exponent b) = 0) (j : J) :
    jetConstant d (f (q (Pi.single j 1))) = 0 := by
  apply jet_block_value_residue block exponent (fun k => f (q (Pi.single k 1))) hdegree hunique _ j
  intro b
  have h := congrArg (fun z => f z) (hrel b)
  change f (q (jetBlockRelation block exponent b)) = f 0 at h
  simpa only [jetBlockRelation,map_sum,map_smul,map_zero] using h

/-- The disjoint block relations obstruct even one free scalar quotient
at depth `d+1`. This holds for arbitrary additional relations in `M`. -/
theorem jet_block_no_surjection {M : Type*} [AddCommGroup M] [Module (R (F := F) (U := U)) M]
    (q : (J → R₀) →ₗ[R₀] M) (hq : Function.Surjective q)
    (hdegree : ∀ j, (exponent j).degree = d)
    (hunique : ∀ j k, block j = block k → exponent j = exponent k → j = k)
    (hrel : ∀ b, q (jetBlockRelation (F := F) block exponent b) = 0)
    (f : M →ₗ[R₀] A₀) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨v,hv⟩ := hf 1
  obtain ⟨y,rfl⟩ := hq v
  have hy : ∑ j, y j • (Pi.single j 1 : J → R₀) = y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hy] at hv
  have h := congrArg (jetConstant d) hv
  simp only [map_sum,map_smul,map_one] at h
  have hz : ∀ j : J, jetConstant d (y j • f (q (Pi.single j 1))) = 0 := by
    intro j
    change jetConstant d (Ideal.Quotient.mk _ (y j) * f (q (Pi.single j 1))) = 0
    rw [map_mul,jet_block_generator_residue block exponent q f hdegree hunique hrel,
      mul_zero]
  simp [hz] at h

end Module
end HilbertQuarter.Box
