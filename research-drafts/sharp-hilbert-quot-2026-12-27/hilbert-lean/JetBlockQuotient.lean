import JetBlockObstruction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # The size of truncated block relations -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open MvPolynomial Module

variable {F U : Type} [Field F]
local notation "R₀" => MvPolynomial U F
local notation "𝔪₀" => idealOfVars U F

/-- Multiplication by a pure monomial raises the order of a polynomial by
exactly the monomial degree. -/
theorem monomial_mul_mem_jet_power (a : U →₀ ℕ) (k : ℕ) (p : R₀) :
    monomial a (1:F) * p ∈ 𝔪₀^(k+a.degree) ↔ p ∈ 𝔪₀^k := by
  simp only [mem_pow_idealOfVars_iff']
  constructor
  · intro h b hb
    have ht : Finsupp.degree (a+b) < k+a.degree := by rw [map_add]; omega
    simpa only [coeff_monomial_mul,one_mul] using h (a+b) ht
  · intro h b hb
    rw [coeff_monomial_mul']
    by_cases ha : a ≤ b
    · rw [ite_eq_left ha,one_mul]
      apply h
      have he : (b-a).degree+a.degree = b.degree := by rw [← map_add,tsub_add_cancel_of_le ha]
      omega
    · rw [ite_eq_right ha]

/-- Multiplying by a degree-`d` monomial embeds the depth-`k` jet into the
jet of depth `k+d`, viewed as modules over the polynomial ring. -/
def monomialJetShift (a : U →₀ ℕ) (k : ℕ) :
    JetAlgebra F U k →ₗ[R₀] JetAlgebra F U (k+a.degree) := by
  let f := (Ideal.Quotient.mkₐ R₀ (𝔪₀^(k+a.degree))).toLinearMap.comp
    (LinearMap.mulLeft R₀ (monomial a (1:F)))
  exact (𝔪₀^k).liftQ f (fun p hp => by
    change Ideal.Quotient.mk _ (monomial a (1:F) * p) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((monomial_mul_mem_jet_power a k p).mpr hp))

@[simp]
theorem monomialJetShift_mk (a : U →₀ ℕ) (k : ℕ) (p : R₀) :
    monomialJetShift a k (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (monomial a (1:F)*p) := rfl

theorem monomialJetShift_injective (a : U →₀ ℕ) (k : ℕ) :
    Function.Injective (monomialJetShift (F := F) a k) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [LinearMap.mem_ker,monomialJetShift_mk,Ideal.Quotient.eq_zero_iff_mem,
    monomial_mul_mem_jet_power] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

section Blocks

variable {J B : Type} (block : J → B) (exponent : J → U →₀ ℕ) {d : ℕ}
  (hdegree : ∀ j, (exponent j).degree = d) (k : ℕ)

/-- The polynomial multiples of one relation per block, truncated in every
position at the same depth. -/
def blockJetMultiples : (B → JetAlgebra F U k) →ₗ[R₀] (J → JetAlgebra F U (k+d)) :=
  LinearMap.pi (fun j => (show JetAlgebra F U k →ₗ[R₀] JetAlgebra F U (k+d) from
    hdegree j ▸ monomialJetShift (F := F) (exponent j) k).comp (LinearMap.proj (block j)))

theorem blockJetMultiples_injective (hblock : Function.Surjective block) :
    Function.Injective (blockJetMultiples (F := F) block exponent hdegree k) := by
  intro u v huv
  funext b
  obtain ⟨j,rfl⟩ := hblock b
  have he := congrFun huv j
  change (show JetAlgebra F U k →ₗ[R₀] JetAlgebra F U (k+d) from
      hdegree j ▸ monomialJetShift (F := F) (exponent j) k) (u (block j)) =
    (show JetAlgebra F U k →ₗ[R₀] JetAlgebra F U (k+d) from
      hdegree j ▸ monomialJetShift (F := F) (exponent j) k) (v (block j)) at he
  have hinj : Function.Injective (show JetAlgebra F U k →ₗ[R₀] JetAlgebra F U (k+d) from
      hdegree j ▸ monomialJetShift (F := F) (exponent j) k) := by
    generalize d = d' at hdegree ⊢
    cases hdegree j
    exact monomialJetShift_injective (exponent j) k
  exact hinj he

/-- The actual polynomial module obtained by truncation and imposing the
given block relations. -/
abbrev BlockJetQuotient :=
  (J → JetAlgebra F U (k+d)) ⧸ LinearMap.range (blockJetMultiples (F := F) block exponent hdegree k)

section Length

variable [Fintype U] [DecidableEq U]

private theorem jetAlgebra_finite (t : ℕ) : Module.Finite F (JetAlgebra F U t) := by
  let q := jetAlgebraCoeffs (F := F) (U := U) (n := t) (d := t) le_rfl
  exact Module.Finite.of_surjective q.symm.toLinearMap q.symm.surjective

private theorem jet_pi_finrank (I : Type) [Fintype I] (t : ℕ) :
    finrank F (I → JetAlgebra F U t) = Fintype.card I * (jetExponents U t t).card := by
  let _ := jetAlgebra_finite (F := F) (U := U) t
  rw [finrank_pi_fintype]
  have h := (jetAlgebraCoeffs (F := F) (U := U) (n := t) (d := t) le_rfl).finrank_eq
  rw [finrank_pi,Fintype.card_coe] at h
  simp [h]

/-- Exactly one shifted truncated scalar copy is removed per nonempty
block. This is the finite length identity before the top-layer quotient. -/
theorem blockJet_quotient_length [Fintype J] [Fintype B] (hblock : Function.Surjective block) :
    finrank F (BlockJetQuotient (F := F) block exponent hdegree k) +
      Fintype.card B * (jetExponents U k k).card =
        Fintype.card J * (jetExponents U (k+d) (k+d)).card := by
  let f := blockJetMultiples (F := F) block exponent hdegree k
  let _ := jetAlgebra_finite (F := F) (U := U) (k+d)
  have hr := LinearMap.finrank_range_of_inj (f := f.restrictScalars F)
    (blockJetMultiples_injective block exponent hdegree k hblock)
  rw [LinearMap.range_restrictScalars,jet_pi_finrank] at hr
  have hq := ((LinearMap.range f).restrictScalars F).finrank_quotient_add_finrank
  rw [(Submodule.Quotient.restrictScalarsEquiv F (LinearMap.range f)).finrank_eq,hr,jet_pi_finrank] at hq
  exact hq

end Length

private def truncateFree (I : Type) (t : ℕ) : (I → R₀) →ₗ[R₀] (I → JetAlgebra F U t) :=
  LinearMap.pi (fun i => (Ideal.Quotient.mkₐ R₀ (𝔪₀^t)).toLinearMap.comp (LinearMap.proj i))

private theorem truncateFree_surjective (I : Type) (t : ℕ) :
    Function.Surjective (truncateFree (F := F) (U := U) I t) := by
  intro z
  choose p hp using fun i => Ideal.Quotient.mk_surjective (z i)
  exact ⟨p,funext hp⟩

/-- Present the truncated block quotient by the original free module. -/
def blockJetQuotientMap : (J → R₀) →ₗ[R₀] BlockJetQuotient (F := F) block exponent hdegree k :=
  (LinearMap.range (blockJetMultiples (F := F) block exponent hdegree k)).mkQ.comp
    (truncateFree J (k+d))

theorem blockJetQuotientMap_surjective :
    Function.Surjective (blockJetQuotientMap (F := F) block exponent hdegree k) :=
  Submodule.mkQ_surjective _ |>.comp (truncateFree_surjective J _)

variable [Fintype J] [DecidableEq J] [DecidableEq B]

private theorem jetBlockRelation_apply (b : B) (j : J) :
    jetBlockRelation (F := F) block exponent b j =
      if block j = b then monomial (exponent j) 1 else 0 := by
  classical
  simp [jetBlockRelation,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,eq_comm]

theorem blockJetQuotientMap_relation (b : B) :
    blockJetQuotientMap (F := F) block exponent hdegree k (jetBlockRelation block exponent b) = 0 := by
  change (LinearMap.range (blockJetMultiples (F := F) block exponent hdegree k)).mkQ
    (truncateFree J (k+d) (jetBlockRelation block exponent b)) = 0
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  let z (a : B) : JetAlgebra F U k := Ideal.Quotient.mk _ (if a = b then 1 else 0)
  refine ⟨z,?_⟩
  funext j
  change (show JetAlgebra F U k →ₗ[R₀] JetAlgebra F U (k+d) from
      hdegree j ▸ monomialJetShift (F := F) (exponent j) k) (z (block j)) =
    Ideal.Quotient.mk _ (jetBlockRelation block exponent b j)
  rw [jetBlockRelation_apply]
  have hShift (p : R₀) : (show JetAlgebra F U k →ₗ[R₀] JetAlgebra F U (k+d) from
      hdegree j ▸ monomialJetShift (F := F) (exponent j) k) (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (monomial (exponent j) 1 * p) := by
    generalize d = d' at hdegree ⊢
    cases hdegree j
    rfl
  dsimp [z]
  rw [hShift]
  split <;> simp_all

/-- The finite block quotient itself has no scalar free quotient one step
beyond the common relation degree. -/
theorem blockJetQuotient_no_surjection [Fintype U] [DecidableEq U]
    (hunique : ∀ j j', block j = block j' → exponent j = exponent j' → j = j')
    (f : BlockJetQuotient (F := F) block exponent hdegree k →ₗ[R₀] JetAlgebra F U (d+1)) :
    ¬ Function.Surjective f :=
  jet_block_no_surjection block exponent _ (blockJetQuotientMap_surjective block exponent hdegree k)
    hdegree hunique (blockJetQuotientMap_relation block exponent hdegree k) f

end Blocks
end HilbertQuarter.Box
