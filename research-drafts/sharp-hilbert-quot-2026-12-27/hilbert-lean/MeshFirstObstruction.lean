import InitialRelationRank
import JetCoefficientAlgebra
import Mathlib.Algebra.Order.Floor.Div

/-! # The first failed scalar jet depth -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box

open MvPolynomial Module Finset

variable {F U J : Type} [Field F] [Fintype U] [DecidableEq U] [Fintype J]
local notation "R₀" => MvPolynomial U F
local notation "𝔪₀" => idealOfVars U F
private abbrev NextJet (F U : Type) [Field F] (d : ℕ) := JetAlgebra F U (d+1)
local notation "A₀" => NextJet F U

/-- The degree-`d` monomials among the coordinates of the depth-`d+1` jet. -/
abbrev FirstLayer (U : Type) [Fintype U] [DecidableEq U] (d : ℕ) :=
  {a : jetExponents U (d+1) (d+1) // (jetExponentVector a.val).degree = d}

/-- The finite labels for the first layer index all monomials of degree
`d` without repetitions. -/
def firstLayerMonomials (U : Type) [Fintype U] [DecidableEq U] (d : ℕ) :
    FirstLayer U d ≃ {v : U →₀ ℕ // v.degree = d} := by
  apply Equiv.ofBijective (fun a => ⟨jetExponentVector a.val.val, a.property⟩)
  refine ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (Subtype.ext
      (jetExponentVector_injective (congrArg Subtype.val h)))
  · intro a
    have hd : (∑ i, a.val i) = d := (Finsupp.degree_eq_sum _).symm.trans a.property
    let b (i : U) : Fin (d+1) :=
      ⟨a.val i, (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt
        (by rw [hd]; omega)⟩
    have hb : jetExponentVector b = a.val := by
      ext i
      rw [jetExponentVector_apply]
    have hmem : b ∈ jetExponents U (d+1) (d+1) := mem_filter.mpr
      ⟨mem_univ _, by change (∑ i, a.val i) < d+1; rw [hd]; omega⟩
    exact ⟨⟨⟨b,hmem⟩, hb.symm ▸ a.property⟩, Subtype.ext hb⟩

private def initialCoefficientMap (d : ℕ) : (J → R₀) →ₗ[F] (FirstLayer U d → J → F) :=
  LinearMap.pi fun a => LinearMap.pi fun j =>
    (MvPolynomial.lcoeff F (jetExponentVector a.val.val)).comp (LinearMap.proj j)

/-- The degree-`d` relation space as an array of monomial coefficient rows. -/
def firstRelationSpace (d : ℕ) (I : Submodule R₀ (J → R₀)) :
    Submodule F (FirstLayer U d → J → F) :=
  (I.restrictScalars F).map (initialCoefficientMap d)

private def jetRow (d : ℕ) (a : jetExponents U (d+1) (d+1)) : A₀ d →ₗ[F] F :=
  (LinearMap.proj a).comp (jetAlgebraCoeffs le_rfl).toLinearMap

private theorem jetRow_mk (d : ℕ) (a : jetExponents U (d+1) (d+1)) (p : R₀) :
    jetRow d a (Ideal.Quotient.mk _ p) = p.coeff (jetExponentVector a.val) := rfl

private theorem jetRow_smul_order (d : ℕ) (a : jetExponents U (d+1) (d+1))
    (p : R₀) (hp : p ∈ 𝔪₀^d) (z : A₀ d) :
    jetRow d a (p • z) = p.coeff (jetExponentVector a.val) * jetConstant d z := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hq : q - C (constantCoeff q) ∈ 𝔪₀ ^ 1 := by
    rw [mem_pow_idealOfVars_iff']
    intro b hb
    have hb0 : b = 0 := (Finsupp.degree_eq_zero_iff b).mp (by omega)
    subst b
    simp [constantCoeff_eq]
  have hpq := Ideal.mul_mem_mul hp hq
  rw [← pow_add, mul_sub] at hpq
  have hmk : Ideal.Quotient.mk (𝔪₀^(d+1)) (p*q) =
      Ideal.Quotient.mk (𝔪₀^(d+1)) (p*C (constantCoeff q)) :=
    Ideal.Quotient.eq.mpr hpq
  rw [show p • (Ideal.Quotient.mk (𝔪₀^(d+1)) q : A₀ d) =
    Ideal.Quotient.mk (𝔪₀^(d+1)) (p*q) from (map_mul (Ideal.Quotient.mk _) p q).symm]
  rw [hmk, jetRow_mk, mul_comm p, coeff_C_mul, mul_comm]
  rfl

variable [DecidableEq J] {d : ℕ}

private theorem pi_sum_single {S : Type} [Semiring S] (v : J → S) :
    ∑ j, v j • (Pi.single j 1 : J → S) = v := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

private def residueMap {a : ℕ} (f : (J → R₀) →ₗ[R₀] (Fin a → A₀ d)) :
    (J → F) →ₗ[F] (Fin a → F) :=
  LinearMap.pi fun i => ∑ j, jetConstant d (f (Pi.single j 1) i) • LinearMap.proj j

omit [Fintype U] [DecidableEq U] in
private theorem residueMap_apply {a : ℕ} (f : (J → R₀) →ₗ[R₀] (Fin a → A₀ d))
    (v : J → F) (i : Fin a) :
    residueMap f v i = ∑ j, v j * jetConstant d (f (Pi.single j 1) i) := by
  simp [residueMap, mul_comm]

omit [Fintype U] [DecidableEq U] in
private theorem residueMap_surjective {a : ℕ} (f : (J → R₀) →ₗ[R₀] (Fin a → A₀ d))
    (hf : Function.Surjective f) : Function.Surjective (residueMap f) := by
  intro x
  obtain ⟨v, hv⟩ := hf (fun i => Ideal.Quotient.mk _ (C (x i)))
  refine ⟨fun j => constantCoeff (v j), ?_⟩
  funext i
  have h : jetConstant d (f v i) = x i := by
    rw [hv]
    change constantCoeff (C (x i) : R₀) = x i
    simp
  have hsum : jetConstant d (f (∑ j, v j • (Pi.single j 1 : J → R₀)) i) = x i := by
    simpa only [pi_sum_single] using h
  rw [residueMap_apply]
  have hconst (p : R₀) (z : A₀ d) :
      jetConstant d (p • z) = constantCoeff p * jetConstant d z := by
    change jetConstant d (Ideal.Quotient.mk _ p * z) = _
    rw [map_mul]
    rfl
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hconst] using hsum

private theorem residueMap_kills {a : ℕ} {I : Submodule R₀ (J → R₀)}
    (hI : ∀ v ∈ I, ∀ j, v j ∈ 𝔪₀^d)
    (f : (J → R₀) →ₗ[R₀] (Fin a → A₀ d)) (hf : I ≤ LinearMap.ker f) :
    ∀ w ∈ firstRelationSpace d I, ∀ u : FirstLayer U d, residueMap f (w u) = 0 := by
  intro _ hw u
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  funext i
  have h : f v = 0 := hf hv
  have hz := congrArg (fun z : Fin a → A₀ d => jetRow d u.val (z i)) h
  change jetRow d u.val (f v i) = 0 at hz
  have hsum : jetRow d u.val (f (∑ j, v j • (Pi.single j 1 : J → R₀)) i) = 0 := by
    simpa only [pi_sum_single] using hz
  rw [residueMap_apply]
  simpa only [initialCoefficientMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    lcoeff_apply, Pi.zero_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    jetRow_smul_order d u.val _ (hI v hv _)] using hsum

private def liftResidue {a : ℕ} (d : ℕ) (T : (J → F) →ₗ[F] (Fin a → F)) :
    (J → R₀) →ₗ[R₀] (Fin a → A₀ d) :=
  LinearMap.pi fun i => ∑ j, (LinearMap.proj j).smulRight
    (Ideal.Quotient.mk _ (C (T (Pi.single j 1) i)))

private theorem liftResidue_row {a : ℕ} (T : (J → F) →ₗ[F] (Fin a → F))
    (u : jetExponents U (d+1) (d+1)) (v : J → R₀) (i : Fin a) :
    jetRow d u (liftResidue d T v i) = T (fun j => (v j).coeff (jetExponentVector u.val)) i := by
  let c : J → F := fun j => (v j).coeff (jetExponentVector u.val)
  have hc : (∑ j, c j • Pi.single j (1:F)) = c := pi_sum_single c
  calc
    jetRow d u (liftResidue d T v i) = (∑ j, c j • T (Pi.single j 1)) i := by
      simp only [liftResidue, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
      apply Finset.sum_congr rfl
      intro j _
      change jetRow d u (Ideal.Quotient.mk _ (v j) * Ideal.Quotient.mk _ (C _)) = _
      rw [← map_mul, jetRow_mk, mul_comm (v j), coeff_C_mul, mul_comm]
    _ = T c i := by simp only [← map_smul, ← map_sum, hc]

private theorem liftResidue_surjective {a : ℕ} (T : (J → F) →ₗ[F] (Fin a → F))
    (hT : Function.Surjective T) : Function.Surjective (liftResidue d T (U := U)) := by
  intro z
  let E := jetAlgebraCoeffs (F := F) (U := U) (n := d+1) (d := d+1) le_rfl
  choose c hc using fun u : jetExponents U (d+1) (d+1) => hT (fun i => E (z i) u)
  choose v hv using fun j : J => Ideal.Quotient.mk_surjective (E.symm (fun u => c u j))
  have hcoeff (u : jetExponents U (d+1) (d+1)) (j : J) :
      (v j).coeff (jetExponentVector u.val) = c u j := by
    change E (Ideal.Quotient.mk _ (v j)) u = _
    rw [hv, E.apply_symm_apply]
  refine ⟨v, ?_⟩
  funext i
  apply E.injective
  funext u
  change jetRow d u (liftResidue d T v i) = E (z i) u
  rw [liftResidue_row, show (fun j => (v j).coeff (jetExponentVector u.val)) = c u from funext (hcoeff u)]
  exact congrFun (hc u) i

private theorem liftResidue_kills {a : ℕ} {I : Submodule R₀ (J → R₀)}
    (hI : ∀ v ∈ I, ∀ j, v j ∈ 𝔪₀^d) (T : (J → F) →ₗ[F] (Fin a → F))
    (hT : ∀ w ∈ firstRelationSpace d I, ∀ u : FirstLayer U d, T (w u) = 0) :
    I ≤ LinearMap.ker (liftResidue d T) := by
  intro v hv
  rw [LinearMap.mem_ker]
  funext i
  apply (jetAlgebraCoeffs (F := F) (U := U) le_rfl).injective
  funext u
  change jetRow d u (liftResidue d T v i) = 0
  rw [liftResidue_row]
  by_cases hu : (jetExponentVector u.val).degree = d
  · have h := hT (initialCoefficientMap d v) (Submodule.mem_map_of_mem hv) ⟨u,hu⟩
    exact congrFun h i
  · have hlt : (jetExponentVector u.val).degree < d := by
      have hsum := (Finset.mem_filter.mp u.property).2
      simp only [Finsupp.degree_eq_sum, jetExponentVector_apply] at hu ⊢
      omega
    have hz (j : J) := (mem_pow_idealOfVars_iff' _ _).mp (hI v hv j) _ hlt
    rw [show (fun j => (v j).coeff (jetExponentVector u.val)) = (0 : J → F) from funext hz,
      map_zero, Pi.zero_apply]

/-- The maximal rank of a free depth-`d+1` jet quotient is exactly the
codimension of the span of the degree-`d` coefficient rows. -/
theorem firstRelation_jet_rank (d : ℕ) (I : Submodule R₀ (J → R₀))
    (hI : ∀ v ∈ I, ∀ j, v j ∈ 𝔪₀^d) :
    let u := finrank F (initialCoefficientSpan (firstRelationSpace d I))
    (∃ q : ((J → R₀) ⧸ I) →ₗ[R₀] (Fin (Fintype.card J-u) → A₀ d), Function.Surjective q) ∧
    ∀ a (q : ((J → R₀) ⧸ I) →ₗ[R₀] (Fin a → A₀ d)),
      Function.Surjective q → a ≤ Fintype.card J-u := by
  obtain ⟨⟨T,hT,hkill⟩, hupper⟩ := firstRelation_residue_rank (firstRelationSpace d I)
  refine ⟨⟨I.liftQ (liftResidue d T) (liftResidue_kills hI T hkill), ?_⟩, ?_⟩
  · intro z
    obtain ⟨v,hv⟩ := liftResidue_surjective T hT z
    exact ⟨I.mkQ v,hv⟩
  · intro a q hq
    let f := q.comp I.mkQ
    have hf := hq.comp (Submodule.mkQ_surjective I)
    have hkill' : I ≤ LinearMap.ker f := by
      intro v hv
      change q (I.mkQ v) = 0
      simp [(Submodule.Quotient.mk_eq_zero I).mpr hv]
    exact hupper a (residueMap f) (residueMap_surjective f hf) (residueMap_kills hI f hkill')

/-- Failure of the next scalar jet quotient requires at least the ceiling of
the number of generators divided by the number of degree-`d` monomials. -/
theorem firstRelation_obstruction_minimum (d : ℕ) (I : Submodule R₀ (J → R₀))
    (hI : ∀ v ∈ I, ∀ j, v j ∈ 𝔪₀^d)
    (hfail : ∀ q : ((J → R₀) ⧸ I) →ₗ[R₀] A₀ d, ¬ Function.Surjective q)
    (hB : 0 < Fintype.card (FirstLayer U d)) :
    Fintype.card J ⌈/⌉ Fintype.card (FirstLayer U d) ≤ finrank F (firstRelationSpace d I) := by
  let V := initialCoefficientSpan (firstRelationSpace d I)
  obtain ⟨⟨q,hq⟩,_⟩ := firstRelation_jet_rank d I hI
  have hcodim : Fintype.card J - finrank F V = 0 := by
    by_contra h
    let i : Fin (Fintype.card J - finrank F V) := ⟨0, by omega⟩
    apply hfail ((LinearMap.proj i).comp q)
    intro z
    obtain ⟨v,hv⟩ := hq (fun _ => z)
    exact ⟨v, congrFun hv i⟩
  exact (ceilDiv_le_iff_le_mul hB).mpr
    ((Nat.sub_eq_zero_iff_le.mp hcodim).trans (initialCoefficientSpan_finrank _))

/-- The inverse image of a prescribed coefficient space in the first
layer is a polynomial relation submodule. -/
def firstRelationKernel (d : ℕ) (W : Submodule F (FirstLayer U d → J → F)) :
    Submodule R₀ (J → R₀) where
  carrier := {v | (∀ j, v j ∈ 𝔪₀^d) ∧ initialCoefficientMap d v ∈ W}
  zero_mem' := ⟨fun _ => Ideal.zero_mem _, by rw [map_zero]; exact W.zero_mem⟩
  add_mem' := fun ⟨hp, hw⟩ ⟨hp', hw'⟩ =>
    ⟨fun j => Ideal.add_mem _ (hp j) (hp' j), by rw [map_add]; exact W.add_mem hw hw'⟩
  smul_mem' s v := fun ⟨hp, hw⟩ => by
    refine ⟨fun j => (𝔪₀^d).mul_mem_left s (hp j), ?_⟩
    have h : initialCoefficientMap d (s • v) = constantCoeff s • initialCoefficientMap d v := by
      funext a j
      have hrow := jetRow_smul_order d a.val (v j) (hp j) (Ideal.Quotient.mk _ s)
      change (s * v j).coeff (jetExponentVector a.val.val) =
        constantCoeff s * (v j).coeff (jetExponentVector a.val.val)
      change jetRow d a.val (Ideal.Quotient.mk _ (v j) * Ideal.Quotient.mk _ s) = _ at hrow
      rw [← map_mul, jetRow_mk, mul_comm (v j), mul_comm ((v j).coeff _)] at hrow
      exact hrow
    rw [h]
    exact W.smul_mem _ hw

omit [Fintype J] [DecidableEq J] in
/-- Prescribing the relation arrays leaves exactly those arrays in the
first layer. -/
theorem firstRelationKernel_space (d : ℕ) (W : Submodule F (FirstLayer U d → J → F)) :
    firstRelationSpace d (firstRelationKernel d W) = W := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv.2
  · intro hw
    let v (j : J) : R₀ := ∑ a : FirstLayer U d, monomial (jetExponentVector a.val.val) (w a j)
    have hinit : initialCoefficientMap d v = w := by
      funext a j
      change (v j).coeff (jetExponentVector a.val.val) = _
      simp only [v, coeff_sum]
      rw [sum_eq_single a]
      · simp
      · intro b _ hba
        have hn := jetExponentVector_injective.ne
          (Subtype.val_injective.ne (Subtype.val_injective.ne hba))
        simp [coeff_monomial, hn]
      · simp
    have hv (j : J) : v j ∈ 𝔪₀^d := by
      rw [mem_pow_idealOfVars_iff']
      intro b hb
      simp only [v, coeff_sum]
      apply Finset.sum_eq_zero
      intro a _
      have ha : jetExponentVector a.val.val ≠ b := by
        intro he
        exact (Nat.ne_of_lt hb) (he ▸ a.property)
      simp [coeff_monomial, ha]
    exact ⟨v, ⟨hv, hinit.symm ▸ hw⟩, hinit⟩

/-- The minimum is attained by homogeneous initial relations. The full
depth-`d` free jet survives, while every scalar quotient at depth `d+1`
fails. -/
theorem firstRelation_obstruction_attained (d : ℕ) (a₀ : FirstLayer U d) (e : ℕ) (he : 0 < e) :
    ∃ I : Submodule R₀ (Fin e → R₀),
      (∀ v ∈ I, ∀ j, v j ∈ 𝔪₀^d) ∧
      finrank F (firstRelationSpace d I) = e ⌈/⌉ Fintype.card (FirstLayer U d) ∧
      (∃ q : ((Fin e → R₀) ⧸ I) →ₗ[R₀] (Fin e → JetAlgebra F U d), Function.Surjective q) ∧
      (∀ q : ((Fin e → R₀) ⧸ I) →ₗ[R₀] A₀ d, ¬ Function.Surjective q) := by
  obtain ⟨W, hW, htop⟩ := minimumBlockInitialSpace (F := F) a₀ e he
  let I := firstRelationKernel d W
  have hI : ∀ v ∈ I, ∀ j, v j ∈ 𝔪₀^d := fun _ hv => hv.1
  have hspace : firstRelationSpace d I = W := firstRelationKernel_space d W
  refine ⟨I, hI, ?_, ?_, ?_⟩
  · rw [hspace, hW]
  · let pi : (Fin e → R₀) →ₗ[R₀] (Fin e → JetAlgebra F U d) :=
      LinearMap.pi fun j => (Ideal.Quotient.mkₐ R₀ (𝔪₀^d)).toLinearMap.comp (LinearMap.proj j)
    have hpi : I ≤ LinearMap.ker pi := by
      intro v hv
      rw [LinearMap.mem_ker]
      funext j
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI v hv j)
    refine ⟨I.liftQ pi hpi, ?_⟩
    intro x
    choose v hv using fun j => Ideal.Quotient.mk_surjective (x j)
    exact ⟨I.mkQ v, funext hv⟩
  · intro q hq
    let q' : ((Fin e → R₀) ⧸ I) →ₗ[R₀] (Fin 1 → A₀ d) := LinearMap.pi fun _ => q
    have hq' : Function.Surjective q' := by
      intro z
      obtain ⟨v, hv⟩ := hq (z 0)
      exact ⟨v, funext fun i => Subsingleton.elim (0 : Fin 1) i ▸ hv⟩
    have h := (firstRelation_jet_rank d I hI).2 1 q' hq'
    rw [hspace, htop, finrank_top, finrank_fin_fun, Fintype.card_fin] at h
    omega

end HilbertQuarter.Box
