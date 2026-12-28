import MeshFirstObstruction
import JetBlockQuotient

/-! # Initial relations of a truncated block presentation -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box

open MvPolynomial Module Finset

variable {F U J B : Type} [Field F] [Fintype U] [DecidableEq U]
  [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
local notation "R₀" => MvPolynomial U F
local notation "𝔪₀" => idealOfVars U F

variable (block : J → B) (exp : J → U →₀ ℕ)
  {d : ℕ} (hd : ∀ j, (exp j).degree = d)

omit [Fintype U] [DecidableEq U] [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B] in
/-- In the first-layer quotient all relations have order at least the
common block relation degree. -/
theorem blockFirstLayer_order (v : J → R₀)
    (hv : v ∈ LinearMap.ker (blockJetQuotientMap (F := F) block exp hd 1)) :
    ∀ j, v j ∈ 𝔪₀^d := by
  change (LinearMap.range (blockJetMultiples (F := F) block exp hd 1)).mkQ
    (fun j => Ideal.Quotient.mk _ (v j)) = 0 at hv
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨z, hz⟩ := hv
  intro j
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (z (block j))
  have hs : blockJetMultiples (F := F) block exp hd 1 z j =
      Ideal.Quotient.mk _ (monomial (exp j) 1 * f) := by
    change (show JetAlgebra F U 1 →ₗ[R₀] JetAlgebra F U (1+d) from
      hd j ▸ monomialJetShift (F := F) (exp j) 1) (z (block j)) = _
    rw [← hf]
    generalize d = d' at hd ⊢
    cases hd j
    rfl
  have hdiff : v j - monomial (exp j) 1 * f ∈ 𝔪₀^(1+d) :=
    Ideal.Quotient.eq.mp ((congrFun hz j).symm.trans hs)
  have hm : monomial (exp j) (1:F) ∈ 𝔪₀^d :=
    (monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero).mpr (hd j).ge
  have hsum := (𝔪₀^d).add_mem (Ideal.pow_le_pow_right (by omega : d ≤ 1+d) hdiff)
    ((𝔪₀^d).mul_mem_right f hm)
  simpa only [sub_add_cancel] using hsum

omit [Fintype J] [DecidableEq J] [DecidableEq B] in
/-- The first relation coefficient space is the image of the scalar
multiples of the block relations, so its dimension is at most the
number of nonempty blocks. -/
theorem blockFirstLayer_finrank_le :
    finrank F (firstRelationSpace d (LinearMap.ker (blockJetQuotientMap (F := F) block exp hd 1))) ≤
      Fintype.card B := by
  let A := JetAlgebra F U (1+d)
  let E := jetAlgebraCoeffs (F := F) (U := U) (n := d+1) (d := 1+d) (by omega)
  let index (a : FirstLayer U d) : jetExponents U (d+1) (1+d) :=
    ⟨a.val.val, by simpa only [Nat.add_comm 1 d] using a.val.property⟩
  let read : (J → A) →ₗ[F] (FirstLayer U d → J → F) :=
    LinearMap.pi fun a => LinearMap.pi fun j =>
      ((LinearMap.proj (index a)).comp E.toLinearMap).comp (LinearMap.proj j)
  let map := (blockJetMultiples (F := F) block exp hd 1).restrictScalars F
  have hW : firstRelationSpace d (LinearMap.ker (blockJetQuotientMap (F := F) block exp hd 1)) ≤
      LinearMap.range (read.comp map) := by
    intro _ hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    change (LinearMap.range (blockJetMultiples (F := F) block exp hd 1)).mkQ
      (fun j => Ideal.Quotient.mk _ (v j)) = 0 at hv
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨z, hz⟩ := hv
    exact ⟨z, show read (map z) = _ by
      rw [show map z = fun j => Ideal.Quotient.mk _ (v j) from hz]
      rfl⟩
  let A₁ := jetAlgebraCoeffs (F := F) (U := U) (n := 1) (d := 1) le_rfl
  let _ : Module.Finite F (JetAlgebra F U 1) :=
    Module.Finite.of_surjective A₁.symm.toLinearMap A₁.symm.surjective
  have hone : (jetExponents U 1 1).card = 1 := by
    have he : jetExponents U 1 1 = {fun _ => 0} := by
      ext a
      have ha : a = fun _ => 0 := Subsingleton.elim _ _
      rw [ha]
      simp [jetExponents]
    rw [he, Finset.card_singleton]
  have hdim : finrank F (JetAlgebra F U 1) = 1 := by
    rw [A₁.finrank_eq, finrank_pi, Fintype.card_coe, hone]
  have hdim' : finrank F (B → JetAlgebra F U 1) = Fintype.card B := by
    rw [finrank_pi_fintype, hdim]
    simp
  exact (Submodule.finrank_mono hW).trans ((LinearMap.finrank_range_le _).trans_eq hdim')

/-- A packing by degree-`d` monomials attains the exact minimum when the
number of blocks is the ceiling bound. -/
theorem blockFirstLayer_finrank_eq
    (hunique : ∀ j k, block j = block k → exp j = exp k → j = k)
    (hB : 0 < Fintype.card (FirstLayer U d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer U d)) :
    finrank F (firstRelationSpace d (LinearMap.ker (blockJetQuotientMap (F := F) block exp hd 1))) =
      Fintype.card B := by
  apply le_antisymm (blockFirstLayer_finrank_le block exp hd)
  rw [hcard]
  apply firstRelation_obstruction_minimum d _ (blockFirstLayer_order block exp hd) _ hB
  intro q hq
  let p := blockJetQuotientMap (F := F) block exp hd 1
  let E := p.quotKerEquivOfSurjective (blockJetQuotientMap_surjective block exp hd 1)
  exact blockJetQuotient_no_surjection block exp hd 1 hunique (q.comp E.symm.toLinearMap)
    (hq.comp E.symm.surjective)

omit [DecidableEq J] [DecidableEq B] in
/-- A family member mapping compatibly onto the first-layer block
quotient has the minimum relation dimension as soon as it has the
block obstruction. -/
theorem blockFirstLayer_finrank_eq_of_compatible
    (I : Submodule R₀ (J → R₀))
    (hcompat : I ≤ LinearMap.ker (blockJetQuotientMap (F := F) block exp hd 1))
    (hfail : ∀ q : ((J → R₀) ⧸ I) →ₗ[R₀] JetAlgebra F U (d+1), ¬ Function.Surjective q)
    (hB : 0 < Fintype.card (FirstLayer U d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer U d)) :
    finrank F (firstRelationSpace d I) = Fintype.card B := by
  have hW : firstRelationSpace d I ≤
      firstRelationSpace d (LinearMap.ker (blockJetQuotientMap (F := F) block exp hd 1)) := by
    unfold firstRelationSpace
    exact Submodule.map_mono (fun _ hv => hcompat hv)
  refine le_antisymm ((Submodule.finrank_mono hW).trans (blockFirstLayer_finrank_le block exp hd)) ?_
  rw [hcard]
  exact firstRelation_obstruction_minimum d I
    (fun v hv => blockFirstLayer_order block exp hd v (hcompat hv)) hfail hB

omit [Fintype U] [DecidableEq U] [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B] in
/-- All positions remain free one layer before the degree of the block
relations. -/
theorem blockFirstLayer_free :
    ∃ f : BlockJetQuotient (F := F) block exp hd 1 →ₗ[R₀] (J → JetAlgebra F U d),
      Function.Surjective f := by
  let q := blockJetQuotientMap (F := F) block exp hd 1
  let E := q.quotKerEquivOfSurjective (blockJetQuotientMap_surjective block exp hd 1)
  let rho : (J → R₀) →ₗ[R₀] (J → JetAlgebra F U d) :=
    LinearMap.pi fun j => (Ideal.Quotient.mkₐ R₀ (𝔪₀^d)).toLinearMap.comp (LinearMap.proj j)
  have hker : LinearMap.ker q ≤ LinearMap.ker rho := by
    intro v hv
    rw [LinearMap.mem_ker]
    funext j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (blockFirstLayer_order block exp hd v hv j)
  refine ⟨((LinearMap.ker q).liftQ rho hker).comp E.symm.toLinearMap, ?_⟩
  have hs : Function.Surjective ((LinearMap.ker q).liftQ rho hker) := by
    intro z
    choose v hv using fun j => Ideal.Quotient.mk_surjective (z j)
    exact ⟨(LinearMap.ker q).mkQ v, funext hv⟩
  exact hs.comp E.symm.surjective

end HilbertQuarter.Box
