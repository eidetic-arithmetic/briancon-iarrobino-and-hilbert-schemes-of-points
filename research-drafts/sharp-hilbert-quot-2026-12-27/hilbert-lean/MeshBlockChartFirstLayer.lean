import MeshBasisGraphChart
import MeshGraphLowerLayer
import MeshChartFirstLayer
import MeshBlockCoefficientMap
import MeshPolynomialCoefficientTensor

/-! # The punctual graph chart with its first-layer conditions -/

noncomputable section
open scoped Classical TensorProduct Cardinal
namespace HilbertQuarter.Mesh
open Algebra Box ChartPoints ChartRing CoordinateChart Jets MatrixChart Module Monomial MvPolynomial
attribute [local instance] varType

/-- The first-layer conditions expressed on the polynomial module of a
normalized chart. -/
def ChartFirstLayerConditions {F J : Type} [Field F] [Fintype J]
    {m e n d : ℕ} (L : Frame m e) [Finite (Col L)] (E : J ≃ Fin e)
    {x : Cell L → F} (hx : Normal L n true (ops L x) (generators L x)) (b : ℕ) : Prop :=
  let R := MvPolynomial (Var m) F
  let _ := chartPolynomialModule L hx
  ∃ q : (J → R) →ₗ[R] Space L F,
    Function.Surjective q ∧
    (∀ j, q (Pi.single j 1) = generators L x (E j)) ∧
    finrank F (firstRelationSpace d (LinearMap.ker q)) = b ∧
    (∃ f : Space L F →ₗ[R] (J → JetAlgebra F (Var m) d), Function.Surjective f) ∧
    (∀ f : Space L F →ₗ[R] JetAlgebra F (Var m) (d+1), ¬ Function.Surjective f)

/-- A socle graph chart built from a finite block presentation has the
minimum first relation dimension, the free lower jet and the scalar
obstruction on the same normalized module. -/
theorem blockGraphChart_first_layer (K : Type) [Field K] {H M J B : Type} {m d a : ℕ}
    [AddCommGroup H] [Module K H] [Module.Finite K H]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [Module (MvPolynomial (Var m) K) M] [IsScalarTower K (MvPolynomial (Var m) K) M]
    [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
    (block : J → B) (exp : J → Var m →₀ ℕ)
    (hd : ∀ j, (exp j).degree = d)
    (hu : ∀ j l, block j = block l → exp j = exp l → j = l)
    (p : (J → MvPolynomial (Var m) K) →ₗ[MvPolynomial (Var m) K] M)
    (hp : Function.Surjective p)
    (hrel : ∀ b, p (jetBlockRelation block exp b) = 0)
    (cap : ℕ)
    (hcap : ∀ z ∈ (idealOfVars (Var m) K)^cap, ∀ x : M, z • x = 0)
    (f : H →ₗ[K] M) (hf : Function.Injective f)
    (hzero : ∀ r : Var m, ∀ z : H, (X r : MvPolynomial (Var m) K) • f z = 0)
    (ha : a ≤ finrank K H)
    (ρ : M →ₗ[MvPolynomial (Var m) K] BlockJetQuotient (F := K) block exp hd 1)
    (hρ : ∀ v, ρ (p v) = blockJetQuotientMap block exp hd 1 v)
    (hρzero : ∀ z, ρ (f z) = 0)
    (hB : 0 < Fintype.card (FirstLayer (Var m) d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer (Var m) d)) :
    let b := finrank K H
    let n := finrank K M - a
    ∃ (L : Frame m (Fintype.card J)) (hL : Valid L n),
      let _ := colType L hL
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F)
        (x : Cell L → F) (hx : Normal L n true (ops L x) (generators L x)),
        Parameters.count K x = ((a*(b-a) : ℕ) : Cardinal) ∧
        ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) ∧
        ChartFirstLayerConditions (d := d) L (Fintype.equivFin J) hx (Fintype.card B) := by
  let b := finrank K H
  let F := GraphField K (Fin a) (Fin (b-a))
  let R := MvPolynomial (Var m) F
  let E := Fintype.equivFin J
  let T := moduleCoordinates K M m
  let g := moduleGenerators E p
  have hg : Generates T g := moduleCoordinates_generates E p hp
  have he : Ends T g := moduleCoordinates_ends g cap hcap
  let C : Fin a ⊕ Fin (b-a) ≃ Fin b := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ha))
  let Hbasis := finBasis K H
  let w : Fin a ⊕ Fin (b-a) → M := fun z => f (Hbasis (C z))
  let u := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  have hlin : LinearIndependent K (Sum.elim u v) := by
    have h : Sum.elim u v = w := by funext z; cases z <;> rfl
    rw [h]
    exact (Hbasis.linearIndependent.comp C C.injective).map' f (LinearMap.ker_eq_bot.mpr hf)
  choose U hU using fun j => wordRead_surjective T g hg (u j)
  choose V hV using fun j => wordRead_surjective T g hg (v j)
  have htu (r : Var m) (j : Fin a) : T r (u j) = 0 := hzero r (Hbasis (C (.inl j)))
  have htv (r : Var m) (j : Fin (b-a)) : T r (v j) = 0 := hzero r (Hbasis (C (.inr j)))
  let N := BlockJetQuotient (F := F) block exp hd 1
  let s := (blockJetCoefficientMap (F := F) block exp hd 1).comp ρ
  let β := polynomialCoefficientTensor s
  let S := moduleCoordinates F N m
  let q₁ := blockJetQuotientMap (F := F) block exp hd 1
  have hβ (i : Var m) (y : F ⊗[K] M) : β ((T i).baseChange F y) = S i (β y) :=
    polynomialCoefficientTensor_coord s i y
  have hβgen (j : Fin (Fintype.card J)) : β ((1 : F) ⊗ₜ[K] g j) = moduleGenerators E q₁ j := by
    unfold β g moduleGenerators
    rw [polynomialCoefficientTensor_tmul, one_smul]
    change blockJetCoefficientMap block exp hd 1 (ρ (p _)) = _
    rw [hρ, blockJetCoefficientMap_presentation]
    congr 1
    funext k
    by_cases hk : k = E.symm j <;> simp [hk]
  have hβs : Function.Surjective β := by
    apply LinearMap.range_eq_top.mp
    apply moduleCoordinates_generates E q₁ (blockJetQuotientMap_surjective block exp hd 1)
    · intro j
      exact ⟨_, hβgen j⟩
    · rintro i _ ⟨z, rfl⟩
      exact ⟨_, hβ i z⟩
  have hβzero (z : H) : β ((1 : F) ⊗ₜ[K] f z) = 0 := by
    change polynomialCoefficientTensor s ((1 : F) ⊗ₜ[K] f z) = 0
    rw [polynomialCoefficientTensor_tmul, one_smul]
    change blockJetCoefficientMap block exp hd 1 (ρ (f z)) = 0
    rw [hρzero, map_zero]
  obtain ⟨L,hL,x,Rq,Q,hN,_,hR,hG,hQ,hQcoord,hQgen,hCount,hDim⟩ :=
    generic_graph_chart_with_lower_layer T g (moduleCoordinates_commute (K := K) (M := M))
      hg he u v hlin htu htv U V hU hV S β hβs hβ
      (fun j => hβzero (Hbasis (C (.inl j)))) (fun j => hβzero (Hbasis (C (.inr j))))
  let _ := colType L hL
  have hL' : Valid L (finrank K M-a) := by simpa only [Fintype.card_fin] using hL
  have hN' : Normal L (finrank K M-a) true (ops L x) (generators L x) := by
    simpa only [Fintype.card_fin] using hN
  have hcount : Parameters.count K x = ((a*(b-a) : ℕ) : Cardinal) := by
    have hupper := trdeg_le_of_injective (Algebra.adjoin K (Set.range x)).val Subtype.val_injective
    exact le_antisymm (hupper.trans_eq (graphField_trdeg K a (b-a)))
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using hCount)
  have hdim : ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L (finrank K M-a) true) := by
    have hr : ringKrullDim (ChartRing.Ring K L (finrank K M-Fintype.card (Fin a)) true) =
        ringKrullDim (ChartRing.Ring K L (finrank K M-a) true) :=
      congrArg (fun n : ℕ => ringKrullDim (ChartRing.Ring K L n true)) (by rw [Fintype.card_fin])
    rw [← hr]
    simpa only [Fintype.card_prod, Fintype.card_fin] using hDim
  have hfail (f' : Space L F →ₗ[F] JetAlgebra F (Var m) (d+1))
      (hf' : ∀ j z, f' (ops L x j z) = (X j : R) • f' z) : ¬ Function.Surjective f' :=
    normalized_block_no_scalar_quotient E p _ _ hd hu hrel hN Rq hR hG f' hf'
  refine ⟨L,hL',F,inferInstance,inferInstance,x,hN',hcount,hdim,
    normalized_chart_first_layer L hN' E block exp hd Q hQ hQcoord
    ?_ hfail hB hcard⟩
  intro j
  rw [hQgen, hβgen]
  simp [moduleGenerators, E, q₁]

end HilbertQuarter.Mesh
