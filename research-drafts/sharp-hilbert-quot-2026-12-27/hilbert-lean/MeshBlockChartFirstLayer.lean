import MeshBasisGraphChart
import MeshGraphLowerLayer
import MeshGraphMarkedKernel
import MeshChartFirstLayer
import MeshBlockCoefficientMap
import MeshPolynomialCoefficientTensor
import MeshBlockRelationSpecialization
import FiniteParameterScheme

/-! # The punctual graph chart with its first-layer conditions -/

noncomputable section
open scoped Classical TensorProduct Cardinal
namespace HilbertQuarter.Mesh
open Algebra AlgebraicGeometry Box ChartPoints ChartRing CoordinateChart Jets MatrixChart Module Monomial MvPolynomial PolyModule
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


/-- All field-valued points of the prime evaluation closure satisfy the
three marked first-layer conditions on the same normalized chart. -/
def FirstLayerOnClosure (K J : Type) [Field K] [Fintype J]
    {G : Type} [Field G] [Algebra K G] {m n d : ℕ}
    (L : Frame m (Fintype.card J)) [Finite (Col L)] (hL : Valid L n)
    (x : Cell L → G) (hx : Normal L n true (ops L x) (generators L x)) (q : ℕ) : Prop :=
  let f := (ChartPoints.points K G L hL true).symm ⟨x, hx⟩
  let P := RingHom.ker f.toRingHom
  ∀ (F : Type) [Field F] [Algebra K F] (ψ : (ChartRing.Ring K L n true ⧸ P) →ₐ[K] F),
    let z := ChartPoints.points K F L hL true (ψ.comp (Ideal.Quotient.mkₐ K P))
    ChartFirstLayerConditions (d := d) L (Fintype.equivFin J) z.property q

/-- The graph parameters give a dominant scheme map from a principal open
of an affine space of the indicated dimension to the chart closure. -/
def GraphParameterMap (K A : Type) [Field K] [CommRing A] [Algebra K A] (D : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U), Fintype.card U = D ∧
    ∃ s : MvPolynomial U K, s ≠ 0 ∧
      ∃ f : A →ₐ[K] Localization.Away s,
        DenseRange (Spec.map (CommRingCat.ofHom f.toRingHom))

set_option maxHeartbeats 1200000 in
/-- A socle graph chart built from a finite block presentation has the
minimum first relation dimension, the free lower jet and the scalar
obstruction on the same normalized module. -/
theorem blockGraphChart_first_layer_with_kernel (K : Type) [Field K] {H M J B : Type} {m d a : ℕ}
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
    let F := GraphField K (Fin a) (Fin (b-a))
    let E := Fintype.equivFin J
    let reindex : (Fin (Fintype.card J) → Pol K m) →ₗ[Pol K m]
        (J → Pol K m) := LinearMap.pi fun j => LinearMap.proj (E j)
    let C : Fin a ⊕ Fin (b-a) ≃ Fin b :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ha))
    let w : Fin a ⊕ Fin (b-a) → M := fun z => f (finBasis K H (C z))
    ∃ (L : Frame m (Fintype.card J)) (hL : Valid L n),
      let _ := colType L hL
      ∃ (x : Cell L → F) (hx : Normal L n true (ops L x) (generators L x)),
        (PolyModule.kernel (ops L x) hx.1 (generators L x)).restrictScalars F =
          (GraphRelationSubmodule (fun i => (1 : F) ⊗ₜ[K] w (.inl i))
            (fun j => (1 : F) ⊗ₜ[K] w (.inr j))
            (graphParameters K (Fin a) (Fin (b-a)))).comap
              (tensorMarkedRead (p.comp reindex) F) ∧
        Parameters.count K x = ((a*(b-a) : ℕ) : Cardinal) ∧
        ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) ∧
        ChartFirstLayerConditions (d := d) L (Fintype.equivFin J) hx (Fintype.card B) ∧
        FirstLayerOnClosure K J (d := d) L hL x hx (Fintype.card B) ∧
        GraphParameterMap K (ChartRing.Ring K L n true ⧸ RingHom.ker
          ((ChartPoints.points K F L hL true).symm ⟨x, hx⟩).toRingHom) (a*(b-a)) := by
  let b := finrank K H
  let F := GraphField K (Fin a) (Fin (b-a))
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
  let N := BlockJetQuotient (F := K) block exp hd 1
  let S := moduleCoordinates K N m
  let p₁ := blockJetQuotientMap (F := K) block exp hd 1
  let g₁ := moduleGenerators E p₁
  let β := (ρ.restrictScalars K).baseChange F
  have hβ (i : Var m) (y : F ⊗[K] M) : β ((T i).baseChange F y) = (S i).baseChange F (β y) := by
    induction y using TensorProduct.inductionOn <;>
      simp_all only [β, LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars, map_add]
    case tmul a y =>
      change a ⊗ₜ[K] ρ ((X i : MvPolynomial (Var m) K) • y) =
        a ⊗ₜ[K] ((X i : MvPolynomial (Var m) K) • ρ y)
      rw [map_smul]
  have hβgen (j : Fin (Fintype.card J)) : β ((1 : F) ⊗ₜ[K] g j) = (1 : F) ⊗ₜ[K] g₁ j := by
    rw [LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars]
    unfold g g₁ moduleGenerators
    rw [hρ]
  have hβs : Function.Surjective β := by
    apply LinearMap.baseChange_surjective
    intro z
    obtain ⟨v, rfl⟩ := blockJetQuotientMap_surjective block exp hd 1 z
    exact ⟨p v, hρ v⟩
  have hβzero (z : H) : β ((1 : F) ⊗ₜ[K] f z) = 0 := by
    rw [LinearMap.baseChange_tmul]
    change (1 : F) ⊗ₜ[K] ρ (f z) = 0
    rw [hρzero, TensorProduct.tmul_zero]
  obtain ⟨L,hL,x,Rq,Q,hN,_,hker,hR,hG,_,hQcoord,hQgen,hCount,hDim⟩ :=
    generic_graph_chart_with_lower_layer T g (moduleCoordinates_commute (K := K) (M := M))
      hg he u v hlin htu htv U V hU hV (fun i => (S i).baseChange F) β hβs hβ
      (fun j => hβzero (Hbasis (C (.inl j)))) (fun j => hβzero (Hbasis (C (.inr j))))
  let _ := colType L hL
  have hL' : Valid L (finrank K M-a) := by simpa only [Fintype.card_fin] using hL
  have hN' : Normal L (finrank K M-a) true (ops L x) (generators L x) := by
    simpa only [Fintype.card_fin] using hN
  let reindex : (Fin (Fintype.card J) → Pol K m) →ₗ[Pol K m]
      (J → Pol K m) := LinearMap.pi fun j => LinearMap.proj (E j)
  have hmarked (j : Fin (Fintype.card J)) :
      Rq (tensorMarkedGenerators (p.comp reindex) F j) = generators L x j := by
    have hgen : moduleGenerators (Equiv.refl (Fin (Fintype.card J))) (p.comp reindex) j =
        moduleGenerators E p j := by
      let _ : DecidableEq J := fun a b => Classical.propDecidable (a = b)
      let _ : DecidableEq (Fin (Fintype.card J)) := fun a b => Classical.propDecidable (a = b)
      simp only [moduleGenerators, Equiv.refl_symm, Equiv.refl_apply, LinearMap.comp_apply]
      congr 1
      funext l
      simp only [reindex, LinearMap.pi_apply, LinearMap.proj_apply]
      by_cases hl : l = E.symm j
      · subst l
        simp only [Equiv.apply_symm_apply, Pi.single_eq_same]
      · have hl' : E l ≠ j := fun h => hl (E.eq_symm_apply.mpr h)
        rw [Pi.single_eq_of_ne, Pi.single_eq_of_ne] <;> assumption
    rw [tensorMarkedGenerators, hgen]
    exact hG j
  have hPolynomial := normalizedMarkedKernel_eq_comap (p.comp reindex) L x hN'
    Rq hR hmarked _ hker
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
  have hrel' := blockWordRelations_of_comparison L E block exp p hrel x Rq hR hG
  have hconditions {A : Type} [Field A] [Algebra K A] {y : Cell L → A}
      (hy : Normal L (finrank K M-a) true (ops L y) (generators L y))
      (hr : BlockWordRelations L E block exp y)
      (Q' : Space L A →ₗ[A] A ⊗[K] N)
      (hQ' : ∀ i z, Q' (ops L y i z) = (S i).baseChange A (Q' z))
      (hQ'g : ∀ j, Q' (generators L y j) = (1 : A) ⊗ₜ[K] g₁ j) :
      ChartFirstLayerConditions (d := d) L E hy (Fintype.card B) := by
    let _ : DecidableEq J := fun a b => Classical.propDecidable (a = b)
    let N' := BlockJetQuotient (F := A) block exp hd 1
    let σ := blockJetCoefficientMap (K := K) (F := A) block exp hd 1
    let P := (polynomialCoefficientTensor σ).comp Q'
    let p' := blockJetQuotientMap (F := A) block exp hd 1
    have hpX (i : Var m) (z : Space L A) :
        P (ops L y i z) = (X i : MvPolynomial (Var m) A) • P z := by
      change polynomialCoefficientTensor σ (Q' (ops L y i z)) = _
      rw [hQ']
      exact polynomialCoefficientTensor_coord σ i (Q' z)
    have hpg (j : J) :
        P (generators L y (E j)) = p' (Pi.single j 1) := by
      change polynomialCoefficientTensor σ (Q' (generators L y (E j))) = _
      rw [hQ'g, polynomialCoefficientTensor_tmul, one_smul]
      unfold σ g₁ moduleGenerators p₁ p'
      rw [Equiv.symm_apply_apply, blockJetCoefficientMap_presentation]
      congr 1
      funext k
      by_cases hk : k = j <;> simp [hk]
    have hps : Function.Surjective P := by
      apply LinearMap.range_eq_top.mp
      apply moduleCoordinates_generates E p' (blockJetQuotientMap_surjective block exp hd 1)
      · intro j
        refine ⟨generators L y j, ?_⟩
        simpa only [moduleGenerators, Equiv.apply_symm_apply] using hpg (E.symm j)
      · rintro i _ ⟨z, rfl⟩
        exact ⟨ops L y i z, hpX i z⟩
    exact normalized_chart_first_layer_of_polynomial_obstruction L hy E block exp hd P hps
      hpX hpg (blockWordRelations_no_scalar L E block exp hy hr hd hu) hB hcard
  have hQgen' (j) : Q (generators L x j) = (1 : F) ⊗ₜ[K] g₁ j :=
    (hQgen j).trans (hβgen j)
  let C₀ := ChartRing.Ring K L (finrank K M-a) true
  let ev := (ChartPoints.points K F L hL' true).symm ⟨x, hN'⟩
  let I := RingHom.ker ev.toRingHom
  let A₀ := C₀ ⧸ I
  let proj : C₀ →ₐ[K] A₀ := Ideal.Quotient.mkₐ K I
  let inj : A₀ →ₐ[K] F := Ideal.Quotient.liftₐ I ev (fun _ hz => RingHom.mem_ker.mp hz)
  have hinj : Function.Injective inj := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr hy)
  let z := (ChartPoints.points K A₀ L hL' true proj).val
  have he : inj ∘ z = x := by
    funext c
    have h := congrArg (fun y : {x : Cell L → F // Normal L (finrank K M-a) true
        (ops L x) (generators L x)} => y.val c)
      ((ChartPoints.points K F L hL' true).apply_symm_apply ⟨x, hN'⟩)
    exact h
  have hclosed : FirstLayerOnClosure K J (d := d) L hL' x hN' (Fintype.card B) := by
    intro A _ _ ψ
    let y := ChartPoints.points K A L hL' true (ψ.comp proj)
    have hy : Normal L (finrank K M-a) true (ops L (ψ ∘ z)) (generators L (ψ ∘ z)) :=
      y.property
    have hr := blockWordRelations_specialize L E block exp hL' inj hinj ψ z (he.symm ▸ hrel')
    obtain ⟨Q', hQ'c, hQ'g⟩ := fixedWordComparison_specializes L hL' S g₁ inj hinj ψ z
      (he.symm ▸ hN') Q (he.symm ▸ hQcoord) (he.symm ▸ hQgen')
    exact hconditions hy hr Q' hQ'c hQ'g
  let _ : Algebra.FiniteType K C₀ := inferInstance
  obtain ⟨s, hs, morph, _, hdense⟩ := finiteType_fractionField_dominant_closure (S := MvPolynomial (Fin a × Fin (b-a)) K) ev
  have hmorph : GraphParameterMap K A₀ (a*(b-a)) :=
    ⟨Fin a × Fin (b-a), inferInstance, by simp, s, hs, morph, hdense⟩
  exact ⟨L,hL',x,hN',hPolynomial,hcount,hdim,
    hconditions hN' hrel' Q hQcoord hQgen', hclosed, hmorph⟩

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
        ChartFirstLayerConditions (d := d) L (Fintype.equivFin J) hx (Fintype.card B) ∧
        FirstLayerOnClosure K J (d := d) L hL x hx (Fintype.card B) ∧
        GraphParameterMap K (ChartRing.Ring K L n true ⧸ RingHom.ker
          ((ChartPoints.points K F L hL true).symm ⟨x, hx⟩).toRingHom) (a*(b-a)) := by
  obtain ⟨L,hL,x,hN,_,hcount,hdim,hfirst,hclosed,hmap⟩ :=
    blockGraphChart_first_layer_with_kernel K block exp hd hu p hp hrel cap hcap
      f hf hzero ha ρ hρ hρzero hB hcard
  exact ⟨L,hL,GraphField K (Fin a) (Fin (finrank K H-a)),inferInstance,inferInstance,
    x,hN,hcount,hdim,hfirst,hclosed,hmap⟩

end HilbertQuarter.Mesh
