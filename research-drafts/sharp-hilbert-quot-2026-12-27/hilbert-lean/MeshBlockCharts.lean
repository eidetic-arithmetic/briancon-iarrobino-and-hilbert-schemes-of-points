import MeshBlockExample
import MeshPolynomialModule
import MeshGraphBaseChange
import MeshGraphObstruction

/-! # Generic normalized charts from the actual padded block modules -/

noncomputable section
open scoped Classical BigOperators TensorProduct Cardinal
namespace HilbertQuarter.Mesh
open Box ChartRing ChartPoints MatrixChart Jets Monomial CoordinateChart Module MvPolynomial
attribute [local instance] varType

variable {K J B : Type} [Field K] [Fintype J] {m d : ℕ} (block : J → B)
  (exponent : J → Var m →₀ ℕ) (hd : ∀ j, (exponent j).degree = d) (k : ℕ)
local notation "R₀" => MvPolynomial (Var m) K
local notation "𝔪₀" => idealOfVars (Var m) K

/-- The highest layer of the unpadded block module. -/
abbrev BlockTopLayer :=
  (LinearMap.ker (blockJetReduction (F := K) block exponent hd (Nat.le_succ k))).restrictScalars K

/-- The padded module before imposing the graph relations. -/
abbrev PaddedBlockBase (i : Var m) (q : ℕ) :=
  PaddedBlockExample (F := K) block exponent hd k (⊥ : Submodule K (BlockJetQuotient (F := K) block exponent hd (k+1)))
    bot_le i q

private theorem finite_jet (t : ℕ) : Module.Finite K (JetAlgebra K (Var m) t) := by
  let b := jetAlgebraCoeffs (F := K) (U := Var m) (n := t) (d := t) le_rfl
  exact Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective

private theorem finite_blocks : Module.Finite K (BlockJetQuotient (F := K) block exponent hd (k+1)) := by
  let _ : Module.Finite K (JetAlgebra K (Var m) (k+1+d)) := finite_jet _
  let W := LinearMap.range (blockJetMultiples (F := K) block exponent hd (k+1))
  exact Module.Finite.of_surjective (W.mkQ.restrictScalars K) W.mkQ_surjective

private theorem finite_padding (i : Var m) (q : ℕ) : Module.Finite K (PaddedBlockBase (K := K) block exponent hd k i q) := by
  let _ := finite_blocks (K := K) block exponent hd k
  let T := blockTopSubmodule (F := K) block exponent hd k ⊥ bot_le
  let _ : Module.Finite K (_ ⧸ T) := Module.Finite.of_surjective (T.mkQ.restrictScalars K) T.mkQ_surjective
  let _ : Module.Finite K (JetAlgebra K (Var m) (d+q)) := finite_jet _
  let f := Ideal.Quotient.factorₐ K (pow_le_paddingIdeal (F := K) i d q)
  let _ : Module.Finite K (BlockPadding (F := K) i d q) := Module.Finite.of_surjective f.toLinearMap
    (Ideal.Quotient.factor_surjective (pow_le_paddingIdeal (F := K) i d q))
  exact inferInstance

omit [Fintype J] in
/-- An explicit ideal power kills the padded module. -/
theorem paddedBlockBase_annihilated (i : Var m) (q : ℕ) (p : R₀)
    (hp : p ∈ 𝔪₀^(max (k+1+d) (d+q))) (z : PaddedBlockBase (K := K) block exponent hd k i q) : p • z = 0 := by
  let W := LinearMap.range (blockJetMultiples (F := K) block exponent hd (k+1))
  let T := blockTopSubmodule (F := K) block exponent hd k ⊥ bot_le
  rcases z with ⟨x,y⟩
  obtain ⟨x',rfl⟩ := T.mkQ_surjective x
  obtain ⟨x'',rfl⟩ := W.mkQ_surjective x'
  apply Prod.ext
  · change p • T.mkQ (W.mkQ x'') = 0
    rw [← map_smul,← map_smul]
    have h : p • x'' = 0 := by
      funext j
      change Ideal.Quotient.mk (𝔪₀^(k+1+d)) p * x'' j = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_pow_right (le_max_left _ _) hp),zero_mul]
    rw [h,map_zero,map_zero]
  · change Ideal.Quotient.mk (paddingIdeal i d q) p * y = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (pow_le_paddingIdeal i d q
      (Ideal.pow_le_pow_right (le_max_right _ _) hp)),zero_mul]

private def topLayerInclusion (i : Var m) (q : ℕ) :
    BlockTopLayer (K := K) block exponent hd k →ₗ[K] PaddedBlockBase (K := K) block exponent hd k i q :=
  ((LinearMap.inl K _ _).comp ((blockTopSubmodule (F := K) block exponent hd k ⊥ bot_le).mkQ.restrictScalars K)).comp
    (BlockTopLayer (K := K) block exponent hd k).subtype

omit [Fintype J] in
private theorem topLayerInclusion_injective (i : Var m) (q : ℕ) :
    Function.Injective (topLayerInclusion (K := K) block exponent hd k i q) := by
  let T := blockTopSubmodule (F := K) block exponent hd k ⊥ bot_le
  have hT : T = ⊥ := by ext x; rfl
  have hi : Function.Injective T.mkQ := LinearMap.ker_eq_bot.mp ((Submodule.ker_mkQ T).trans hT)
  intro u v h
  apply Subtype.ext
  apply hi
  exact congrArg Prod.fst h

omit [Fintype J] in
private theorem topLayerInclusion_coord (i : Var m) (q : ℕ) (j : Var m)
    (z : BlockTopLayer (K := K) block exponent hd k) :
    moduleCoordinates K (PaddedBlockBase (K := K) block exponent hd k i q) m j
      (topLayerInclusion block exponent hd k i q z) = 0 := by
  let T := blockTopSubmodule (F := K) block exponent hd k ⊥ bot_le
  have h : (X j : R₀) • z.val = 0 := blockTop_annihilated block exponent hd k z.val
    (LinearMap.mem_ker.mp z.property) _ (Ideal.subset_span ⟨j,rfl⟩)
  apply Prod.ext
  · change (X j : R₀) • T.mkQ z.val = 0
    rw [← map_smul,h,map_zero]
  · change (X j : R₀) • (0 : BlockPadding i d q) = 0
    exact smul_zero _

/-- On the actual padded block module, a graph of any permitted relation
rank yields the expected Krull lower bound on the normalized punctual chart. -/
theorem paddedBlock_generic_chart (i pvar : Var m) (_hip : pvar ≠ i) (_hd : 0 < d) (q a e n : ℕ)
    (_huniq : ∀ j l, block j = block l → exponent j = exponent l → j = l)
    (_ha : a ≤ finrank K (BlockTopLayer (K := K) block exponent hd k))
    (_he : e = Fintype.card J+1)
    (_hn : n = finrank K (PaddedBlockBase (K := K) block exponent hd k i q)-a) :
    let b := finrank K (BlockTopLayer (K := K) block exponent hd k)
    ∃ (L : Frame m e) (hL : Valid L n),
      let _ := colType L hL
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : Cell L → F),
        Normal L n true (ops L x) (generators L x) ∧
        ((a*(b-a) : ℕ) : Cardinal) ≤ Parameters.count K x ∧
        (∀ f : Space L F →ₗ[F] JetAlgebra F (Var m) (d+1),
          (∀ j z, f (ops L x j z) = (X j : MvPolynomial (Var m) F) • f z) → ¬ Function.Surjective f) ∧
        ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) := by
  subst e
  subst n
  let M := PaddedBlockBase (K := K) block exponent hd k i q
  let H := BlockTopLayer (K := K) block exponent hd k
  let _ := finite_padding (K := K) block exponent hd k i q
  let _ := finite_blocks (K := K) block exponent hd k
  let b := finrank K H
  let e := Fintype.card J+1
  let n := finrank K M-a
  change ∃ (L : Frame m e) (hL : Valid L n), _
  let E : J ⊕ Unit ≃ Fin e := Fintype.equivFinOfCardEq (by simp [e])
  let p := paddedBlockPresentation (F := K) block exponent hd k ⊥ bot_le i q
  let T := moduleCoordinates K M m
  let g := moduleGenerators E p
  have hg : Generates T g := moduleCoordinates_generates E p
    (paddedBlockPresentation_surjective block exponent hd k ⊥ bot_le i q)
  have hends : Ends T g := moduleCoordinates_ends g _
    (fun z hz x => paddedBlockBase_annihilated block exponent hd k i q z hz x)
  let C : Fin a ⊕ Fin (b-a) ≃ Fin b := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le _ha))
  let Hbasis := finBasis K H
  let f := topLayerInclusion (K := K) block exponent hd k i q
  let w := f ∘ Hbasis ∘ C
  let u := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  have hlin : LinearIndependent K (Sum.elim u v) := by
    have he : Sum.elim u v = w := by funext z; cases z <;> rfl
    rw [he]
    exact (Hbasis.linearIndependent.comp C C.injective).map' f
      (LinearMap.ker_eq_bot.mpr (topLayerInclusion_injective block exponent hd k i q))
  choose U hU using fun j => wordRead_surjective T g hg (u j)
  choose V hV using fun j => wordRead_surjective T g hg (v j)
  have hu (r : Var m) (j : Fin a) : T r (u j) = 0 :=
    topLayerInclusion_coord block exponent hd k i q r _
  have hv (r : Var m) (j : Fin (b-a)) : T r (v j) = 0 :=
    topLayerInclusion_coord block exponent hd k i q r _
  obtain ⟨L,hL,x,R,hN,_,_,hR,hG,hCount,hDim⟩ := generic_graph_chart T g
    (moduleCoordinates_commute (K := K) (M := M)) hg hends u v hlin hu hv U V hU hV
  have hn : finrank K M-Fintype.card (Fin a) = n := by simp [n]
  have hDim' : ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) := by
    have hr : ringKrullDim (ChartRing.Ring K L (finrank K M-Fintype.card (Fin a)) true) =
        ringKrullDim (ChartRing.Ring K L n true) := congrArg (fun s => ringKrullDim (ChartRing.Ring K L s true)) hn
    rw [← hr]
    simpa only [Fintype.card_prod,Fintype.card_fin] using hDim
  simp only [Fintype.card_fin] at hL hN
  let _ := colType L hL
  refine ⟨L,hL,GraphField K (Fin a) (Fin (b-a)),inferInstance,inferInstance,x,hN,?_ ,?_ ,hDim'⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin] using hCount
  · intro f hf
    obtain ⟨hdeg,hun,hrel⟩ := paddedBlock_relations (F := K) block exponent hd k ⊥ bot_le i pvar _hip _hd q _huniq
    exact normalized_block_no_scalar_quotient E p _ _ hdeg hun hrel hN R hR hG f hf

end HilbertQuarter.Mesh
