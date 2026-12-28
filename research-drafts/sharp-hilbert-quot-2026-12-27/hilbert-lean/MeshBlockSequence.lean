import MeshBlockCharts
import MeshBlockAsymptotic
import QuotScheme

/-! # An explicit growing-rank sequence of generic block charts -/

noncomputable section
open scoped Classical Cardinal
namespace HilbertQuarter.Mesh
open Box ChartRing ChartPoints MatrixChart Jets Monomial Module Lower MvPolynomial
attribute [local instance] varType

private def oneBlock (d : ℕ) : Fin d → Unit := fun _ => ()

private def blockCoordinate (m : ℕ) (j : Fin (m+1)) : Var m := (Box.order m).symm j

/-- One block contains `d` different monomials of degree `d`, all in two
coordinates. The remaining position is used for padding. -/
def oneBlockExponent (m d : ℕ) (hm : 0 < m) (j : Fin d) : Var m →₀ ℕ :=
  Finsupp.single (blockCoordinate m ⟨0, by omega⟩) j.val +
    Finsupp.single (blockCoordinate m ⟨1, by omega⟩) (d-j.val)

theorem oneBlockExponent_degree (m d : ℕ) (hm : 0 < m) (j : Fin d) :
    (oneBlockExponent m d hm j).degree = d := by
  rw [oneBlockExponent,map_add,Finsupp.degree_single,Finsupp.degree_single,Nat.add_sub_of_le j.isLt.le]

theorem oneBlockExponent_injective (m d : ℕ) (hm : 0 < m) :
    Function.Injective (oneBlockExponent m d hm) := by
  intro j j' h
  apply Fin.ext
  let i₀ : Fin (m+1) := ⟨0,by omega⟩
  let i₁ : Fin (m+1) := ⟨1,by omega⟩
  have hi : blockCoordinate m i₀ ≠ blockCoordinate m i₁ :=
    (Box.order m).symm.injective.ne (by intro he; have := congrArg Fin.val he; simp [i₀,i₁] at this)
  have hc := congrFun (congrArg DFunLike.coe h) (blockCoordinate m i₀)
  change (Finsupp.single (blockCoordinate m i₀) j.val + Finsupp.single (blockCoordinate m i₁) (d-j.val))
      (blockCoordinate m i₀) =
    (Finsupp.single (blockCoordinate m i₀) j'.val + Finsupp.single (blockCoordinate m i₁) (d-j'.val))
      (blockCoordinate m i₀) at hc
  simpa only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hi,add_zero] using hc

private theorem jet_count_mono (m : ℕ) : Monotone (fun t => (jetExponents (Var m) t t).card) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [jetExponents_card_difference]
  exact Nat.le_add_right _ _

/-- A generic normalized punctual chart at the prescribed example length
has at least the one-block graph parameter count. -/
theorem oneBlock_chart (K : Type) [Field K] (m d : ℕ) (hm : 0 < m) (hpos : 0 < d) :
    ∃ (L : Frame m (d+1)) (hL : Valid L (exampleLength m d)),
      let _ := colType L hL
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : Cell L → F),
        Normal L (exampleLength m d) true (ops L x) (generators L x) ∧
        ((exampleParameters m d : ℕ) : Cardinal) ≤ Parameters.count K x ∧
        (∀ f : Space L F →ₗ[F] JetAlgebra F (Var m) (d+1),
          (∀ j z, f (ops L x j z) = (X j : MvPolynomial (Var m) F) • f z) → ¬ Function.Surjective f) ∧
        ((exampleParameters m d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L (exampleLength m d) true) := by
  let k := d*d
  let j := exampleDegree d
  let b := exampleTop m d
  let a := b/2
  let block := oneBlock d
  let exp := oneBlockExponent m d hm
  let hdeg := oneBlockExponent_degree m d hm
  let i : Var m := blockCoordinate m ⟨0,by omega⟩
  let pvar : Var m := blockCoordinate m ⟨1,by omega⟩
  have hi : pvar ≠ i := by
    intro h
    have hh : (1:ℕ) = 0 := congrArg Fin.val ((Box.order m).symm.injective h)
    omega
  let Q := BlockJetQuotient (F := K) block exp hdeg (k+1)
  let top := (⊥ : Submodule K Q)
  have hsurj : Function.Surjective block := fun p => ⟨⟨0,hpos⟩,Subsingleton.elim _ _⟩
  have htop := blockTop_length (F := K) block exp hdeg k hsurj
  have heq : k+1+d = j+1 := by dsimp [k,j,exampleDegree]; omega
  let N (t : ℕ) := (jetExponents (Var m) t t).card
  change finrank K (BlockTopLayer (K := K) block exp hdeg k) + (Fintype.card (Fin d))*N (k+d) +
    (Fintype.card Unit)*N (k+1) = (Fintype.card (Fin d))*N (k+1+d)+(Fintype.card Unit)*N k at htop
  have hplus : N (k+1+d) = N j + layer m j := (congrArg N heq).trans (jetExponents_card_difference m j)
  have hkplus : N (k+1) = N k+layer m k := jetExponents_card_difference m k
  rw [hplus,hkplus,Fintype.card_fin,Fintype.card_unit,one_mul,one_mul,Nat.mul_add] at htop
  have hb : finrank K (BlockTopLayer (K := K) block exp hdeg k) = b := by
    have hj : k+d = j := rfl
    rw [congrArg N hj] at htop
    change _ = d*layer m j-layer m k
    omega
  have hQ := blockJet_quotient_length (F := K) block exp hdeg (k+1) hsurj
  have hQ' := blockTopQuotient_length (F := K) block exp hdeg k top bot_le
  have htop0 : finrank K top = 0 := finrank_bot K Q
  rw [htop0,add_zero] at hQ'
  have hn : finrank K (BlockTopQuotient block exp hdeg k top bot_le) + (jetExponents (Var m) d d).card ≤
      exampleLength m d+a := by
    rw [hQ']
    change finrank K Q + (Fintype.card Unit)*N (k+1) = (Fintype.card (Fin d))*N (k+1+d) at hQ
    rw [Fintype.card_fin,congrArg N heq] at hQ
    have he : N d ≤ N (j+1) := jet_count_mono m (show d ≤ j+1 by dsimp [j,exampleDegree]; omega)
    have hFull : N (j+1) = layer (m+1) j := by
      simpa only [Nat.add_sub_cancel] using jetExponents_card_exact m (j+1) (by omega)
    have hjn : exampleLength m d = (d+1)*N (j+1) := by
      rw [hFull]; rfl
    change finrank K Q+N d ≤ exampleLength m d+a
    rw [hjn,Nat.add_mul,Nat.one_mul]
    omega
  obtain ⟨q,hq⟩ := paddedBlock_exact_length block exp hdeg k top bot_le i (exampleLength m d+a) hn
  have ha : a ≤ finrank K (BlockTopLayer (K := K) block exp hdeg k) := by rw [hb]; exact Nat.div_le_self _ _
  have hn' : exampleLength m d = finrank K (PaddedBlockBase (K := K) block exp hdeg k i q)-a := by
    change finrank K (PaddedBlockBase (K := K) block exp hdeg k i q) = _ at hq
    rw [hq,Nat.add_sub_cancel]
  have huniq : ∀ j l, block j = block l → exp j = exp l → j = l :=
    fun _ _ _ h => oneBlockExponent_injective m d hm h
  have h := paddedBlock_generic_chart block exp hdeg k i pvar hi hpos q a (d+1) (exampleLength m d)
    huniq ha (by simp) hn'
  simpa only [hb,exampleParameters] using h

/-- The one-block sequence attains the leading dimension in normalized
punctual charts of an actual length tending to infinity with growing rank. -/
theorem oneBlock_asymptotic (K : Type) [Field K] (m : ℕ) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ b : ℕ,
      (1-ε)*rankDimension m (d+1) (exampleLength m d) ≤ (b:ℝ) ∧
      (b : WithBot ℕ∞) ≤ topologicalKrullDim (QuotScheme.scheme K true m (d+1) (exampleLength m d)) := by
  obtain ⟨D,hD⟩ := exampleParameters_eventually m hε hε₁
  refine ⟨max D 1,fun d hd => ⟨exampleParameters m d,hD d ((le_max_left _ _).trans hd),?_⟩⟩
  have hd₁ : 1 ≤ d := (le_max_right _ _).trans hd
  obtain ⟨L,hL,F,hF,hA,x,hx,_,_,hDim⟩ := oneBlock_chart K m d hm hd₁
  rw [QuotScheme.dim_eq]
  exact hDim.trans (le_iSup₂_of_le L hL le_rfl)

/-- The same actual chart points have asymptotically maximal parameter
count and have no scalar free quotient at depth `d+1`. -/
theorem oneBlock_obstructed_asymptotic (K : Type) [Field K] (m : ℕ) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (L : Frame m (d+1)) (hL : Valid L (exampleLength m d)),
      let _ := colType L hL
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : Cell L → F),
        Normal L (exampleLength m d) true (ops L x) (generators L x) ∧
        (1-ε)*rankDimension m (d+1) (exampleLength m d) ≤ ((Parameters.count K x).toNat : ℝ) ∧
        ∀ f : Space L F →ₗ[F] JetAlgebra F (Var m) (d+1),
          (∀ j z, f (ops L x j z) = (X j : MvPolynomial (Var m) F) • f z) → ¬ Function.Surjective f := by
  obtain ⟨D,hD⟩ := exampleParameters_eventually m hε hε₁
  refine ⟨max D 1,fun d hd => ?_⟩
  have hd₁ : 1 ≤ d := (le_max_right _ _).trans hd
  obtain ⟨L,hL,F,hF,hA,x,hx,hCount,hObstruction,_⟩ := oneBlock_chart K m d hm hd₁
  let _ := colType L hL
  let _ : Field F := hF
  let _ : Algebra K F := hA
  have hc : exampleParameters m d ≤ (Parameters.count K x).toNat := by
    simpa only [Cardinal.toNat_natCast] using Cardinal.toNat_le_toNat hCount (Parameters.finite K x)
  exact ⟨L,hL,F,hF,hA,x,hx,(hD d ((le_max_left _ _).trans hd)).trans (by exact_mod_cast hc),hObstruction⟩

/-- In literal polynomial-module terms, the asymptotically maximal
examples have no scalar free quotient at the next jet depth. -/
theorem oneBlock_polynomial_asymptotic (K : Type) [Field K] (m : ℕ) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (L : Frame m (d+1)) (hL : Valid L (exampleLength m d)),
      let _ := colType L hL
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : Cell L → F)
        (hx : Normal L (exampleLength m d) true (ops L x) (generators L x)),
        (1-ε)*rankDimension m (d+1) (exampleLength m d) ≤ ((Parameters.count K x).toNat : ℝ) ∧
        let _ := chartPolynomialModule L hx
        ∀ f : Space L F →ₗ[MvPolynomial (Var m) F] JetAlgebra F (Var m) (d+1), ¬ Function.Surjective f := by
  obtain ⟨D,h⟩ := oneBlock_obstructed_asymptotic K m hm hε hε₁
  refine ⟨D,fun d hd => ?_⟩
  obtain ⟨L,hL,F,hF,hA,x,hx,hCount,hObstruction⟩ := h d hd
  let _ := colType L hL
  let _ : Field F := hF
  let _ : Algebra K F := hA
  exact ⟨L,hL,F,hF,hA,x,hx,hCount,chartPolynomialModule_no_surjection L hx (d+1) hObstruction⟩

end HilbertQuarter.Mesh
