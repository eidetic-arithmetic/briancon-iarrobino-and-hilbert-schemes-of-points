import MeshFullJets
import MeshChartRigidity

/-! # Intrinsic jet defects and free truncated modules -/
noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Jets Monomial Finset Module
attribute [local instance] varType

variable {F : Type} [Field F] {m e n : ℕ} [NeZero n]
  (L : Frame m e) [Finite (Col L)] {x : Cell L → F}
  (hL : Valid L n) (hx : Normal L n true (ops L x) (generators L x))

abbrev chartDefect (d : ℕ) :=
  e*(jetExponents (Var m) n d).card - finrank F (ChartJet L x d)

include hL hx in
private theorem chart_profile (he : 0 < e) :
    ∃ O : Finset (Idx (Var m) e n), O.card = n ∧
      ∀ d : ℕ, finrank F (ChartJet L x d) = (early O d).card := by
  obtain ⟨hw,hlen,_⟩ := punctual_record L hL hx F
  obtain ⟨E,_,_,_,O,_,_,hc,hjets,_⟩ := any_field F he (kernelAt L hx) hw hlen
  refine ⟨O,hc,fun d => ?_⟩
  rw [← chartJetRank L hL hx, hjets]

include hL hx in
theorem chartDefect_mono (he : 0 < e) : Monotone (chartDefect (n := n) (x := x) L) := by
  obtain ⟨O,_,hO⟩ := chart_profile L hL hx he
  intro s t hst
  let U := (univ : Finset (Idx (Var m) e n))
  have hsub (d : ℕ) : early O d ⊆ early U d := filter_subset_filter _ (subset_univ _)
  have hc (d : ℕ) : chartDefect (n := n) (x := x) L d = ((early U d) \ (early O d)).card := by
    rw [chartDefect,card_sdiff,inter_eq_left.mpr (hsub d),full_early_card,hO]
  rw [hc,hc]
  apply card_le_card
  intro b hb
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hb
  have hd : degree b < s := (mem_filter.mp h₁).2
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd.trans_le hst⟩,?_⟩
  exact fun hn => h₂ (mem_filter.mpr ⟨(mem_filter.mp hn).1,hd⟩)

include hL hx in
theorem chartJetRank_mono (he : 0 < e) : Monotone (fun d => finrank F (ChartJet L x d)) := by
  obtain ⟨O,_,hO⟩ := chart_profile L hL hx he
  intro s t hst
  change finrank F (ChartJet L x s) ≤ finrank F (ChartJet L x t)
  rw [hO,hO]
  exact card_le_card (fun b hb =>
    mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.trans_le hst⟩)

include hL hx in
/-- The exact defect controls the number of copies of the smaller jet
that embed in the original punctual module. -/
theorem intrinsic_free_jets {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) :
    letI := chartJetModule L hx s
    ∃ P : Finset (Fin e),
      e - chartDefect (n := n) (x := x) L t / (jetExponents (Var m) n (t-s+1)).card ≤ P.card ∧
      ∃ f : (P → JetAlgebra F (Var m) s) →ₗ[JetAlgebra F (Var m) s] ChartJet L x s,
        Function.Injective f := by
  obtain ⟨P,hP,hi,_⟩ := Mesh.chart_positions_of_defect hL hx hst htn
    (show chartDefect (n := n) (x := x) L t ≤ chartDefect (n := n) (x := x) L t from le_rfl)
  exact ⟨P,hP,chartPositionJetAlgebraMap L hx hL P (hst.trans htn),
    chartPositionJetAlgebraMap_injective L hx hL P (hst.trans htn) hi⟩


omit [NeZero n] in
/-- Any truncated-algebra injection gives a rank bound in the actual jet. -/
theorem free_jet_rank {s : ℕ} (hs : s ≤ n) (P : Finset (Fin e))
    (f : letI := chartJetModule L hx s
      (P → JetAlgebra F (Var m) s) →ₗ[JetAlgebra F (Var m) s] ChartJet L x s)
    (hi : Function.Injective f) :
    P.card*(jetExponents (Var m) n s).card ≤ finrank F (ChartJet L x s) := by
  let A := JetAlgebra F (Var m) s
  let : Module A (ChartJet L x s) := chartJetModule L hx s
  let : IsScalarTower F A (ChartJet L x s) :=
    IsScalarTower.of_algebraMap_smul (A := A) fun (a : F) (v : ChartJet L x s) => by
      change chartJetAlgebraAction L hx s (algebraMap F A a) v = a • v
      rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply]
      rfl
  have h := LinearMap.finrank_le_finrank_of_injective (f := f.restrictScalars F) hi
  let E := jetAlgebraCoeffs (F := F) (U := Var m) hs
  let : Module.Finite F A := Module.Finite.equiv E.symm
  have hf : finrank F (JetAlgebra F (Var m) s) = (jetExponents (Var m) n s).card :=
    E.finrank_eq.trans (by simp)
  rw [finrank_pi_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,hf] at h
  exact h

include hL in
/-- Conversely, any free copy bounds the intrinsic defect at another
depth by the loss of positions together with the intervening layers. -/
theorem defect_of_free_jet (he : 0 < e) {s t : ℕ} (hs : s ≤ n) (P : Finset (Fin e))
    (f : letI := chartJetModule L hx s
      (P → JetAlgebra F (Var m) s) →ₗ[JetAlgebra F (Var m) s] ChartJet L x s)
    (hi : Function.Injective f) :
    chartDefect (n := n) (x := x) L t ≤
      (e-P.card)*(jetExponents (Var m) n s).card +
        e*((jetExponents (Var m) n t).card-(jetExponents (Var m) n s).card) := by
  let Ns := (jetExponents (Var m) n s).card
  let Nt := (jetExponents (Var m) n t).card
  have hr := free_jet_rank L hx hs P f hi
  change P.card*Ns ≤ _ at hr
  have hPA : P.card ≤ e := (card_le_univ P).trans_eq (Fintype.card_fin e)
  have heq : (e-P.card)*Ns = e*Ns - P.card*Ns := Nat.sub_mul _ _ _
  change _ ≤ (e-P.card)*Ns + e*(Nt-Ns)
  by_cases ht : t ≤ s
  · refine (chartDefect_mono L hL hx he ht).trans ?_
    change e*Ns - finrank F (ChartJet L x s) ≤ (e-P.card)*Ns + e*(Nt-Ns)
    rw [heq]
    omega
  · have hst : s ≤ t := Nat.le_of_lt (Nat.lt_of_not_ge ht)
    have hrank := chartJetRank_mono L hL hx he hst
    have hN : Ns ≤ Nt := card_le_card (fun a ha =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans_le hst⟩)
    have hprod := Nat.mul_le_mul_right Ns hPA
    have hprod' := Nat.mul_le_mul_left e hN
    change e*Nt - finrank F (ChartJet L x t) ≤ (e-P.card)*Ns + e*(Nt-Ns)
    rw [heq,Nat.mul_sub]
    change finrank F (ChartJet L x s) ≤ finrank F (ChartJet L x t) at hrank
    omega


include hL hx in
theorem chartJetRank_le_free (he : 0 < e) (d : ℕ) :
    finrank F (ChartJet L x d) ≤ e*(jetExponents (Var m) n d).card := by
  obtain ⟨O,_,hO⟩ := chart_profile L hL hx he
  rw [hO,← full_early_card]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

include hL hx in
theorem chartJetRank_zero (he : 0 < e) : finrank F (ChartJet L x 0) = 0 := by
  obtain ⟨O,_,hO⟩ := chart_profile L hL hx he
  rw [hO]
  simp [early]

end HilbertQuarter.Box
