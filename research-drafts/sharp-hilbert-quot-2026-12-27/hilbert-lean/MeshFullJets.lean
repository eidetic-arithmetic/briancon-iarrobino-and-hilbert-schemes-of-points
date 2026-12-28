import MeshChartJetAlgebra

/-!
# Full-rank jets at bounded frame rank
-/
noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Jets Monomial
attribute [local instance] varType

variable {F : Type} [Field F] {m e n : ℕ} [NeZero n]
variable (L : Frame m e) [Finite (Col L)] {x : Cell L → F}
variable (hL : Valid L n) (hx : Normal L n true (ops L x) (generators L x))

include hL in
theorem chartPositionJetMap_univ_surjective (d : ℕ) :
    Function.Surjective (chartPositionJetMap L hx (Finset.univ : Finset (Fin e)) d) := by
  let S := positionTerms (U := Var m) (n := n) (Finset.univ : Finset (Fin e)) d
  intro y
  obtain ⟨v,rfl⟩ := readJet_surjective L hL hx d y
  let a : S → F := v ∘ Subtype.val
  have ht : v - Band.includeVec S a ∈ tailSpace F (Var m) e n d := by
    intro b hb
    by_contra! hb'
    have hS : b ∈ S := by simp [S,positionTerms,early,hb']
    exact hb (by simp [Band.includeVec,hS,a])
  have hk : v - Band.includeVec S a ∈ LinearMap.ker (readJet L hx d) := by
    rw [readJet_ker L hL hx]
    exact Submodule.mem_sup_right ht
  refine ⟨a,?_⟩
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at hk
  exact hk.symm

include hL in
theorem chartPositionJetAlgebraMap_univ_surjective {d : ℕ} (hd : d ≤ n) :
    Function.Surjective
      (chartPositionJetAlgebraMap L hx hL (Finset.univ : Finset (Fin e)) hd) :=
  (chartPositionJetMap_univ_surjective L hL hx d).comp
    (positionJetAlgebraEquiv (F := F) (U := Var m) (Finset.univ : Finset (Fin e)) hd).surjective

include hL in
/-- Once every position survives, the whole canonical free jet is the
actual module jet. This applies in rank one and eventually in bounded rank. -/
def chartFullJetEquiv {d : ℕ} (hd : d ≤ n)
    (hi : Function.Injective (chartPositionJetAlgebraMap L hx hL (Finset.univ : Finset (Fin e)) hd)) :
    letI := chartJetModule L hx d
    (↥(Finset.univ : Finset (Fin e)) → JetAlgebra F (Var m) d)
      ≃ₗ[JetAlgebra F (Var m) d] ChartJet L x d :=
  letI := chartJetModule L hx d
  LinearEquiv.ofBijective (chartPositionJetAlgebraMap L hx hL Finset.univ hd)
    ⟨hi,chartPositionJetAlgebraMap_univ_surjective L hL hx hd⟩

theorem full_positions_of_rank_bound {P : Finset (Fin e)} {ε : ℝ}
    (hP : (1-ε)*(e:ℝ) ≤ (P.card:ℝ)) (hε : ε*e < 1) :
    P = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Fintype.card_fin]
  have ht : P.card ≤ e := (Finset.card_le_univ P).trans_eq (Fintype.card_fin e)
  by_contra! hlt
  have hc : P.card+1 ≤ e := by omega
  have hc' : (P.card:ℝ)+1 ≤ e := by exact_mod_cast hc
  linarith only [hc',hP,hε]

end HilbertQuarter.Box
