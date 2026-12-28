import MeshChartJets
import MeshToScheme

/-!
# Strict scalar mesh estimates imply rigidity for the actual chart

The strict cost is used only on a missing jet position of typical size.
One joined subdivision pays for all positions. The rank identity in
Borel selection then transfers the exact low-degree defect back to the
original punctual chart.
-/

noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.Mesh
open Box Branch MatrixChart Monomial ChartPoints Jets ChartRing Finset Plucker
attribute [local instance] varType

/-- Local mesh records with a strict cost on missing low terms in
typical-size positions. This is the only geometric input in the
punctual jet transfer. -/
def JetMeshCertificate (m e n D t : ℕ) [NeZero D] (O : Finset (Idx (Var m) e n))
    (η δ totalError : ℝ) : Prop :=
  ∃ err : Fin e → ℝ, (∑ j, err j) ≤ totalError ∧
    ∀ j : Fin e, ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (P : Cells J (Fib (band O (grid D O)) j)) (B : P.Data),
      let c := mass B.slopes B.side univ / Real.sqrt 2
      c ≤ baseArea m (size O j)/2 + err j ∧
      (j ∈ failedPositions O t → 1-η ≤ (size O j : ℝ)/((n : ℝ)/e) →
        (size O j : ℝ)/((n : ℝ)/e) ≤ 1+η →
        c ≤ (1-δ)*(baseArea m (size O j)/2)+err j)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {m e n : ℕ} [NeZero n]
  {D : ℕ} [NeZero D]

/-- Strict scalar input plus a common grid bill gives a bound on the
original low-degree defect, with no field-size assumption. -/
theorem jet_defect_from_mesh (hm : 0 < m) (he : 0 < e)
    (W : Submodule F (Idx (Var m) e n → F)) (hw : Kept (nil F (Var m) e n) W)
    (hn : n + Module.finrank F W = Fintype.card (Idx (Var m) e n))
    (dim t : ℕ) (hdim : (dim : Cardinal) ≤ Plucker.cost K W)
    {η δ τ overhead totalError : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hδ : 0 < δ)
    (hτ : τ ≤ 1)
    (hNear : overhead+(1-τ)^2*rankDimension m e n ≤ (dim : ℝ))
    (hLocal : ∀ (E : Type) [Field E] [Infinite E] [Algebra K E]
      (O : Finset (Idx (Var m) e n)), Down O → Borel E (Box.order m) O → O.card = n →
      (bill D O : ℝ) ≤ overhead ∧ JetMeshCertificate m e n D t O η δ totalError) :
    let C := baseArea m ((n : ℝ)/e)/2
    positionGap m η δ * C * (jetDefect W t : ℝ) ≤
      (τ*(e : ℝ)*C + totalError) * ((jetExponents (Var m) n t).card : ℝ) := by
  obtain ⟨E,_,_,_,O,hO,hB,hcard,hjets,hCost⟩ := any_field K he W hw hn
  obtain ⟨hBill,err,hErr,hLocal⟩ := hLocal E O hO hB hcard
  choose J hJ hEq P B hBnd using hLocal
  let _ : ∀ j, Fintype (J j) := hJ
  let _ : ∀ j, DecidableEq (J j) := hEq
  let T := combine P B
  let c (j : Fin e) := mass (B j).slopes (B j).side univ / Real.sqrt 2
  let s := band O (grid D O)
  have hBd : Invariant.Bound (Band.cut s (nil E (Var m) e n)) ↑(total T.slopes T.side / 2) :=
    (joined P).cost E (fun ha hc hab hbc => Box.convex O (grid D O) hab hbc ha hc) T
  have hd : dim ≤ bill D O + total T.slopes T.side / 2 := by
    have h := hdim.trans (hCost D _ hBd)
    rw [← Nat.cast_add] at h
    exact Nat.cast_le.mp h
  have hmBill : ((total T.slopes T.side / 2 : ℕ) : ℝ) ≤
      (mass T.slopes T.side univ)^2/2 := by
    simp only [mass, Real.sq_sqrt (Nat.cast_nonneg _), ← total_eq]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast Nat.div_mul_le_self (total T.slopes T.side) 2
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos_of_pos (by norm_num)
  have hjoin := combine_mass P B
  have hSum : (∑ j, c j) = (∑ j, mass (B j).slopes (B j).side univ) / Real.sqrt 2 := by
    simp only [c, div_eq_mul_inv, sum_mul]
  have hsq : (mass T.slopes T.side univ)^2/2 ≤ (∑ j, c j)^2 := by
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), ← div_pow, hSum]
    exact pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hsqrt.le)
      (div_le_div_of_nonneg_right hjoin hsqrt.le) _
  have hdim' : (dim : ℝ) ≤ overhead + (∑ j, c j)^2 := by
    have hd' : (dim : ℝ) ≤ (bill D O : ℝ) + ((total T.slopes T.side / 2 : ℕ) : ℝ) := by
      exact_mod_cast hd
    exact hd'.trans (add_le_add hBill (hmBill.trans hsq))
  have h := jet_defect_of_dimension hm he (NeZero.pos n) O hcard W t (hjets t)
    c err hη hη₁ hδ hτ (fun _ => div_nonneg (Real.sqrt_nonneg _) hsqrt.le)
    (fun j => (hBnd j).1) (fun j hj hlo hhi => (hBnd j).2 hj hlo hhi) hdim' hNear
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hErr) (Nat.cast_nonneg _))

/-- The defect estimate for a normalized punctual matrix chart, expressed
using the rank of its actual matrix-space jet quotient. -/
theorem chart_jet_defect_from_mesh {L : Frame m e} [Finite (Col L)] (hL : Valid L n)
    {x : Cell L → F} (hx : Normal L n true (ops L x) (generators L x))
    (hm : 0 < m) (he : 0 < e) (t : ℕ)
    {η δ τ overhead totalError : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hδ : 0 < δ)
    (hτ : τ ≤ 1)
    (hNear : overhead+(1-τ)^2*rankDimension m e n ≤ ((Parameters.count K x).toNat : ℝ))
    (hLocal : ∀ (E : Type) [Field E] [Infinite E] [Algebra K E]
      (O : Finset (Idx (Var m) e n)), Down O → Borel E (Box.order m) O → O.card = n →
      (bill D O : ℝ) ≤ overhead ∧ JetMeshCertificate m e n D t O η δ totalError) :
    let C := baseArea m ((n : ℝ)/e)/2
    let defect := e*(jetExponents (Var m) n t).card - Module.finrank F (ChartJet L x t)
    positionGap m η δ * C * (defect : ℝ) ≤
      (τ*(e : ℝ)*C + totalError) * ((jetExponents (Var m) n t).card : ℝ) := by
  obtain ⟨hw,hLen,hCost⟩ := punctual_record L hL hx K
  let d := (Parameters.count K x).toNat
  have heq : (d : Cardinal) = Parameters.count K x :=
    Cardinal.cast_toNat_of_lt_aleph0 (Parameters.finite K x)
  change _ ≤ _
  have h := jet_defect_from_mesh (D := D) hm he _ hw hLen d t (heq.symm ▸ hCost)
    hη hη₁ hδ hτ hNear hLocal
  simpa only [jetDefect, chartJetRank L hL hx t] using h

/-- Transport any available bound for the chart's intrinsic defect to
an actual coefficient injection at a smaller depth. -/
theorem chart_positions_of_defect {L : Frame m e} [Finite (Col L)] (hL : Valid L n)
    {x : Cell L → F} (hx : Normal L n true (ops L x) (generators L x))
    {s t Δ : ℕ} (hst : s ≤ t) (htn : t ≤ n)
    (hΔ : e*(jetExponents (Var m) n t).card - Module.finrank F (ChartJet L x t) ≤ Δ) :
    ∃ P : Finset (Fin e),
      e - Δ / (jetExponents (Var m) n (t-s+1)).card ≤ P.card ∧
      Function.Injective (chartPositionJetMap L hx P s) ∧
      ∀ i v, chartPositionJetMap L hx P s (positionAction P s i v) =
        chartJetAction L x s i (chartPositionJetMap L hx P s v) := by
  have hw := (punctual_record L hL hx F).1
  obtain ⟨P,hP,hInject,hInter⟩ := chart_ground_jet_positions L hL hx hw hst htn
  have hdef : jetDefect (kernelAt L hx) t ≤ Δ := by simpa only [jetDefect, chartJetRank L hL hx t] using hΔ
  exact ⟨P,(Nat.sub_le_sub_left (Nat.div_le_div_right hdef) e).trans hP,hInject,hInter⟩

end HilbertQuarter.Mesh
