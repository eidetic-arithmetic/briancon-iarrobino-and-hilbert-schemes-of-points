import MeshRank

/-!
# From simultaneous mesh estimates to Krull dimension bounds
-/
noncomputable section
namespace HilbertQuarter
open Box Branch Monomial ChartRing Mesh Finset
open scoped Classical
attribute [local instance] varType

namespace QuotScheme
variable (K : Type) [Field K] (m e n : ℕ) [NeZero n]

theorem upper_from_mesh (he : 0 < e) {D : ℕ} [NeZero D] {B : ℝ}
    (h : ∀ (E : Type) [Field E] [Infinite E] [Algebra K E] (O : Finset (Idx (Var m) e n)),
      Down O → Borel E (Box.order m) O → O.card = n →
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
        (P : Cells J (band O (grid D O))) (T : P.Data),
        (bill D O : ℝ) + (mass T.slopes T.side Finset.univ)^2/2 ≤ B) :
    topologicalKrullDim (scheme K true m e n) ≤ ↑⌊B⌋₊ ∧
      topologicalKrullDim (scheme K false m e n) ≤ ↑((m+1)*n + ⌊B⌋₊) := by
  apply via_band K m e n he (D := D)
  intro E _ _ _ O ho hb hn
  obtain ⟨J,_,_,P,T,hT⟩ := h E O ho hb hn
  refine ⟨total T.slopes T.side / 2,Nat.le_floor ?_,P.cost E
    (fun hx hz hxy hyz => Box.convex O (grid D O) hxy hyz hx hz) T⟩
  have hp : ((total T.slopes T.side / 2 : ℕ) : ℝ) ≤
      (mass T.slopes T.side Finset.univ)^2/2 := by
    simp only [mass,Real.sq_sqrt (Nat.cast_nonneg _),← total_eq]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact_mod_cast Nat.div_mul_le_self (total T.slopes T.side) 2
  rw [Nat.cast_add]
  exact (add_le_add_right hp _).trans hT


section Scalar
open Finset

omit [NeZero n] in
theorem joined_from_local
    {U : Type} [Fintype U] [DecidableEq U]
    {s : Finset (Idx U e n)} {m : ℕ} {c A : ℝ}
    (he : 0 < e) (hc : 0 ≤ c) (h : Fin e → ℕ)
    (hLocal : ∀ j : Fin e, ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (P : Cells J (Fib s j)) (T : P.Data),
      mass T.slopes T.side univ ≤ c * baseArea m (h j) + A) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (P : Cells J s) (T : P.Data),
      mass T.slopes T.side univ ≤ (e : ℝ) * (c * baseArea m ((∑ j, (h j : ℝ))/e) + A) := by
  choose J hJ hEq P T hT using hLocal
  let _ : ∀ j, Fintype (J j) := hJ
  let _ : ∀ j, DecidableEq (J j) := hEq
  refine ⟨Sigma J,inferInstance,inferInstance,joined P,combine P T,?_⟩
  apply (combine_mass P T).trans
  apply (sum_le_sum (fun j _ => hT j)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_add,mul_left_comm (e:ℝ) c]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (aggregate_area m he h) hc) _

end Scalar


theorem charged_upper (he : 0 < e) (hm : 2 ≤ m) {k : ℕ}
    (hk : 0 < k) (hn : e ≤ n)
    (hgrid : k^12 * gridFactor ((m+1)*4) (m+1)^3 * e ≤ n)
    {c A : ℝ} (hc : 0 ≤ c)
    (hLocal : ∀ (E : Type) [Field E] [Infinite E] [Algebra K E]
      (O : Finset (Idx (Var m) e n)),
      Down O → Borel E (Box.order m) O → O.card = n →
      ∀ j : Fin e, ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
        (P : Cells J (Fib (band O (grid ((m+1)*4) O)) j)) (T : P.Data),
        mass T.slopes T.side univ ≤ c * baseArea m (size O j) + A) :
    let B := 4*(Lower.fac m : ℝ)^2*rankDimension m e n/(k : ℝ) +
      ((e : ℝ)*(c*baseArea m ((n : ℝ)/e)+A))^2/2
    topologicalKrullDim (scheme K true m e n) ≤ ↑⌊B⌋₊ ∧
      topologicalKrullDim (scheme K false m e n) ≤ ↑((m+1)*n + ⌊B⌋₊) := by
  apply upper_from_mesh K m e n he (D := (m+1)*4)
  intro E _ _ _ O ho hb hn'
  obtain ⟨J,_,_,P,T,hT⟩ := joined_from_local (e := e) (n := n) he hc (size O)
    (hLocal E O ho hb hn')
  simp only [← Nat.cast_sum,size_sum,hn'] at hT
  refine ⟨J,inferInstance,inferInstance,P,T,?_⟩
  have hb' : (bill ((m+1)*4) O : ℝ) ≤
      4*(Lower.fac m : ℝ)^2*rankDimension m e n/(k : ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr
    rw [mul_comm]
    apply grid_record_bound O (by rw [var_card]) hm he hn hn'
    rwa [var_card]
  exact add_le_add hb' (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hT 2) (by norm_num))

end QuotScheme
end HilbertQuarter
