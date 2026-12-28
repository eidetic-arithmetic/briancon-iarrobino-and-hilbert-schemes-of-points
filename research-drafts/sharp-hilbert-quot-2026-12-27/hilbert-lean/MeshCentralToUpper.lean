import MeshRoot
import MeshUpper

/-!
# Assembling a central estimate and the summable exterior
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Box Finset Branch Monomial ChartRing
open scoped Classical
attribute [local instance] varType

def CentralEstimate (m : ℕ) : Prop :=
  ∀ (T : ℕ), 0 < T → ∀ {δ : ℝ}, 0 < δ → ∃ H : ℕ,
    ∀ (E : Type) [Field E] [Infinite E] (e n : ℕ)
      (O : Finset (Idx (Var m) e n)), O.card ≤ n → Down O → Borel E (Box.order m) O →
      ∀ j : Fin e, H ≤ size O j →
      let b := scaleIndex m (size O j)
      ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
        (P : Cells J (inside (Fib (band O (grid ((m+1)*4) O)) j) b T)) (D : P.Data),
        mass D.slopes D.side univ ≤ (1+δ)*baseArea m (size O j)/Real.sqrt 2


theorem central_to_scalar {m : ℕ} (hm : 2 ≤ m) (hC : CentralEstimate m) :
    ScalarMesh m := by
  intro δ hd
  let D := (m+1)*4
  let _ : NeZero D := ⟨by unfold D; omega⟩
  have hr : Fintype.card (Var m) = m+1 := var_card m
  let η := δ/(2*Real.sqrt 2)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have hη : 0 < η := div_pos hd (mul_pos (by norm_num) hp)
  obtain ⟨T,hT,hext⟩ := exterior_tolerance hr hm D hη
  obtain ⟨H,hH⟩ := hC T hT (half_pos hd)
  refine ⟨max 1 H,?_⟩
  intro E _ _ e n O hcard ho hb j hj
  have hh : 0 < size O j := (Nat.lt_succ_self 0).trans_le ((le_max_left _ _).trans hj)
  obtain ⟨J,_,_,P,Pdata,hP⟩ := hH E e n O hcard ho hb j ((le_max_right _ _).trans hj)
  have hv := outer_scale_volume (m := m) (D := D) hh
  have hv' : size O j * (2^D)^Fintype.card (Var m) ≤
      2^(Fintype.card (Var m)*scaleIndex m (size O j)+(m+1)*(D+1)) := by rwa [hr]
  obtain ⟨Q,Qdata,hQ⟩ := add_exterior ho (by rw [hr]; omega) P Pdata hv'
  refine ⟨J ⊕ Levels (Var m) n,inferInstance,inferInstance,Q,Qdata,hQ.trans ?_⟩
  apply (add_le_add hP (hext hh)).trans_eq
  unfold η
  field_simp
  ring

end HilbertQuarter.Mesh
