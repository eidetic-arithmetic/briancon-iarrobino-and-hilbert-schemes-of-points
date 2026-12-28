import MeshStrictErrors
import MeshCentralToUpper

/-!
# Strict scalar mesh estimates
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Box Finset Branch Monomial ChartRing
open scoped Classical
attribute [local instance] varType

/-- A missing standard term well inside the volume-matched simplex. -/
def MissingLow {m e n : ℕ} (O : Finset (Idx (Var m) e n)) (j : Fin e) (ε : ℝ) : Prop :=
  ∃ x : Idx (Var m) e n, x.1 = j ∧ x ∉ O ∧
    (Box.degree x : ℝ) ≤ (1-ε)*meshRadius m (size O j) 0

/-- The same scalar subdivision satisfies the upper bound and, in the
presence of a low-degree omission, a fixed relative deficit. -/
def StrictScalarMesh (m : ℕ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/2 → ∃ a : ℝ, 0 < a ∧
    ∀ {δ : ℝ}, 0 < δ → ∃ H : ℕ,
      ∀ (E : Type) [Field E] [Infinite E] (e n : ℕ)
        (O : Finset (Idx (Var m) e n)), O.card ≤ n → Down O → Borel E (Box.order m) O →
        ∀ j : Fin e, H ≤ size O j →
        ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
          (P : Cells J (Fib (band O (grid ((m+1)*4) O)) j)) (D : P.Data),
          mass D.slopes D.side univ ≤ (1+δ)*baseArea m (size O j)/Real.sqrt 2 ∧
          (MissingLow O j ε →
            mass D.slopes D.side univ ≤ (1-a)*baseArea m (size O j)/Real.sqrt 2)

/-- The strict central estimate starts at a freely increasable trim level. -/
def StrictCentralEstimate (m : ℕ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/2 →
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ T ≥ T₀, ∀ {δ : ℝ}, 0 < δ → ∃ H : ℕ,
        ∀ (E : Type) [Field E] [Infinite E] (e n : ℕ)
          (O : Finset (Idx (Var m) e n)), O.card ≤ n → Down O → Borel E (Box.order m) O →
          ∀ j : Fin e, H ≤ size O j →
          let b := scaleIndex m (size O j)
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
            (P : Cells J (inside (Fib (band O (grid ((m+1)*4) O)) j) b T)) (D : P.Data),
            mass D.slopes D.side univ ≤ (1+δ)*baseArea m (size O j)/Real.sqrt 2 ∧
            (MissingLow O j ε →
              mass D.slopes D.side univ ≤ (1-a)*baseArea m (size O j)/Real.sqrt 2)

theorem strict_central_to_scalar {m : ℕ} (hm : 2 ≤ m) (hC : StrictCentralEstimate m) :
    StrictScalarMesh m := by
  intro ε hε hε'
  obtain ⟨T₀,hT₀,a,ha,hA⟩ := hC hε hε'
  refine ⟨a/2,half_pos ha,?_⟩
  intro δ hδ
  let D := (m+1)*4
  let _ : NeZero D := ⟨by unfold D; omega⟩
  have hr : Fintype.card (Var m) = m+1 := var_card m
  let η := min δ a/(2*Real.sqrt 2)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have hη : 0 < η := div_pos (lt_min hδ ha) (mul_pos (by norm_num) hp)
  obtain ⟨T₁,hT₁,hext⟩ := exterior_tolerance (U := Var m) hr hm D hη
  let T := max T₀ T₁
  obtain ⟨H,hH⟩ := hA T (le_max_left _ _) (half_pos hδ)
  refine ⟨max 1 H,?_⟩
  intro E _ _ e n O hcard ho hb j hj
  have hh : 0 < size O j := (Nat.lt_succ_self 0).trans_le ((le_max_left _ _).trans hj)
  obtain ⟨J,_,_,P,Pdata,hP,hPstrict⟩ := hH E e n O hcard ho hb j ((le_max_right _ _).trans hj)
  have hv := outer_scale_volume (m := m) (D := D) hh
  have hv' : size O j * (2^D)^Fintype.card (Var m) ≤
      2^(Fintype.card (Var m)*scaleIndex m (size O j)+(m+1)*(D+1)) := by rwa [hr]
  obtain ⟨Q,Qdata,hQ⟩ := add_exterior ho (by rw [hr]; omega) P Pdata hv'
  let A := baseArea m (size O j)
  have hA0 : 0 ≤ A := area_nonneg _ (Nat.cast_nonneg _)
  let t := tailRatio (Var m)
  have ht := tailRatio_pos (U := Var m)
  have ht' := tailRatio_lt_one (U := Var m) (by rw [hr]; omega)
  have hext' :
      ((rectangleFactor (Fintype.card (Var m)) * Real.sqrt 2) *
        (2:ℝ)^(((Fintype.card (Var m):ℝ)-1)*scaleIndex m (size O j)+
          2*(((m+1)*(D+1) : ℕ):ℝ))) *
        (t^T*(2*(1-t)⁻¹)^(Fintype.card (Var m))) ≤ η*A := by
    refine le_trans ?_ (hext hh)
    have hT : t^T ≤ t^T₁ := pow_le_pow_of_le_one ht.le ht'.le (le_max_right _ _)
    have hR : 0 ≤ rectangleFactor (Fintype.card (Var m)) := by unfold rectangleFactor; positivity
    gcongr
  have hηδ : η*A ≤ (δ/2)*A/Real.sqrt 2 := by
    unfold η
    rw [show (δ/2)*A/Real.sqrt 2 = (δ/(2*Real.sqrt 2))*A by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) hA0
  have hηa : η*A ≤ (a/2)*A/Real.sqrt 2 := by
    unfold η
    rw [show (a/2)*A/Real.sqrt 2 = (a/(2*Real.sqrt 2))*A by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) hA0
  refine ⟨J ⊕ Levels (Var m) n,inferInstance,inferInstance,Q,Qdata,hQ.trans ?_,fun hm => hQ.trans ?_⟩
  · exact (add_le_add hP (hext'.trans hηδ)).trans_eq (by ring)
  · exact (add_le_add (hPstrict hm) (hext'.trans hηa)).trans_eq (by ring)

end HilbertQuarter.Mesh
