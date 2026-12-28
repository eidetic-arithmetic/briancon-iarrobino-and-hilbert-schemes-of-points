import FieldPointDimension
import MeshSupportScale

/-! # Dimension transfer from local Quot charts and moving point fields -/
noncomputable section
open scoped Classical BigOperators Cardinal
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.SmoothJets
open FieldPointDimension AffineTest Mesh MeshSupport Lower
open ChartPoints ChartRing MatrixChart Parameters Jets Monomial
attribute [local instance] varType

/-- The marked local summands determine the original quotient over a
common coefficient field containing their support field and chart entries. -/
def LocalQuotientReconstruction {K G : Type} [Field K] [Field G] [Algebra K G]
    {Y : Scheme.{0}} {q : Y ⟶ affine K} (p : Points q G)
    (m e l : ℕ) (v : Fin l → ℕ) (E : IntermediateField K G) : Prop :=
  ∃ (L : Fin l → Frame m e) (hL : ∀ a, Valid (L a) (v a))
    (x : (a : Fin l) → Cell (L a) → G),
    (∀ a, let _ := colType (L a) (hL a)
      Normal (L a) (v a) true (ops (L a) (x a)) (generators (L a) (x a))) ∧
    ∀ B : IntermediateField E G, (∀ a i, x a i ∈ B) →
      ∃ u : Points q (B.restrictScalars K), changeField (B.restrictScalars K).val u = p

/-- Support decomposition, fields of the marked points, and local charts. -/
def QuotientSupportDescent {K : Type} [Field K] {Y : Scheme.{0}} (q : Y ⟶ affine K)
    (m e n : ℕ) : Prop :=
  ∀ (G : Type) [Field G] [IsAlgClosed G] [Algebra K G] (p : Points q G),
    ∃ (l : ℕ) (v : Fin l → ℕ) (E : IntermediateField K G),
      (∀ i, 0 < v i) ∧ (∑ i, v i) = n ∧
      Algebra.trdeg K E ≤ (((m+1)*l : ℕ) : Cardinal) ∧
      LocalQuotientReconstruction p m e l v E

theorem local_records_descend {K G : Type} [Field K] [Field G] [Algebra K G]
    {Y : Scheme.{0}} {q : Y ⟶ affine K} {p : Points q G}
    {m e l : ℕ} {v : Fin l → ℕ} {E : IntermediateField K G}
    (h : LocalQuotientReconstruction p m e l v E)
    (D : ℕ → ℕ) (hD : ∀ v, topologicalKrullDim (QuotScheme.scheme E true m e v) ≤ ↑(D v)) :
    ∃ (B : IntermediateField E G) (u : Points q (B.restrictScalars K)),
      Algebra.trdeg K (B.restrictScalars K) ≤ Algebra.trdeg K E + (∑ a, ((D (v a) : ℕ) : Cardinal)) ∧
      changeField (B.restrictScalars K).val u = p := by
  obtain ⟨L,hL,x,hx,hReconstruct⟩ := h
  let c (z : (a : Fin l) × Cell (L a)) := x z.1 z.2
  let B := generated E c
  obtain ⟨u,hu⟩ := hReconstruct B (fun a i => Parameters.mem E c ⟨a,i⟩)
  refine ⟨B,u,?_,hu⟩
  rw [← trdeg_add_eq K E (A := B.restrictScalars K)]
  refine add_le_add le_rfl ?_
  change Algebra.trdeg E B ≤ _
  rw [← field_count E c]
  apply (count_family (K := E) x).trans
  refine Finset.sum_le_sum fun a _ => ?_
  let _ := colType (L a) (hL a)
  exact (QuotScheme.upper_iff E true m e (v a) (D (v a))).1 (hD (v a))
    (L a) (hL a) G (x a) (hx a)


theorem quot_support_upper_of_presentation {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (Y : Scheme.{0}) (q : Y ⟶ affine K),
        AffinePresentation q → QuotientSupportDescent q m e n →
        topologicalKrullDim Y ≤ ↑⌊(1+ε)*rankDimension m e n⌋₊ := by
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨B,hB⟩ := uniform_local_cost hm hδ
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 (((B:ℝ)+(m+1))*(4*(fac m:ℝ)^2)/δ))
  have hJ1 : 1 ≤ J := Nat.cast_le.mp ((le_max_left _ _).trans hJ.le)
  have hJbill : ((B:ℝ)+(m+1))*(4*(fac m:ℝ)^2) ≤ δ*(J:ℝ) := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hJ.le)
    linarith only [h]
  refine ⟨J^3,?_⟩
  intro e n he hn K _ Y q P hsplit
  have hn₀ : 0 < n := (Nat.mul_pos (pow_pos (Nat.succ_le_iff.mp hJ1) _) he).trans_le hn
  apply (P.dim_le_iff_descendsAfterExtension _).mpr
  intro F _ _ p
  let G := AlgebraicClosure F
  let i := IsScalarTower.toAlgHom K F G
  obtain ⟨l,v,E,hv,hvol,hE,hx⟩ := hsplit G (changeField i p)
  obtain ⟨D,hD,hlocal⟩ := hB e he E
  obtain ⟨C,u,hcu,hcu'⟩ := local_records_descend hx D hD
  let α := 2*exponent m
  let A := (1+δ)*rankPower m e
  let R := rankDimension m e n
  have hα : 1 ≤ α := (by norm_num : (1:ℝ) ≤ 4/3).trans (exponent_lower hm)
  have hA : 0 ≤ A := mul_nonneg (by linarith) (rankPower_nonneg m e)
  have hvn (a : Fin l) : (v a:ℝ) ≤ n := by
    rw [← hvol]
    exact_mod_cast Finset.single_le_sum (fun a _ => Nat.zero_le (v a)) (Finset.mem_univ a)
  have hsum := sum_support_cost v (fun a => (D (v a):ℝ)) hα hA hvol hvn (fun a => hlocal (v a))
  have hpow : (n:ℝ)*(n:ℝ)^(α-1) = (n:ℝ)^α := by
    calc
      _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(α-1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hn₀),show 1+(α-1) = α by ring]
  rw [mul_assoc A,hpow] at hsum
  have hmain : A*(n:ℝ)^α = (1+δ)*R := by rw [mul_assoc,← rankDimension_eq_power]
  rw [hmain] at hsum
  have hlen : l ≤ n := by
    calc
      l = ∑ _ : Fin l, (1:ℕ) := by simp
      _ ≤ ∑ a, v a := Finset.sum_le_sum fun a _ => hv a
      _ = n := hvol
  have hlin : (((m+1)*l : ℕ):ℝ) + ((B*e : ℕ):ℝ)*n ≤ δ*R := by
    apply le_trans _ (linear_absorbs hm he hJ1 hn hδ hJbill)
    have he1 : (1:ℝ) ≤ e := by exact_mod_cast he
    have hl : (l:ℝ) ≤ n := Nat.cast_le.mpr hlen
    push_cast
    have ht : (m+1:ℝ)*l ≤ (m+1:ℝ)*n :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    nlinarith only [ht,mul_nonneg (mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity)
      (sub_nonneg.mpr he1)) (Nat.cast_nonneg (α := ℝ) n)]
  have hfloor : (m+1)*l + ∑ a, D (v a) ≤ ⌊(1+ε)*R⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_sum]
    have hEq : (1+ε)*R = (1+δ)*R+δ*R := by unfold δ; ring
    linarith only [hsum,hlin,hEq]
  refine ⟨G,inferInstance,inferInstance,i,C.restrictScalars K,inferInstance,inferInstance,
    (C.restrictScalars K).val,u,hcu.trans ?_,hcu'⟩
  refine (add_le_add hE le_rfl).trans ?_
  simpa only [Nat.cast_add,Nat.cast_sum] using (Nat.cast_le.mpr hfloor : (_ : Cardinal) ≤ _)

theorem quot_support_upper {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (Y : Scheme.{0}) (q : Y ⟶ affine K)
        [LocallyOfFiniteType q], QuotientSupportDescent q m e n →
        topologicalKrullDim Y ≤ ↑⌊(1+ε)*rankDimension m e n⌋₊ := by
  obtain ⟨C,hC⟩ := quot_support_upper_of_presentation hm hε
  exact ⟨C,fun e n he hn K _ Y q _ => hC e n he hn K Y q (ofLocallyOfFiniteType q)⟩

end HilbertQuarter.SmoothJets
