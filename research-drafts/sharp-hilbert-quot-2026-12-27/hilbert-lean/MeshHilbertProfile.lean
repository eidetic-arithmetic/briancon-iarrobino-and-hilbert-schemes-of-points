import MeshIntrinsicJet
import MeshJetEnumeration

/-! # The intrinsic defect and the graded Hilbert function -/
noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Jets Monomial Finset Module PolyModule
attribute [local instance] varType

variable {F : Type} [Field F] {m e n : ℕ} [NeZero n]
  (L : Frame m e) [Finite (Col L)] {x : Cell L → F}
  (hL : Valid L n) (hx : Normal L n true (ops L x) (generators L x))

theorem chartTail_antitone : Antitone (chartTail L x) := by
  intro a b hab
  apply Submodule.span_mono
  rintro z ⟨j,w,h,rfl⟩
  exact ⟨j,w,hab.trans h,rfl⟩

abbrev chartLayer (d : ℕ) :=
  chartTail L x d ⧸ (chartTail L x (d+1)).comap (chartTail L x d).subtype

theorem chartLayer_rank (d : ℕ) :
    (finrank F (chartLayer (x := x) L d) : ℤ) =
      (finrank F (ChartJet L x (d+1)) : ℤ) - (finrank F (ChartJet L x d) : ℤ) := by
  have h₁ := Submodule.finrank_quotient_add_finrank (chartTail L x d)
  have h₂ := Submodule.finrank_quotient_add_finrank (chartTail L x (d+1))
  have hc := (Submodule.comapSubtypeEquivOfLe (chartTail_antitone (x := x) L (Nat.le_succ d))).finrank_eq
  have h₃ := Submodule.finrank_quotient_add_finrank ((chartTail L x (d+1)).comap (chartTail L x d).subtype)
  rw [hc] at h₃
  change finrank F (ChartJet L x d) + finrank F (chartTail L x d) = _ at h₁
  change finrank F (ChartJet L x (d+1)) + finrank F (chartTail L x (d+1)) = _ at h₂
  change finrank F (chartLayer (x := x) L d) + finrank F (chartTail L x (d+1)) =
    finrank F (chartTail L x d) at h₃
  omega

omit [NeZero n] in
include hL hx in
theorem chartJet_rank_full :
    finrank F (ChartJet L x n) = n := by
  let T := ops L x
  let v := generators L x
  have hp : power F m e n ≤ PolyModule.kernel T hx.1 v := (power_le _ _).mpr (fun j w hw => by
    change PolyModule.read T hx.1 v (vector F j w) = 0
    rw [PolyModule.read_vector]
    exact hx.2.2 rfl j w hw)
  have ht : chartTail L x n = ⊥ := by
    apply le_antisymm _ bot_le
    rw [chartTail_eq_power L hx, Submodule.map_le_iff_le_comap]
    exact fun a ha => hp ha
  have h := Submodule.finrank_quotient_add_finrank (chartTail L x n)
  have htail : finrank F (chartTail L x n) = 0 :=
    (congrArg (fun W : Submodule F (Space L F) => finrank F W) ht).trans (finrank_bot F (Space L F))
  change finrank F (ChartJet L x n) + finrank F (chartTail L x n) = _ at h
  rw [htail,add_zero] at h
  let _ := colType L hL
  exact h.trans ((finrank_pi F).trans (col_card L hL))


include hL hx in
/-- For an actual punctual chart the full distance from the free graded
profile below t is exactly the intrinsic defect at t plus the remaining
length. The reference counts are the monomials of the truncated box. -/
theorem chart_profile_distance (he : 0 < e) {t : ℕ} (ht : t ≤ n) :
    (∑ d ∈ range n,
      |(finrank F (chartLayer (x := x) L d) : ℤ) -
        (if d < t then
          (e * (jetExponents (Var m) n (d+1)).card : ℤ) -
          (e * (jetExponents (Var m) n d).card : ℤ) else 0)|) =
      (chartDefect (n := n) (x := x) L t : ℤ) + (finrank F (chartTail L x t) : ℤ) := by
  let U (d : ℕ) : ℤ := e * (jetExponents (Var m) n d).card
  let V (d : ℕ) : ℤ := finrank F (ChartJet L x d)
  let δ (d : ℕ) : ℤ := U d - V d
  let f (d : ℕ) : ℤ := |(finrank F (chartLayer (x := x) L d) : ℤ) -
    (if d<t then U (d+1)-U d else 0)|
  have hδ (d : ℕ) : (chartDefect (n := n) (x := x) L d : ℤ) = δ d := by
    unfold chartDefect δ U V
    rw [Int.natCast_sub (chartJetRank_le_free L hL hx he d),Nat.cast_mul]
  have hδmono : Monotone δ := by
    intro a b hab
    rw [← hδ,← hδ]
    exact_mod_cast chartDefect_mono L hL hx he hab
  have hfront (d : ℕ) (hd : d < t) : f d = δ (d+1)-δ d := by
    have h := hδmono (Nat.le_succ d)
    change U d - V d ≤ U (d+1) - V (d+1) at h
    unfold f δ
    rw [ite_eq_left hd,chartLayer_rank]
    change |V (d+1)-V d-(U (d+1)-U d)| = _
    have hn : V (d+1)-V d-(U (d+1)-U d) ≤ 0 := by omega
    rw [abs_of_nonpos hn]
    omega
  have hback (d : ℕ) (hd : t ≤ d) : f d = V (d+1)-V d := by
    unfold f
    rw [ite_eq_right (not_lt.mpr hd),sub_zero,abs_of_nonneg (Int.natCast_nonneg _),chartLayer_rank]
  have htotal : (∑ d ∈ range n, f d) = δ t-δ 0 + (V n-V t) := by
    rw [← sum_range_add_sum_Ico f ht]
    congr 1
    · rw [← sum_range_sub δ]
      exact sum_congr rfl (fun d hd => hfront d (mem_range.mp hd))
    · rw [← sum_Ico_sub V ht]
      exact sum_congr rfl (fun d hd => hback d (mem_Ico.mp hd).1)
  have hzero : δ 0 = 0 := by
    unfold δ U V
    rw [chartJetRank_zero L hL hx he]
    simp [jetExponents]
  have htail : V n - V t = (finrank F (chartTail L x t):ℤ) := by
    unfold V
    rw [chartJet_rank_full L hL hx]
    let _ := colType L hL
    have h := Submodule.finrank_quotient_add_finrank (chartTail L x t)
    rw [finrank_pi F,col_card L hL] at h
    change finrank F (ChartJet L x t) + finrank F (chartTail L x t) = n at h
    omega
  change (∑ d ∈ range n, f d) = _
  rw [htotal,hzero,sub_zero,htail,← hδ]

theorem jetExponents_card_resize (m : ℕ) {n t : ℕ} (ht : t ≤ n) :
    (jetExponents (Var m) n t).card = (jetExponents (Var m) t t).card := by
  let E : ↥(jetExponents (Var m) n t) ≃ ↥(jetExponents (Var m) t t) := {
    toFun x :=
      ⟨fun i => ⟨(x.val i).val,(single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt
        ((mem_filter.mp x.property).2)⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp x.property).2⟩⟩
    invFun x := ⟨fun i => Fin.castLE ht (x.val i),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp x.property).2⟩⟩
    left_inv x := by apply Subtype.ext; funext i; rfl
    right_inv x := by apply Subtype.ext; funext i; rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr E

include hL hx in
/-- The reference layer is the full homogeneous monomial layer. -/
theorem chart_profile_distance_by_layer (he : 0 < e) {t : ℕ} (ht : t ≤ n) :
    (∑ d ∈ range n,
      |(finrank F (chartLayer (x := x) L d) : ℤ) -
        (if d < t then (e * Lower.layer m d : ℤ) else 0)|) =
      (chartDefect (n := n) (x := x) L t : ℤ) + (finrank F (chartTail L x t) : ℤ) := by
  rw [← chart_profile_distance L hL hx he ht]
  apply sum_congr rfl
  intro d hd
  have hn := mem_range.mp hd
  have hsize : (jetExponents (Var m) n (d+1)).card =
      (jetExponents (Var m) n d).card + Lower.layer m d := by
    rw [jetExponents_card_resize m (Nat.succ_le_of_lt hn),jetExponents_card_resize m hn.le]
    exact jetExponents_card_difference m d
  have h := congrArg (fun j : ℕ => (j:ℤ)) hsize
  push_cast at h
  simp only [h]
  have heq : (e:ℤ) * (((jetExponents (Var m) n d).card:ℤ) + Lower.layer m d) -
        (e:ℤ) * (jetExponents (Var m) n d).card = e * Lower.layer m d := by ring
  rw [heq]

end HilbertQuarter.Box
