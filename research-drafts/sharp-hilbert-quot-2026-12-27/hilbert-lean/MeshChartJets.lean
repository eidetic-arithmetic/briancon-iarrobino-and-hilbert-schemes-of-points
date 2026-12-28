import PunctualRead
import MeshJetExtract

/-!
# Jets of the actual normalized punctual chart

The finite box maps onto the normalized matrix representation. Its
degree tail maps onto the intrinsic tail spanned by long words in the
coordinate actions. This identifies the two jet quotients and their
variable actions over the given field.
-/

noncomputable section
open scoped Classical
namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Monomial Jets Plucker Module Matrix
attribute [local instance] varType

variable {F : Type} [Field F] {m e n : ℕ} [NeZero n]
  (L : Frame m e) [Finite (Col L)] (hL : Valid L n) {x : Cell L → F}
  (hx : Normal L n true (ops L x) (generators L x))

abbrev punctualRead := read (ops L x) hx.1 (generators L x) n

def chartTail (x : Cell L → F) (d : ℕ) : Submodule F (Space L F) :=
  Submodule.span F {z | ∃ (j : Fin e) (w : List (Var m)), d ≤ w.length ∧
    applyWord (ops L x) (generators L x j) w = z}

abbrev ChartJet (x : Cell L → F) (d : ℕ) := Space L F ⧸ chartTail L x d

def chartJetAction (x : Cell L → F) (d : ℕ) (i : Var m) : Module.End F (ChartJet L x d) :=
  (chartTail L x d).mapQ _ (ops L x i) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,w,h,rfl⟩
    exact Submodule.subset_span ⟨j,i::w,by simp; omega,rfl⟩)

omit [NeZero n] [Finite (Col L)] in
include hL in
private theorem punctual_finrank : finrank F (Space L F) = n := by
  let _ := colType L hL
  exact (finrank_pi (R := F) (ι := Col L)).trans (col_card L hL)

include hL in
theorem punctualRead_surjective : Function.Surjective (punctualRead L hx) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (ChartPoints.basis L F).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  refine ⟨liftWord (coefficients (ops L x) n) a.val.2 (word a.val.1), ?_⟩
  rw [punctualRead, lift_read (ops L x) hx.1 (generators L x) (punctual_finrank L hL), hx.2.1]

omit [NeZero n] in
include hL in
theorem punctualRead_action (i : Var m) (v : Idx (Var m) e n → F) :
    punctualRead L hx (action F (Var m) e n i v) = ops L x i (punctualRead L hx v) := by
  change punctualRead L hx (nil F (Var m) e n i *ᵥ v) = _
  unfold punctualRead nil
  rw [← coefficients_zero L hL hx]
  exact compatible (ops L x) hx.1 (generators L x) (punctual_finrank L hL) i v

include hL in
private theorem read_axis_word (a : Idx (Var m) e n) :
    ∃ (j : Fin e) (w : List (Var m)), w.length = degree a ∧
      punctualRead L hx (Pi.single a 1) = applyWord (ops L x) (generators L x j) w := by
  induction a using reach with
  | base j => exact ⟨j, [], by simp [degree], generator (ops L x) hx.1 (generators L x) j⟩
  | hs a i h ih =>
    obtain ⟨j,w,he,hy⟩ := ih
    refine ⟨j,i::w,by rw [List.length_cons,he,degree_step],?_⟩
    change punctualRead L hx (Pi.single (up a i h) 1) = _
    rw [← up_move a i h, punctualRead_action L hL hx, hy]
    rfl

private theorem liftWord_tail (j : Fin e) (w : List (Var m)) :
    liftWord (0 : Var m × Fin n → F) j w ∈ tailSpace F (Var m) e n w.length := by
  induction w with
  | nil => exact fun _ _ => Nat.zero_le _
  | cons i w ih =>
    exact raise i ih

include hL in
theorem punctualRead_tail (d : ℕ) :
    (tailSpace F (Var m) e n d).map (punctualRead L hx) = chartTail L x d := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply tail_le
    intro a ha
    obtain ⟨j,w,hl,hw⟩ := read_axis_word L hL hx a
    change punctualRead L hx (Pi.single a 1) ∈ chartTail L x d
    exact Submodule.subset_span ⟨j,w,hl.symm ▸ ha,hw.symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,w,hw,rfl⟩
    refine ⟨liftWord 0 j w, (fun b hb => hw.trans (liftWord_tail j w b hb)), ?_⟩
    rw [← coefficients_zero L hL hx]
    exact lift_read (ops L x) hx.1 (generators L x) (punctual_finrank L hL) j w

def readJet (d : ℕ) : (Idx (Var m) e n → F) →ₗ[F] ChartJet L x d :=
  (chartTail L x d).mkQ.comp (punctualRead L hx)

include hL in
theorem readJet_ker (d : ℕ) : LinearMap.ker (readJet L hx d) =
    kernelAt L hx ⊔ tailSpace F (Var m) e n d := by
  rw [readJet, LinearMap.ker_comp, Submodule.ker_mkQ, ← punctualRead_tail L hL hx d,
    Submodule.comap_map_eq, sup_comm]
  rfl

include hL in
theorem readJet_surjective (d : ℕ) : Function.Surjective (readJet L hx d) :=
  (chartTail L x d).mkQ_surjective.comp (punctualRead_surjective L hL hx)

/-- The canonical box presents the actual jet quotient, rather than a
degeneration of the chart. -/
def chartJetEquiv (d : ℕ) :
    ((Idx (Var m) e n → F) ⧸ (kernelAt L hx ⊔ tailSpace F (Var m) e n d)) ≃ₗ[F] ChartJet L x d :=
  (Submodule.quotEquivOfEq _ _ (readJet_ker L hL hx d).symm).trans
    ((readJet L hx d).quotKerEquivOfSurjective (readJet_surjective L hL hx d))

theorem chartJetEquiv_mk (d : ℕ) (v : Idx (Var m) e n → F) :
    chartJetEquiv L hL hx d ((kernelAt L hx ⊔ tailSpace F (Var m) e n d).mkQ v) =
      (chartTail L x d).mkQ (punctualRead L hx v) := by
  change chartJetEquiv L hL hx d (Submodule.Quotient.mk v) = _
  rw [chartJetEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

include hL in
theorem chartJetRank (d : ℕ) :
    jetRank (kernelAt L hx) d = finrank F (ChartJet L x d) :=
  (chartJetEquiv L hL hx d).finrank_eq

/-- The actual low-degree quotient map on the selected generator positions. -/
def chartPositionJetMap (P : Finset (Fin e)) (d : ℕ) :
    (positionTerms (U := Var m) (n := n) P d → F) →ₗ[F] ChartJet L x d :=
  (readJet L hx d).comp (Band.includeVec _)

theorem chartPositionJetMap_eq (P : Finset (Fin e)) (d : ℕ)
    (v : positionTerms (U := Var m) (n := n) P d → F) :
    chartPositionJetMap L hx P d v =
      chartJetEquiv L hL hx d (positionJetMap (kernelAt L hx) P d v) :=
  (chartJetEquiv_mk L hL hx d (Band.includeVec _ v)).symm

theorem chartJetEquiv_intertwines (hw : Kept (nil F (Var m) e n) (kernelAt L hx))
    (d : ℕ) (i : Var m) (v : (Idx (Var m) e n → F) ⧸ (kernelAt L hx ⊔ tailSpace F (Var m) e n d)) :
    chartJetEquiv L hL hx d (jetAction (kernelAt L hx) hw d i v) =
      chartJetAction L x d i (chartJetEquiv L hL hx d v) := by
  obtain ⟨a,rfl⟩ := (kernelAt L hx ⊔ tailSpace F (Var m) e n d).mkQ_surjective v
  change chartJetEquiv L hL hx d ((kernelAt L hx ⊔ tailSpace F (Var m) e n d).mkQ
      (action F (Var m) e n i a)) = _
  rw [chartJetEquiv_mk, chartJetEquiv_mk, punctualRead_action L hL hx]
  rfl

include hL in
theorem chartPositionJetMap_intertwines (hw : Kept (nil F (Var m) e n) (kernelAt L hx))
    (P : Finset (Fin e)) (d : ℕ) (i : Var m)
    (v : positionTerms (U := Var m) (n := n) P d → F) :
    chartPositionJetMap L hx P d (positionAction P d i v) =
      chartJetAction L x d i (chartPositionJetMap L hx P d v) := by
  rw [chartPositionJetMap_eq L hL hx, positionJetMap_intertwines _ hw,
    chartJetEquiv_intertwines L hL hx hw, ← chartPositionJetMap_eq L hL hx]

include hL in
/-- Extract the free coefficient jets in the original chart field. -/
theorem chart_ground_jet_positions (hw : Kept (nil F (Var m) e n) (kernelAt L hx))
    {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) :
    ∃ P : Finset (Fin e),
      e - jetDefect (kernelAt L hx) t / (jetExponents (Var m) n (t-s+1)).card ≤ P.card ∧
      Function.Injective (chartPositionJetMap L hx P s) ∧
      ∀ i v, chartPositionJetMap L hx P s (positionAction P s i v) =
        chartJetAction L x s i (chartPositionJetMap L hx P s v) := by
  obtain ⟨P,hP,hinj⟩ := ground_jet_positions (Box.order m) _ hw hst htn
  refine ⟨P,hP,?_,chartPositionJetMap_intertwines L hL hx hw P s⟩
  intro a b he
  apply hinj
  apply (chartJetEquiv L hL hx s).injective
  simpa only [← chartPositionJetMap_eq L hL hx] using he

end HilbertQuarter.Box
