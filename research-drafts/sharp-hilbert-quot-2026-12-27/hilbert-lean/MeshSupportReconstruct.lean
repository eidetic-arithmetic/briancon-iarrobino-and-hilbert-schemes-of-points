import MeshSupportCharts
import MeshSupportParameters
import BoxPunctual

/-!
# Reconstructing a global normalized chart from its local charts

The original chart's word basis is computed in the product of the
local charts. Inverting that basis requires no new parameters.
-/

noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.MeshSupport
open Module ChartPoints CoordinateChart MatrixChart Monomial Jets ChartRing Parameters

section Reconstruct

variable {K F S : Type} [Field K] [Field F] [Algebra K F] [Fintype S]
  {m e n : ℕ} {P : Frame m e} [Finite (Col P)] {x : Cell P → F}
  (Q : S → Frame m e) [∀ j, Finite (Col (Q j))]
  {v : S → ℕ} (hQ : ∀ j, Valid (Q j) (v j))
  (y : (j : S) → Cell (Q j) → F) (p : S → Var m → F)

private def uncurry : ((j : S) → Space (Q j) F) ≃ₗ[F] (((j : S) × Col (Q j)) → F) where
  toFun x' j := x' j.1 j.2
  invFun x' j c := x' ⟨j,c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hQ in
theorem reconstruct_entries {b : Bool} (hx : Normal P n b (ops P x) (generators P x))
    (g : Space P F ≃ₗ[F] ((j : S) → Space (Q j) F))
    (hT : ∀ i a j, g (ops P x i a) j =
      ops (Q j) (y j) i (g a j) + p j i • g a j)
    (hgen : ∀ k j, g (generators P x k) j = generators (Q j) (y j) k)
    (E : IntermediateField K F) (hy : ∀ j c, y j c ∈ E) (hp : ∀ j i, p j i ∈ E) :
    ∀ c, x c ∈ E := by
  let _ := Fintype.ofFinite (Col P)
  let _ : ∀ j, Fintype (Col (Q j)) := fun j => Fintype.ofFinite _
  let g' := g.trans (uncurry (F := F) Q)
  have hgen' (k : Fin e) (j : S) (c : Col (Q j)) : g (generators P x k) j c ∈ E := by
    rw [hgen]
    exact hy j (.inl k,c)
  have hstep (i : Var m) {a : Space P F} (ha : ∀ j c, g a j c ∈ E) (j : S) (c : Col (Q j)) :
      g (ops P x i a) j c ∈ E := by
    rw [hT]
    exact E.add_mem (Box.map_mem E (hQ j) (y j) (hy j) i _ (ha j) c) (E.mul_mem (hp j i) (ha j c))
  have hw (k : Fin e) (w : List (Var m)) (j : S) (c : Col (Q j)) :
      g (applyWord (ops P x) (generators P x k) w) j c ∈ E := by
    induction w generalizing j with
    | nil => exact hgen' k j c
    | cons i w ih => exact hstep i ih j c
  have hb (a : Col P) (j : S) (c : Col (Q j)) : g (basis P F a) j c ∈ E := by
    rw [← hx.2.1 a]
    exact hw a.val.2 _ j c
  have hinv (a : Space P F) (ha : ∀ j c, g a j c ∈ E) (c : Col P) : a c ∈ E := by
    have h := inverse_entries E g' (fun i j => hb i j.1 j.2) (g' a)
      (fun j => ha j.1 j.2) c
    rwa [LinearEquiv.symm_apply_apply] at h
  rintro ⟨k | ⟨i,a⟩,c⟩
  · exact hinv _ (hgen' k) c
  · have he := hinv _ (hstep i (hb a)) c
    rwa [on_basis] at he

end Reconstruct

section Cost

attribute [local instance] varType
variable {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed F]
  {m e n : ℕ} {L : Frame m e} [Finite (Col L)] (x : Cell L → F)

/-- Record the support coordinates, then count the local punctual charts
over the field they generate. The original chart costs no more than the
sum of these records. -/
theorem chart_support_cost_equiv (hx : Normal L n false (ops L x) (generators L x)) :
    let T := ops L x
    let c : Point T × Var m → F := fun z => z.1.val z.2
    let E := generated K c
    let _ := pointType T hx.1
    ∃ (Q : Point T → Frame m e) (hQ : ∀ j, Valid (Q j) (finrank F (block T j)))
      (y : (j : Point T) → Cell (Q j) → F),
      (∀ j, let _ := colType (Q j) (hQ j)
        Normal (Q j) (finrank F (block T j)) true (ops (Q j) (y j)) (generators (Q j) (y j))) ∧
      (∀ j, let _ := colType (Q j) (hQ j)
        ∃ g : block T j ≃ₗ[F] Space (Q j) F,
        (∀ i a, g (restrictBlock T hx.1 j i a) = ops (Q j) (y j) i (g a) + j.val i • g a) ∧
        ∀ k, g (projected T (generators L x) hx.1 j k) = generators (Q j) (y j) k) ∧
        count K x ≤ count K c + ∑ j, count E (y j) := by
  classical
  let T := ops L x
  let c : Point T × Var m → F := fun z => z.1.val z.2
  let E := generated K c
  let : Fintype (Point T) := pointType T hx.1
  have hg : Generates T (generators L x) := normal_generates hx
  choose Q hQ y gLocal hn hi hj using
    fun (p : Point T) => normalize_block T (generators L x) hx.1 hg p
  refine ⟨Q, hQ, y, hn, fun j => ⟨gLocal j,hi j,hj j⟩, ?_⟩
  let : ∀ j, Finite (Col (Q j)) := fun j => by
    let := colType (Q j) (hQ j)
    infer_instance
  let g := (split T hx.1).trans (LinearEquiv.piCongrRight gLocal)
  have hT (i : Var m) (a : Space L F) (j : Point T) :
      g (T i a) j = ops (Q j) (y j) i (g a j) + j.val i • g a j := by
    change gLocal j (split T hx.1 (T i a) j) = _
    rw [split_intertwines, hi]
    rfl
  have hgen (k : Fin e) (j : Point T) : g (generators L x k) j = generators (Q j) (y j) k :=
    hj j k
  let data (z : (j : Point T) × Cell (Q j)) := y z.1 z.2
  let E' := generated K (Sum.elim c data)
  have hReconstruct :=
    reconstruct_entries Q hQ y (fun j => j.val) hx g hT hgen E'
      (fun j i => merge_right K c data ⟨j,i⟩) (fun j i => merge_left K c data (j,i))
  have hcost := Parameters.rational hReconstruct
  rw [merge] at hcost
  exact hcost.trans (add_le_add le_rfl (count_family (K := E) y))

theorem chart_support_cost (hx : Normal L n false (ops L x) (generators L x)) :
    let T := ops L x
    let c : Point T × Var m → F := fun z => z.1.val z.2
    let E := generated K c
    let _ := pointType T hx.1
    ∃ (Q : Point T → Frame m e) (hQ : ∀ j, Valid (Q j) (finrank F (block T j)))
      (y : (j : Point T) → Cell (Q j) → F),
      (∀ j, let _ := colType (Q j) (hQ j)
        Normal (Q j) (finrank F (block T j)) true (ops (Q j) (y j)) (generators (Q j) (y j))) ∧
        count K x ≤ count K c + ∑ j, count E (y j) := by
  obtain ⟨Q,hQ,y,hy,_,hc⟩ := chart_support_cost_equiv (K := K) x hx
  exact ⟨Q,hQ,y,hy,hc⟩

end Cost

end HilbertQuarter.MeshSupport
