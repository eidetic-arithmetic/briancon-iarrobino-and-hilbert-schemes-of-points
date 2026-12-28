import Companion
import ReadDescent
import ChartPoints

/-!
# From any matrix chart to a rectangular monomial quotient

The chosen chart basis can consist of arbitrarily long monomials.
Lifting its words into the companion box recovers the same coordinates.
-/
noncomputable section
namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Monomial Jets Plucker Module
attribute [local instance] varType
open scoped Classical
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {m e n : ℕ} [NeZero n]

def liftWord (c : Var m × Fin n → F) (j : Fin e) (w : List (Var m)) :
    Idx (Var m) e n → F :=
  applyWord (fun i => (shift e c i).mulVecLin) (Pi.single (j,0) 1) w

theorem word_mem (E : IntermediateField K F) {c : Var m × Fin n → F}
    (hc : ∀ a, c a ∈ E) (j : Fin e) (w : List (Var m)) (a : Idx (Var m) e n) :
    liftWord c j w a ∈ E := by
  induction w generalizing a with
  | nil =>
    simp only [liftWord,applyWord,Pi.single_apply]
    split <;> simp
  | cons i w ih =>
    change (shift e c i).mulVec (liftWord c j w) a ∈ E
    rw [Matrix.mulVec,dotProduct]
    apply Subalgebra.sum_mem E.toSubalgebra
    intro b _
    apply E.mul_mem _ (ih b)
    let c' := fun k => (⟨c k,hc k⟩ : E)
    have h := shift_map (e := e) (algebraMap E F) c' i
    have he : algebraMap E F (shift e c' i a b) = shift e c i a b :=
      congrArg (fun M => M a b) h
    rw [← he]
    exact (shift e c' i a b).property

theorem lift_read {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Var m → Module.End F V) (h : ∀ i j, Commute (T i) (T j))
    (v : Fin e → V) (hd : finrank F V = n) (j : Fin e) (w : List (Var m)) :
    read T h v n (liftWord (coefficients T n) j w) = applyWord T (v j) w := by
  induction w with
  | nil => exact generator T h v j
  | cons i w ih =>
    rw [applyWord]
    change read T h v n (Matrix.mulVec (shift e (coefficients T n) i) (liftWord (coefficients T n) j w)) = _
    rw [compatible T h v hd,ih]

variable (L : Frame m e) [Finite (Col L)] (hv : Valid L n) {x : Cell L → F} {p : Bool}

include hv in
theorem record (K : Type) [Field K] [Algebra K F]
    (hx : Normal L n p (ops L x) (generators L x)) :
    ∃ (c : Var m × Fin n → F) (W : Submodule F (Idx (Var m) e n → F)),
      Kept (shift e c) W ∧ n + finrank F W = Fintype.card (Idx (Var m) e n) ∧
      Parameters.count K x ≤ Parameters.count K c + cost (Parameters.generated K c) W := by
  classical
  let _ := Fintype.ofFinite (Col L)
  let T := ops L x
  let v := generators L x
  have h : ∀ i j, Commute (T i) (T j) := hx.1
  let c := coefficients T n
  let R := read T h v n
  let W := LinearMap.ker R
  have hd : finrank F (Space L F) = n := by
    exact (finrank_pi (R := F) (ι := Col L)).trans (col_card L hv)
  let z : Col L → Idx (Var m) e n → F :=
    fun a => liftWord c a.val.2 (word a.val.1)
  have hz (a : Col L) : R (z a) = Pi.basisFun F (Col L) a :=
    (lift_read T h v hd _ _).trans (hx.2.1 a)
  refine ⟨c,W,?_,?_,?_⟩
  · intro i y hy
    change R y = 0 at hy
    change read T h v n (Matrix.mulVec (shift e (coefficients T n) i) y) = 0
    rw [compatible T h v hd,show read T h v n y = 0 from hy,map_zero]
  · exact (congrArg (· + finrank F W) (col_card L hv).symm).trans (codim R z hz)
  · rw [Plucker.cost,← Parameters.merge]
    let E := Parameters.generated K (Sum.elim c (code W))
    have hc (a) : c a ∈ E := Parameters.merge_left K _ _ a
    have hw : Defined E W := (over_iff E W).mpr (Parameters.merge_right K c (code W))
    have hm (a i) : z a i ∈ E := word_mem E hc _ _ _
    have H (j w b) : applyWord T (v j) w b ∈ E := by
      rw [← lift_read T h v hd]
      exact read_mem E R z hz hw hm _ (word_mem E hc _ _) b
    apply Parameters.rational
    rintro ⟨j|⟨i,a⟩,b⟩
    · exact H j [] b
    · have hr := H a.val.2 (i :: word a.val.1) b
      unfold T v at hr
      rw [applyWord,hx.2.1,ChartPoints.on_basis] at hr
      exact hr

end HilbertQuarter.Box
