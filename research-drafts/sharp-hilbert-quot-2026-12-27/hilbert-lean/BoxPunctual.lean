import NilBox
import BoxChart

/-!
# From a quotient of the nilpotent box to a punctual chart

The count of the kernel is bounded by that of the chart entries. In
particular this conclusion holds for a specialized kernel, without
specifying its pivot set in advance.
-/
noncomputable section
namespace HilbertQuarter.Box
open Matrix ChartPoints Monomial ChartRing MatrixChart Module Jets CoordinateChart
open scoped Classical
attribute [local instance] varType

variable {K F : Type} [Field K] [Field F] [Algebra K F] {m e n : ℕ} [NeZero n]
    (W : Submodule F (Idx (Var m) e n → F))
    (hw : Plucker.Kept (nil F (Var m) e n) W)

abbrev Q := (Idx (Var m) e n → F) ⧸ W

def induced (hw : Plucker.Kept (nil F (Var m) e n) W) (i : Var m) : Module.End F (Q W) :=
  W.mapQ W (action F (Var m) e n i) (fun v => hw i v)

def qgen (j : Fin e) := W.mkQ (Pi.single (j,0) 1)

omit [NeZero n] in
theorem induced_apply (i : Var m) (x : Idx (Var m) e n → F) :
    induced W hw i (W.mkQ x) = W.mkQ (action F (Var m) e n i x) := rfl

omit [NeZero n] in
theorem induced_commute (i j : Var m) : Commute (induced W hw i) (induced W hw j) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := W.mkQ_surjective y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,induced_apply,induced_apply,induced_apply,induced_apply]
  exact congrArg W.mkQ (LinearMap.congr_fun (commute i j).eq x)

theorem induced_generates : Generates (induced W hw) (qgen W) := by
  intro M hm hs
  have hr (b : Idx (Var m) e n) : W.mkQ (Pi.single b 1) ∈ M := by
    induction b using reach with
    | base j => exact hm j
    | hs b i h ih =>
      have hy := hs i _ ih
      rwa [induced_apply,move,dite_eq_left h] at hy
  have he : ⊤ ≤ M.comap W.mkQ := by
    rw [← (Pi.basisFun F (Idx (Var m) e n)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    rw [Pi.basisFun_apply]
    exact hr b
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := W.mkQ_surjective y
  exact he (Submodule.mem_top (x := x))

theorem induced_ends : Ends (induced W hw) (qgen W) := by
  refine ⟨Fintype.card (Var m) * n,?_⟩
  intro j w h
  have hq (z : List (Var m)) : applyWord (induced W hw) (qgen W j) z =
      W.mkQ (applyWord (action F (Var m) e n) (Pi.single (j,0) 1) z) := by
    induction z with
    | nil => rfl
    | cons i z ih => rw [applyWord,applyWord,ih,induced_apply]
  rw [hq,endWord j w h,map_zero]

omit [NeZero n] in
theorem map_mem (E : IntermediateField K F) {L : Frame m e} [Finite (Col L)]
    (h : Valid L n) (x : Cell L → F) (hx : ∀ a, x a ∈ E) (i : Var m)
    (v : Space L F) (hv : ∀ j, v j ∈ E) (b : Col L) : ops L x i v b ∈ E := by
  rw [apply_ops L h,← List.sum_toFinset _ h.unique]
  exact E.toSubalgebra.sum_mem fun j _ => E.mul_mem (hv j) (hx (.inr (i,j),b))

theorem recover_map {L : Frame m e} [Finite (Col L)] (h : Valid L n)
    (x : Cell L → F) (g : Q W ≃ₗ[F] Space L F)
    (ht : ∀ i y, g (induced W hw i y) = ops L x i (g y))
    (hg : ∀ j, g (qgen W j) = generators L x j) :
    Plucker.Defined (Parameters.generated K x) W := by
  let E := Parameters.generated K x
  let R := g.toLinearMap.comp W.mkQ
  have hr (b : Idx (Var m) e n) : ∀ a, R (Pi.single b 1) a ∈ E := by
    induction b using reach with
    | base j =>
      intro a
      change g (qgen W j) a ∈ E
      rw [hg]
      exact Parameters.mem K x (.inl j,a)
    | hs b i hi ih =>
      have hy := ht i (W.mkQ (Pi.single b 1))
      rw [induced_apply,move,dite_eq_left hi] at hy
      intro a
      change g _ a ∈ E
      rw [hy]
      exact map_mem E h x (Parameters.mem K x) i _ ih a
  have he : LinearMap.ker R = W := (g.ker_comp W.mkQ).trans W.ker_mkQ
  rw [← he]
  apply Plucker.Defined.ker
  let X := Matrix.of fun a b => R (Pi.single b 1) a
  have hX : R = X.mulVecLin := by
    apply (Pi.basisFun F (Idx (Var m) e n)).ext
    intro b
    rw [Pi.basisFun_apply,mulVecLin_apply,mulVec_single_one]
    rfl
  rw [hX]
  exact Plucker.commute_matrix (X := X) (fun i j => hr j i)

include hw in
theorem punctual (K : Type) [Field K] [Algebra K F]
    (hd : n + finrank F W = Fintype.card (Idx (Var m) e n)) :
    ∃ (L : Frame m e) (h : Valid L n),
      let _ := colType L h
      ∃ x : Cell L → F, Normal L n true (ops L x) (generators L x) ∧
        Plucker.cost K W ≤ Parameters.count K x := by
  have hd' : finrank F (Q W) = n := by
    apply Nat.add_right_cancel (m := finrank F W)
    rw [hd]
    exact W.finrank_quotient_add_finrank.trans (finrank_pi F)
  obtain ⟨L,h,x,g,hx,ht,hg⟩ := CoordinateChart.normalize _ _ true
    (induced_commute W hw) (induced_generates W hw) hd' (fun _ => induced_ends W hw)
  refine ⟨L,h,x,hx,?_⟩
  let _ := colType L h
  exact Plucker.rational_cost (recover_map W hw h x g ht hg)

end HilbertQuarter.Box
