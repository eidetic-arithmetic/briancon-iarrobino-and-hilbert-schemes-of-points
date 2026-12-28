import PlaneFlag

/-!
# The cost of refining a given lattice by a flag

The first and last terms are known over the recorded field. Each
nonrepeated step only needs a vector in their quotient.
-/
noncomputable section
namespace HilbertQuarter
open Plucker Module Parameters
variable {I K F : Type} [Field K] [Field F] [Algebra K F] [Fintype I] [DecidableEq I]
   {E : IntermediateField K F} {W V B : Submodule F (I → F)}

namespace Plucker

omit [Fintype I] [DecidableEq I] in
theorem Defined.line {v : I → F} (hv : ∀ i, v i ∈ E) :
    Defined E (Submodule.span F {v}) := by
  intro f y hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  apply Submodule.mem_span_singleton.mpr
  refine ⟨f c,funext fun i => ?_⟩
  change f c * v i = f (c * v i)
  rw [mul_comm c,commute_scalar f (hv i),mul_comm]

omit [Fintype I] [DecidableEq I] in
theorem Defined.enlarge {H : IntermediateField K F} (hv : Defined E V) (h : E ≤ H) :
    Defined H V := by
  intro g
  let _ := IntermediateField.inclusion h |>.toAlgebra
  let _ : IsScalarTower E H F := IsScalarTower.of_algebraMap_eq' rfl
  exact hv (g.restrictScalars E)

theorem vector_cost (hb : Defined E B) (hw : Defined E W) (h : B ≤ W)
    {x : I → F} (hx : x ∈ W) :
    count E (remainder B x) ≤ ↑(finrank F W - finrank F B) := by
  have hd := LinearIndex.rank_null W (remainder B)
  have he : LinearMap.ker (remainder B) = B := by ext; exact remainder_zero
  rw [he,inf_eq_right.mpr h] at hd
  have eq : finrank F W - finrank F B = finrank F (W.map (remainder B)) := by omega
  rw [eq]
  apply Parameters.linear
  intro f
  exact ⟨_,hw f _ hx,(hb.commute_remainder f x).symm⟩

theorem new_line (h : B ≤ V) (hv : V < W) (hd : finrank F W ≤ finrank F V + 1) :
    ∃ x ∈ W, W = V ⊔ Submodule.span F {remainder B x} := by
  have : ¬W ≤ V := hv.not_ge
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp this
  have hs : x - remainder B x ∈ V := h (residual B x)
  have hr : remainder B x ∈ W := (W.sub_mem_iff_right hx).mp (hv.le hs)
  have he : remainder B x ∉ V := fun h => hn ((V.sub_mem_iff_left h).mp hs)
  let L := Submodule.span F {remainder B x}
  have ht : V < V ⊔ L := lt_of_le_of_ne le_sup_left fun eq =>
    he (eq.ge ((show L ≤ V ⊔ L from le_sup_right) (show remainder B x ∈ L from
      Submodule.mem_span_singleton_self _)))
  have hle : V ⊔ L ≤ W := sup_le hv.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hr)
  have := Submodule.finrank_lt_finrank_of_lt ht
  have := Submodule.finrank_mono hle
  exact ⟨x,hx,(Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm⟩

end Plucker

namespace Join
open Invariant ChainCost
variable {X U : End F (I → F)} {C : ℕ → Submodule F (I → F)}

theorem Full.record_steps (K : Type) [Field K] [Algebra K F]
    (hc : Full W X U C) (rx : Rational K X) (s : ℕ) :
    ∃ (J : Type) (x : J → F), count K x ≤ cost K W +
      ↑((finrank F W - finrank F (C 0)) * (finrank F (C s) - finrank F (C 0))) ∧
      Defined (generated K x) W ∧ ∀ t ≤ s, Defined (generated K x) (C t) := by
  induction s with
  | zero =>
    refine ⟨_,code W,by simp [cost],Plucker.over K W,fun t ht => ?_⟩
    rw [Nat.eq_zero_of_le_zero ht,hc.start]
    exact (Plucker.over K W).map X (rx _)
  | succ s ih =>
    obtain ⟨J,x,hx,hw,hy⟩ := ih
    rcases (hc.mono (show s ≤ s+1 from Nat.le_succ s)).eq_or_lt with h | h
    · refine ⟨J,x,by rwa [← h],hw,fun t ht => ?_⟩
      rcases Nat.eq_or_lt_of_le ht with he | he
      · rw [he,← h]
        exact hy _ le_rfl
      · exact hy _ (Nat.le_of_lt_succ he)
    obtain ⟨z,hz,he⟩ := new_line (hc.mono (Nat.zero_le s)) h (hc.step s)
    let y := remainder (C 0) z
    let E := generated K (Sum.elim x y)
    have hl : generated K x ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact merge_left K x y i)
    refine ⟨_,Sum.elim x y,?_,hw.enlarge hl,fun t ht => ?_⟩
    · have hv := vector_cost (hy 0 (Nat.zero_le _)) hw (hc.le 0) (hc.le _ hz)
      have hd : finrank F (C (s+1)) - finrank F (C 0) =
          finrank F (C s) - finrank F (C 0) + 1 := by
        have := Submodule.finrank_lt_finrank_of_lt h
        have := Submodule.finrank_mono (hc.mono (Nat.zero_le s))
        have := hc.step s
        omega
      rw [merge,hd,Nat.mul_add,Nat.mul_one,Nat.cast_add,← add_assoc]
      exact add_le_add hx hv
    · rcases Nat.eq_or_lt_of_le ht with ht | ht
      · rw [ht,he]
        exact ((hy s le_rfl).enlarge hl).sup (Defined.line (merge_right K x y))
      · exact (hy t (Nat.le_of_lt_succ ht)).enlarge hl

theorem Full.budget (K : Type) [Field K] [Algebra K F]
    (hc : Full W X U C) (rx : Rational K X) :
    book K C ≤ cost K W + ↑((finrank F W - finrank F (W.map X))^2) := by
  obtain ⟨s,hs⟩ := hc.last
  obtain ⟨J,x,hx,hw,hy⟩ := hc.record_steps K rx s
  rw [hs,hc.start,← sq] at hx
  apply le_trans _ hx
  apply ChainCost.record
  intro t
  rcases le_total t s with ht | ht
  · exact hy t ht
  · have he : C t = W := (hc.le t).antisymm (hs.ge.trans (hc.mono ht))
    exact he.symm ▸ hw

end Join
end HilbertQuarter
