import FlagBudget
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Generic vectors over a sufficiently large extension

The reserve of countably many independent coordinates lets us build a
whole flag over the same field. It is available after a single scalar
extension, which preserves the parameter count of the input point.
-/
noncomputable section
namespace HilbertQuarter
open Module Parameters Plucker
open scoped Cardinal
variable {K F L I : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]

def Plucker.price (K : Type) [Field K] [Algebra K F] [Fintype I] [DecidableEq I]
    (W : Submodule F (I → F)) : ℕ := (cost K W).toNat

theorem Plucker.price_cast (K : Type) [Field K] [Algebra K F] [Fintype I] [DecidableEq I]
    (W : Submodule F (I → F)) : (price K W : Cardinal) = cost K W :=
  Cardinal.cast_toNat_of_lt_aleph0 (cost_finite K W)

namespace Generic

def Ample (K F : Type) [Field K] [Field F] [Algebra K F] := Cardinal.aleph0 ≤ Algebra.trdeg K F

theorem tuple (h : Ample K F) (I : Type) [Finite I] :
    ∃ v : I → F, AlgebraicIndependent K v := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K F
  have he : #I ≤ #s :=
    (Cardinal.lt_aleph0_of_finite I).le.trans (h.trans_eq hs.cardinalMk_eq_trdeg.symm)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp he
  exact ⟨_,hs.1.comp f f.injective⟩

theorem Ample.more (h : Ample K F) {I : Type} [Finite I] (v : I → F) :
    Ample (generated K v) F := by
  by_contra hn
  have hv := Parameters.finite K v
  rw [field_count] at hv
  have he := Cardinal.add_lt_aleph0 hv (not_le.mp hn)
  rw [trdeg_add_eq] at he
  exact h.not_gt he

abbrev Big (L : Type) [Field L] := FractionRing (MvPolynomial ℕ L)

theorem ample (K L : Type) [Field K] [Field L] [Algebra K L] : Ample K (Big L) := by
  let f := IsScalarTower.toAlgHom L (MvPolynomial ℕ L) (Big L)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hh := ((MvPolynomial.algebraicIndependent_X ℕ L).map' hf).restrictScalars
    (algebraMap K L).injective
  exact Cardinal.mk_nat.symm.le.trans hh.cardinalMk_le_trdeg

variable [Fintype I] [DecidableEq I]

theorem vector (h : Ample K F) (W : Submodule F (I → F)) :
    ∃ z ∈ W, ↑(finrank F W) ≤ count K z := by
  obtain ⟨v,hv⟩ := tuple h ↥(pivots W)
  let M := Plucker.basis W
  let z := M.mulVecLin v
  have hp : z ∘ Subtype.val = v := project (pivot_basis W) v
  have hc := Parameters.independent (x := z) Subtype.val (hp.symm ▸ hv)
  have he : finrank F W = Fintype.card ↥(pivots W) := by
    have he := dim (pivot_basis W)
    rwa [space_basis] at he
  exact ⟨z,(space_basis W).le ⟨_,rfl⟩,by rw [he,← Cardinal.mk_fintype]; exact hc⟩

theorem known {E : IntermediateField K F} {W : Submodule F (I → F)}
    (h : Defined E W) : Defined (⊥ : IntermediateField E F) W := by
  apply (over_iff _ _).mpr
  intro i
  exact (⊥ : IntermediateField E F).algebraMap_mem
    (⟨code W i,(over_iff _ _).mp h i⟩ : E)

theorem residual_point (h : Ample K F) {B W : Submodule F (I → F)} (hb : B ≤ W) :
    ∃ v ∈ W, ↑(finrank F W - finrank F B) ≤ count K (remainder B v) := by
  obtain ⟨_,⟨v,hv,rfl⟩,hc⟩ := vector h (W.map (remainder B))
  have he := LinearIndex.rank_null W (remainder B)
  have hk : LinearMap.ker (remainder B) = B := by ext; exact remainder_zero
  rw [hk,inf_eq_right.mpr hb] at he
  exact ⟨v,hv,by rwa [← he,Nat.add_sub_cancel]⟩


theorem line (h : Ample K F) {B W : Submodule F (I → F)}
    (hb : Defined (⊥ : IntermediateField K F) B) (hl : B < W) :
    ∃ C : Submodule F (I → F), B ≤ C ∧ C ≤ W ∧ finrank F C = finrank F B + 1 ∧
      finrank F W - finrank F B ≤ price K C + 1 := by
  obtain ⟨v,hv,hc⟩ := residual_point h hl.le
  have hdim := Submodule.finrank_lt_finrank_of_lt hl
  have hn : v ∉ B := by
    intro hv'
    have he : count K (remainder B v) = 0 := by
      let y := fun x : Empty => (x.elim : F)
      have hi (i : I) : remainder B v i ∈ generated K y := by
        rw [remainder_zero.mpr hv']
        exact (generated K y).zero_mem
      exact le_antisymm (by simpa using (rational hi).trans (Parameters.bound K y)) zero_le
    rw [he] at hc
    have hh : finrank F W - finrank F B ≤ 0 := Nat.cast_le (α := Cardinal.{0}) |>.mp
      (by simpa using hc)
    omega
  let H := Submodule.span F {v}
  let C := B ⊔ H
  have hvC : v ∈ C := (show H ≤ C from le_sup_right) (Submodule.mem_span_singleton_self _)
  have hbc : B < C := lt_of_le_of_ne le_sup_left (fun he => hn (he.ge hvC))
  have hcw : C ≤ W := sup_le hl.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  have he : finrank F C = finrank F B + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq B H
    have h2 : finrank F H = 1 := finrank_span_singleton (fun e => hn (e.symm ▸ B.zero_mem))
    have h3 := Submodule.finrank_lt_finrank_of_lt hbc
    change finrank F C + _ = _ at h1
    omega
  have hm := vector_cost (hb.enlarge bot_le) (Plucker.over K C) hbc.le hvC
  rw [he,Nat.add_sub_cancel_left] at hm
  have hh : count K (remainder B v) ≤ cost K C + (↑(1 : ℕ) : Cardinal) := by
    apply le_trans (b := count K (Sum.elim (code C) (remainder B v)))
    · exact rational (merge_right K _ _)
    rw [merge]
    exact add_le_add le_rfl hm
  refine ⟨C,hbc.le,hcw,he,Nat.cast_le (α := Cardinal.{0}) |>.mp ?_⟩
  rw [Nat.cast_add,price_cast]
  exact hc.trans hh

end Generic
end HilbertQuarter
