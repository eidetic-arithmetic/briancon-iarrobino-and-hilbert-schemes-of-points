import ClosedMinors

/-!
# Recovering a normalized invariant subspace from a nonzero cone point
-/
noncomputable section
namespace HilbertQuarter
open Parameters Matrix

variable (K : Type) [Field K] {L I J U : Type} [Field L] [Algebra K L]

theorem Parameters.nonzero {w : I → L} (h : 1 ≤ count K w) : ∃ i, w i ≠ 0 := by
  by_contra! he
  let y : Empty → L := fun j => j.elim
  have hh : count K w ≤ count K y := rational (by
    intro i
    rw [he]
    exact (generated K y).zero_mem)
  have hf := h.trans (hh.trans (bound K y))
  simp at hf

namespace Plucker
variable [Fintype J] [DecidableEq J]

theorem minor_mem (E : IntermediateField K L) {X : Matrix I J L}
    (h : ∀ i j, X i j ∈ E) (p : J → I) : minor X p ∈ E := by
  let Y := Matrix.of (fun i j => (⟨X i j,h i j⟩ : E))
  have eq : algebraMap E L (minor Y p) = minor X p :=
    minor_map (algebraMap E L) Y p
  rw [← eq]
  exact (minor Y p).property

theorem minor_count {X : Matrix I J L} {p : J → I} (hp : rows p X = 1) :
    count K (minor X) = count K (entries X) := by
  apply recover
  · exact minor_mem K _ fun i j => mem K (entries X) (i,j)
  · rintro ⟨i,j⟩
    change X i j ∈ _
    have hm : frame (minor X) p i j ∈ generated K (minor X) :=
      mem K (minor X) (Function.update p j i)
    rwa [(at_pivot hp).2] at hm

variable [Fintype I] {A : U → Matrix I I L} {w : (J → I) → L}

theorem normalize (h : Valid A w) (p : J → I) (hp : w p ≠ 0) :
    ∃ X : Matrix I J L, rows p X = 1 ∧ Stable A X ∧
      (∀ q, w q = w p * minor X q) := by
  let X := (w p)⁻¹ • frame w p
  have e : frame w p = w p • X := (smul_inv_smul₀ hp _).symm
  refine ⟨X,?_,?_,?_⟩
  · unfold X
    rw [rows_smul,h.pivot,inv_smul_smul₀ hp]
  · intro u
    have he := h.inv p u
    rw [e,Matrix.mul_smul,rows_smul,Matrix.smul_mul,Matrix.mul_smul X (w p)] at he
    refine ⟨rows p (A u * X),?_⟩
    exact (smul_right_injective _ hp) ((smul_right_injective _ hp) he)
  · intro q
    have he := h.prop p q
    rw [e,minor,rows_smul,det_smul,mul_left_comm] at he
    exact mul_left_cancel₀ (pow_ne_zero _ hp) he.symm

theorem rank_recovery (h : Valid A w) (hw : 1 ≤ count K w) :
    ∃ (p : J → I) (X : Matrix I J L), rows p X = 1 ∧ Stable A X ∧
      count K w ≤ count K (entries X) + 1 := by
  obtain ⟨p,hp⟩ := Parameters.nonzero K hw
  obtain ⟨X,hX,hA,eq⟩ := normalize h p hp
  refine ⟨p,X,hX,hA,?_⟩
  let z := fun _ : Unit => w p
  let y := Sum.elim (minor X) z
  have le : count K w ≤ count K y := rational (by
    intro q
    rw [eq q]
    exact (generated K y).mul_mem (merge_right K (minor X) z ())
      (merge_left K (minor X) z q))
  refine le.trans ((merge_le K _ _).trans ?_)
  rw [minor_count K hX]
  exact add_le_add le_rfl (by simpa using bound K z)

end Plucker
end HilbertQuarter
