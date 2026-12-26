import HilbertMax.Specialization

/-!
# Weight-maximizing monomial bases

Select a basis maximizing the sum of the weights of its monomials.
An elementary exchange proves triangularity. This version of the greedy
argument compares directly to *any* competing basis, a feature used
when changing coordinates by a shear.
-/

noncomputable section
namespace HilbertMax
set_option synthInstance.maxHeartbeats 100000
open Module Finset Submodule

variable {r M : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)} {D : Finset (Exp r)}

def label (I : Ideal (Poly K r)) (a : Exp r) := quo I (mon K a)

def Vanish (I : Ideal (Poly K r)) (M : ℕ) : Prop :=
  ∀ a : Exp r, M ≤ deg a → label I a = 0

theorem Vanish.punctual (h : Vanish I M) : Punctual I := by
  refine ⟨M,fun i => ?_⟩
  rw [← mon_single, ← quo_eq_zero]
  exact h _ (by simp)

theorem Vanish.spans (h : Vanish I M) :
    span K (label I '' (↑(simplex r M) : Set (Exp r))) = ⊤ := by
  apply top_unique
  intro q hq
  clear hq
  obtain ⟨p,rfl⟩ := quo_surjective I q
  induction p using poly_induction with
  | z => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | sm c x hx => rw [map_smul]; exact smul_mem _ c hx
  | m a _ =>
    by_cases ha : deg a < M
    · exact subset_span ⟨a,mem_simplex.mpr ha,rfl⟩
    change label I a ∈ _
    rw [h a (le_of_not_gt ha)]
    exact zero_mem _

theorem exists_frame_of_span
    (hs : span K (label I '' (↑D : Set (Exp r))) = ⊤)
    (hc : D.card = lengthK I) : Nonempty (Frame I D) := by
  let q := fun a : D => label I a
  have he : ⊤ ≤ span K (Set.range q) := by
    rw [show Set.range q = label I '' (↑D : Set (Exp r)) from (Set.image_eq_range _ _).symm,hs]
  have ht : Fintype.card D = finrank K (Poly K r ⧸ I) := (Fintype.card_coe _).trans hc
  let e := basisOfTopLeSpanOfCardEqFinrank q he ht
  refine ⟨e.equivFun,fun i j => ?_⟩
  have hi : quo I (mon K i.val) = e i := by
    rw [show (e : D → _) = q from coe_basisOfTopLeSpanOfCardEqFinrank ..]
    rfl
  rw [hi,Basis.equivFun_self]

theorem exists_frame (h : Vanish I M) : ∃ D : Finset (Exp r), Nonempty (Frame I D) := by
  have h0 : LinearIndepOn K (label I) ∅ := linearIndependent_empty_type
  obtain ⟨b,hb,_,hs,hi⟩ := exists_linearIndepOn_extension h0
    (Set.empty_subset (↑(simplex r M) : Set (Exp r)))
  have hfin := (simplex r M).finite_toSet.subset hb
  have ht : span K (label I '' b) = ⊤ := by
    apply top_unique
    conv_lhs => rw [← h.spans]
    exact span_le.mpr hs
  let F := fun a : b => label I a
  have he : ⊤ ≤ span K (Set.range F) := by
    rw [show Set.range F = label I '' b from (Set.image_eq_range _ _).symm,ht]
  let := hfin.fintype
  have hc := finrank_eq_card_basis (Basis.mk (show LinearIndependent K F from hi) he)
  refine ⟨hfin.toFinset, exists_frame_of_span ?_ ?_⟩
  · simpa using ht
  · simpa [lengthK] using hc.symm

namespace Frame
variable (B : Frame I D)

include B in
theorem label_ne (b : D) : label I b.val ≠ 0 := by
  intro hz
  have he := B.coord_mon b b
  change B.coord (label I b.val) b = _ at he
  rw [hz,map_zero,Pi.zero_apply,ite_eq_left rfl] at he
  exact zero_ne_one he

include B in
theorem subset_simplex (h : Vanish I M) : D ⊆ simplex r M := by
  intro a ha
  exact mem_simplex.mpr (lt_of_not_ge fun ht => B.label_ne ⟨a,ha⟩ (h a ht))

theorem label_expansion (a : Exp r) :
    label I a = ∑ u : D, B.reduction a u • label I u.val := by
  have h := B.reconstruct_quo (label I a)
  rw [synth_apply,map_sum] at h
  simp only [map_smul] at h
  exact h.symm

include B in
theorem exchange (a : Exp r) (ha : a ∉ D) (b : D) (hb : B.reduction a b ≠ 0) :
    Nonempty (Frame I (insert a (D.erase b.val))) := by
  let E := insert a (D.erase b.val)
  let U := span K (label I '' (↑E : Set (Exp r)))
  have hU (u : D) (hu : u ≠ b) : label I u.val ∈ U :=
    subset_span ⟨u.val,mem_insert_of_mem (mem_erase.mpr
      ⟨fun h => hu (Subtype.ext h),u.property⟩),rfl⟩
  have hb' : label I b.val ∈ U := by
    have h : label I a ∈ U := subset_span ⟨a,mem_insert_self _ _,rfl⟩
    rw [B.label_expansion,← add_sum_erase _ _ (mem_univ b)] at h
    have he := U.sum_mem (t := univ.erase b) (f := fun u : D => B.reduction a u • label I u.val)
      (fun u hu => U.smul_mem _ (hU u (mem_erase.mp hu).1))
    exact (U.smul_mem_iff hb).mp ((U.add_mem_iff_left he).mp h)
  have hs : U = ⊤ := by
    apply top_unique
    intro p _
    have hp := B.reconstruct_quo p
    rw [synth_apply,map_sum] at hp
    rw [← hp]
    apply U.sum_mem
    intro u _
    rw [map_smul]
    apply U.smul_mem
    by_cases he : u = b
    · subst u; exact hb'
    exact hU u he
  refine exists_frame_of_span hs ?_
  have hpos : 0 < D.card := card_pos.mpr ⟨b.val,b.property⟩
  rw [B.length_eq,card_insert_of_notMem (fun h => ha (mem_of_mem_erase h)),
    card_erase_of_mem b.property]
  omega

end Frame
end HilbertMax
