import SpecialFiber

/-!
# Normalized coordinates for actual subspaces

A minimal separating set of coordinate functionals is a coordinate
system on the subspace. This includes the empty set for the zero space.
-/
noncomputable section
namespace HilbertQuarter.Plucker
open Matrix

variable {L I J U : Type} [Field L] [Fintype J]

abbrev space (X : Matrix I J L) := LinearMap.range X.mulVecLin

theorem column (X : Matrix I J L) (j : J) : X.col j ∈ space X := by
  classical
  exact ⟨Pi.single j 1,X.mulVec_single_one j⟩

theorem space_le {X : Matrix I J L} {W : Submodule L (I → L)}
    (h : ∀ j, X.col j ∈ W) : space X ≤ W := by
  rintro _ ⟨v,rfl⟩
  have e : X.mulVecLin v = ∑ j, v j • X.col j := by
    funext i
    simp [mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [e]
  exact W.sum_mem fun j _ => W.smul_mem _ (h j)

variable [DecidableEq J] {X : Matrix I J L} {p : J → I}

theorem project (h : rows p X = 1) (c : J → L) : (X *ᵥ c) ∘ p = c := by
  change rows p X *ᵥ c = c
  rw [h,one_mulVec]

theorem expand (h : rows p X = 1) {v : I → L} (hv : v ∈ space X) :
    X *ᵥ (v ∘ p) = v := by
  obtain ⟨c,rfl⟩ := hv
  rw [mulVecLin_apply,project h]

theorem inj (h : rows p X = 1) : Function.Injective X.mulVecLin :=
  Function.LeftInverse.injective (g := fun v => v ∘ p) (project h)

theorem dim (h : rows p X = 1) : Module.finrank L (space X) = Fintype.card J := by
  rw [space,LinearMap.finrank_range_of_inj (inj h),Module.finrank_pi]

omit [Fintype J] [DecidableEq J] in
theorem separates [Fintype I] [DecidableEq I] (W : Submodule L (I → L)) :
    ∃ (s : Finset I) (V : Matrix I s L), rows Subtype.val V = 1 ∧ space V = W := by
  classical
  let P := fun s : Finset I => ∀ v ∈ W, (∀ i ∈ s, v i = 0) → v = 0
  obtain ⟨s,hs⟩ := exists_minimal_of_wellFoundedLT P
    ⟨Finset.univ,fun v _ hv => funext fun i => hv i (Finset.mem_univ _)⟩
  have col (j : s) : ∃ v ∈ W, ∀ i : s, v i = (if i = j then 1 else 0) := by
    have he : ¬ P (s.erase j.val) := fun h => hs.not_lt h (Finset.erase_ssubset j.property)
    unfold P at he
    push Not at he
    obtain ⟨v,hv,h0,hne⟩ := he
    have hj : v j ≠ 0 := by
      intro hj
      apply hne
      apply hs.1 v hv
      intro i hi
      by_cases hij : i = j.val
      · rw [hij,hj]
      · exact h0 i (Finset.mem_erase.mpr ⟨hij,hi⟩)
    refine ⟨(v j)⁻¹ • v,W.smul_mem _ hv,fun i => ?_⟩
    by_cases hi : i = j
    · simpa [hi] using inv_mul_cancel₀ hj
    · have hx : i.val ≠ j.val := fun e => hi (Subtype.ext e)
      simp [hi,h0 i (Finset.mem_erase.mpr ⟨hx,i.property⟩)]
  choose v hv he using col
  let V := Matrix.of fun i j => v j i
  have hp : rows Subtype.val V = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact he j i
  have le : space V ≤ W := space_le hv
  refine ⟨s,V,hp,le.antisymm (fun y hy => ?_)⟩
  let z := V.mulVecLin (y ∘ Subtype.val)
  have hz : z ∈ space V := ⟨_,rfl⟩
  have eq : y - z = 0 := by
    refine hs.1 _ (W.sub_mem hy (le hz)) (fun i hi => ?_)
    exact sub_eq_zero.mpr (congrFun (project hp (y ∘ Subtype.val)) ⟨i,hi⟩).symm
  exact (sub_eq_zero.mp eq).symm ▸ hz

variable [Fintype I]

def Kept (A : U → Matrix I I L) (W : Submodule L (I → L)) :=
  ∀ u v, v ∈ W → A u *ᵥ v ∈ W

omit [DecidableEq J] in
theorem stable_iff {A : U → Matrix I I L} : Stable A X ↔ Kept A (space X) := by
  constructor
  · rintro h u _ ⟨v,rfl⟩
    obtain ⟨B,hB⟩ := h u
    exact ⟨B *ᵥ v,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,hB]⟩
  · intro h u
    have H (j : J) : ∃ c, X *ᵥ c = A u *ᵥ X.col j := h u _ (column X j)
    choose c hc using H
    refine ⟨Matrix.of (fun i j => c j i),?_⟩
    ext i j
    exact congrFun (hc j).symm i

end HilbertQuarter.Plucker
