import HilbertProfile.Koszul

/-!
# The first colon correction

In the cokernel of the two-variable relation a matrix entry reduces
to one with target exponent zero, or vanishes. A monomial outside the
target staircase then kills the bottom triangle of possible entries.
-/

noncomputable section

namespace HilbertMax

open Module Finset LinearMap

variable {K : Type*} [Field K] {U V : Plane}

abbrev residual (K : Type*) [Field K] (U : Plane) (hV : IsLowerSet (↑V : Set (Exp 2))) :=
  (koszul K U hV).range.mkQ

theorem residual_diff (hV : IsLowerSet (↑V : Set (Exp 2))) (i : Fin 2) (f : Block K U V) :
    residual K U hV (blockDiff U hV (Pi.single i 1) f) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  fin_cases i
  · exact ⟨(0,-f), by simp [koszul]⟩
  · exact ⟨(f,0), by simp [koszul]⟩

theorem residual_entry (K : Type*) [Field K] (hU : IsLowerSet (↑U : Set (Exp 2)))
    (hV : IsLowerSet (↑V : Set (Exp 2))) {a : Exp 2} (ha : a ∈ U) (b : Exp 2) :
    residual K U hV (entry K U V a b) =
      if b ≤ a then residual K U hV (entry K U V (a-b) 0) else 0 := by
  induction b using profile_exp_induction generalizing a with
  | h0 =>
    have h : (0 : Exp 2) ≤ a := bot_le
    simp [h]
  | hs b i ih =>
    let d : Exp 2 := Pi.single i 1
    have h := residual_diff hV i (entry K U V a b)
    rw [entry_diff K hV ha, map_sub, sub_eq_zero] at h
    rw [← h]
    change residual K U hV (if d ≤ a then _ else _) = if b+d ≤ a then _ else _
    by_cases hd : d ≤ a
    · rw [ite_eq_left hd, ih (hU tsub_le_self ha)]
      simp only [show Pi.single (M := fun _ : Fin 2 => ℕ) i 1 = d from rfl,
        le_tsub_iff_right hd, tsub_tsub, add_comm d b]
    have hn : ¬ b+d ≤ a := fun h' => hd (le_add_self.trans h')
    rw [ite_eq_right hd,map_zero,ite_eq_right hn]

theorem residual_vanish (K : Type*) [Field K] (hU : IsLowerSet (↑U : Set (Exp 2)))
    (hV : IsLowerSet (↑V : Set (Exp 2))) {a b : Exp 2} (ha : a+b ∈ U)
    (hb : b ∉ V) : residual K U hV (entry K U V a 0) = 0 := by
  have h := residual_entry K hU hV ha b
  rw [entry_outside K _ _ hb, map_zero, ite_eq_left le_add_self, add_tsub_cancel_right] at h
  exact h.symm

theorem block_sum (f : Block K U V) :
    ∑ a : U, ∑ b : V, f a b • entry K U V a.val b.val = f := by
  ext u v
  simp only [Finset.sum_apply, Pi.smul_apply, entry]
  rw [Finset.sum_eq_single_of_mem u (mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem v (mem_univ _)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
  · intro a _ ha; simp [Ne.symm ha]

theorem residual_bound (K : Type*) [Field K] (hU : IsLowerSet (↑U : Set (Exp 2)))
    (hV : IsLowerSet (↑V : Set (Exp 2))) (C : Plane) (hc : C ⊆ U)
    {d : Exp 2} (hd : d ∉ V) (hk : ∀ a ∈ C, a+d ∈ U) :
    finrank K (Block K U V ⧸ (koszul K U hV).range) + C.card ≤ U.card := by
  let q := residual K U hV
  let g := fun a : (↑(U \ C) : Set (Exp 2)) => q (entry K U V a.val 0)
  let W := Submodule.span K (Set.range g)
  have hw {a : Exp 2} (ha : a ∈ U) (b : Exp 2) : q (entry K U V a b) ∈ W := by
    rw [show q (entry K U V a b) = _ from residual_entry K hU hV ha b]
    split
    · by_cases h : a-b ∈ C
      · rw [residual_vanish K hU hV (hk _ h) hd]
        exact W.zero_mem
      exact Submodule.subset_span ⟨⟨a-b, mem_sdiff.mpr ⟨hU tsub_le_self ha,h⟩⟩,rfl⟩
    exact W.zero_mem
  have he : W = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨f,rfl⟩ := (koszul K U hV).range.mkQ_surjective x
    rw [← block_sum f,map_sum]
    apply W.sum_mem
    intro a _
    rw [map_sum]
    apply W.sum_mem
    intro b _
    rw [map_smul]
    exact W.smul_mem _ (hw a.property _)
  have h : finrank K W ≤ Fintype.card (↑(U \ C) : Set (Exp 2)) :=
    finrank_range_le_card g
  rw [he,finrank_top] at h
  have h' : Fintype.card (↑(U \ C) : Set (Exp 2)) = (U \ C).card := Fintype.card_coe _
  rw [h',card_sdiff_of_subset hc] at h
  have := card_le_card hc
  omega

end HilbertMax
