import SubspaceCost

/-!
# Choosing a common pivot set by minimization

The predicate P can restrict the subspaces to an orbit, a rank stratum
or a single point. Only a nonempty set and integer weights are needed.
-/
noncomputable section
namespace HilbertQuarter.Echelon
open Matrix Plucker Module
variable {F I J : Type} [Field F] [Fintype J] [DecidableEq J]

def score (a : I → ℕ) (p : J → I) := ∑ j, a (p j)

structure Ordered (a : I → ℕ) (p : J → I) (X : Matrix I J F) : Prop where
  pivot : rows p X = 1
  later (i : I) (j : J) : X i j ≠ 0 → a (p j) ≤ a i

structure Best (P : Submodule F (I → F) → Prop) (a : I → ℕ) (p : J → I)
    (X : Matrix I J F) : Prop where
  chosen : P (space X)
  pivot : rows p X = 1
  least (Y : Matrix I J F) (q : J → I) :
    P (space Y) → minor Y q ≠ 0 → score a p ≤ score a q

variable {P : Submodule F (I → F) → Prop} {a : I → ℕ} {p : J → I} {X : Matrix I J F}

theorem normalize {Y : Matrix I J F} {q : J → I} (h : minor Y q ≠ 0) :
    ∃ Z : Matrix I J F, rows q Z = 1 ∧ space Z = space Y := by
  let A := rows q Y
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr h
  refine ⟨Y * A⁻¹,?_,?_⟩
  · rw [rows_mul]
    exact Matrix.mul_nonsing_inv A hA
  · ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨A⁻¹ *ᵥ x,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨A *ᵥ x,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
        Matrix.mul_assoc,Matrix.nonsing_inv_mul A hA,Matrix.mul_one]⟩

theorem choose [Fintype I] [DecidableEq I] (a : I → ℕ) (h : ∃ W, P W) :
    ∃ (s : Finset I) (p : s → I) (X : Matrix I s F), Best P a p X := by
  obtain ⟨W,hW⟩ := h
  obtain ⟨s,V,hp,hv⟩ := separates W
  let R := fun b : (s → I) × Matrix I s F => P (space b.2) ∧ rows b.1 b.2 = 1
  obtain ⟨⟨p,X⟩,hb,hm⟩ := exists_minimalFor_of_wellFoundedLT R (fun b => score a b.1)
    ⟨(Subtype.val,V),hv.symm ▸ hW,hp⟩
  refine ⟨s,p,X,hb.1,hb.2,?_⟩
  intro Y q hY hq
  obtain ⟨Z,hr,hZ⟩ := normalize hq
  by_contra! hlt
  exact hlt.not_ge (hm (show R (q,Z) from ⟨hZ.symm ▸ hY,hr⟩) hlt.le)

theorem score_lt (j : J) (i : I) (h : a i < a (p j)) :
    score a (Function.update p j i) < score a p := by
  classical
  apply Finset.sum_lt_sum
  · intro k _
    by_cases he : k = j
    · simpa [he] using h.le
    · simp [he]
  · exact ⟨j,Finset.mem_univ _,by simpa using h⟩

theorem Best.ordered (h : Best P a p X) : Ordered a p X := by
  refine ⟨h.pivot,fun i j hij => ?_⟩
  have he : minor X (Function.update p j i) = X i j :=
    congrArg (fun M => M i j) (at_pivot h.pivot).2
  exact le_of_not_gt fun hl => (score_lt j i hl).not_ge
    (h.least X _ h.chosen (by rw [he]; exact hij))

omit [Fintype J] in
theorem Ordered.pivot_entry (h : Ordered a p X) (i j : J) :
    X (p i) j = if i = j then 1 else 0 := by
  change rows p X i j = _
  rw [h.pivot,Matrix.one_apply]

omit [Fintype J] in
theorem Ordered.diag (h : Ordered a p X) (i : J) : X (p i) i = 1 := by
  simp [h.pivot_entry]

omit [Fintype J] in
theorem Ordered.injective (h : Ordered a p X) : Function.Injective p := by
  intro i j he
  by_contra hn
  have hh := h.diag j
  rw [← he,h.pivot_entry,ite_eq_right hn] at hh
  exact zero_ne_one hh

def First (a : I → ℕ) (i : I) (v : I → F) :=
  v i ≠ 0 ∧ ∀ k, v k ≠ 0 → a i ≤ a k

omit [Fintype J] in
theorem Ordered.leads (h : Ordered a p X) (j : J) : First a (p j) (X.col j) :=
  ⟨by change X (p j) j ≠ 0; rw [h.diag]; exact one_ne_zero,fun i => h.later i j⟩

theorem Ordered.is_pivot (h : Ordered a p X) (ha : Function.Injective a)
    {i : I} {v : I → F} (hv : v ∈ space X) (hi : First a i v) : i ∈ Set.range p := by
  have he := congrFun (expand h.pivot hv) i
  rw [mulVec,dotProduct] at he
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.symm ▸ hi.1)
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hj
  exact ⟨j,ha ((h.later i j hx).antisymm (hi.2 (p j) hy))⟩

end HilbertQuarter.Echelon
