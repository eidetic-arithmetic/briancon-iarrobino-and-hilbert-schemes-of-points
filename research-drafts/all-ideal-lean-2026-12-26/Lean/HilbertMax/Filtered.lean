import HilbertMax.Base

/-!
# A filtered comparison of solution spaces

An element of a solution space has a finite family of linear components.
If its highest nonzero component always belongs to a fixed subspace and
different components can be separated by projections, that subspace
has dimension at least the dimension of the solution space. No parameter
or assumption on the cardinality of the field is needed.
-/

noncomputable section
namespace HilbertMax

open Module Finset

variable {K V M : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [FiniteDimensional K V]

theorem filtered_le (S : Finset ℤ) (F : ℤ → V →ₗ[K] M) (P : ℤ → M →ₗ[K] M)
    (W : Submodule K M) [FiniteDimensional K W]
    (hj : ∀ x, (∀ i ∈ S, F i x = 0) → x = 0)
    (hp : ∀ i j x, P i (F j x) = if i = j then F j x else 0)
    (ht : ∀ x i, i ∈ S → (∀ j ∈ S, i < j → F j x = 0) → F i x ∈ W) :
    finrank K V ≤ finrank K W := by
  induction S using Finset.induction_on_max generalizing V W with
  | empty =>
    have : Subsingleton V := ⟨fun x y => (hj x (by simp)).trans (hj y (by simp)).symm⟩
    rw [finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  | @insert t S hmax ih =>
    let G := (P t).comp W.subtype
    have hr : LinearMap.range (F t) ≤ LinearMap.range G := by
      rintro _ ⟨x,rfl⟩
      have h : F t x ∈ W := ht x t (mem_insert_self _ _) (by
        intro j hj hj'
        rcases mem_insert.mp hj with rfl|hj
        · exact (lt_irrefl _ hj').elim
        exact (not_lt.mpr (hmax j hj).le hj').elim)
      exact ⟨⟨_,h⟩, (hp t t x).trans (by simp)⟩
    let W' := W ⊓ LinearMap.ker (P t)
    have hW : finrank K W' = finrank K G.ker := by
      let e : W' ≃ₗ[K] G.ker :=
        { toFun := fun x => ⟨⟨x,x.property.1⟩,x.property.2⟩
          invFun := fun y => ⟨y.val,y.val.property,y.property⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hf : FiniteDimensional K W' := Submodule.finiteDimensional_of_le (show W' ≤ W from inf_le_left)
    have hk : finrank K (F t).ker ≤ finrank K W' := by
      apply ih (fun i => (F i).comp (F t).ker.subtype) W'
      · intro x hx
        apply Subtype.ext
        apply hj x.val
        intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact x.property
        exact hx i hi
      · exact fun i j x => hp i j x
      intro x i hi hh
      refine ⟨ht x i (mem_insert_of_mem hi) ?_, ?_⟩
      · intro j hj hj'
        rcases mem_insert.mp hj with rfl|hj
        · exact x.property
        exact hh j hj hj'
      · change P t (F i x.val) = 0
        rw [hp]
        simp [(hmax i hi).ne']
    have hr' := Submodule.finrank_mono hr
    have hf' := (F t).finrank_range_add_finrank_ker
    have hg := G.finrank_range_add_finrank_ker
    omega

variable {α β : Type*}

/-- Keep just the entries on one weight diagonal. -/
def diagonalPart (w : α → β → ℤ) (i : ℤ) : (α → β → K) →ₗ[K] (α → β → K) where
  toFun A a b := if w a b = i then A a b else 0
  map_add' := by
    intro A B
    funext a b
    by_cases h : w a b = i <;> simp [h]
  map_smul' := by
    intro t A
    funext a b
    by_cases h : w a b = i <;> simp [h]

theorem leading_matrix_bound (A : V →ₗ[K] (α → β → K)) (hi : Function.Injective A)
    (w : α → β → ℤ) (S : Finset ℤ)
    (hs : ∀ x a b, A x a b ≠ 0 → w a b ∈ S)
    (W : Submodule K (α → β → K)) [FiniteDimensional K W]
    (ht : ∀ x i, (∀ a b, i < w a b → A x a b = 0) → diagonalPart w i (A x) ∈ W) :
    finrank K V ≤ finrank K W := by
  apply filtered_le S (fun i => (diagonalPart w i).comp A) (diagonalPart w) W
  · intro x hx
    apply hi
    rw [map_zero]
    funext a b
    by_contra h
    have he := congrFun (congrFun (hx (w a b) (hs x a b h)) a) b
    exact h (by simpa [diagonalPart] using he)
  · intro i j x
    funext a b
    by_cases hh : i = j
    · subst j; by_cases h : w a b = i <;> simp [diagonalPart,h]
    by_cases h : w a b = j <;> simp [diagonalPart,h,hh,Ne.symm hh]
  · intro x i _ hh
    apply ht x i
    intro a b hl
    by_contra h
    have he := congrFun (congrFun (hh (w a b) (hs x a b h) hl) a) b
    exact h (by simpa [diagonalPart] using he)

end HilbertMax
