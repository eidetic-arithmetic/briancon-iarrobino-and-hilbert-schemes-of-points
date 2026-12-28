import MeshTrim

/-!
# Combining a joint collection with rectangular pieces
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Branch
open scoped Classical
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
  {a : J → ℕ} {b : L → ℕ}
  (α : Keys a → Slope) (β : Keys b → Slope)
  (sα : Keys a → Bool) (sβ : Keys b → Bool)

def mergeSlope : Keys (Sum.elim a b) → Slope
  | ⟨.inl j,k⟩ => α ⟨j,k⟩
  | ⟨.inr j,k⟩ => β ⟨j,k⟩

def mergeSide : Keys (Sum.elim a b) → Bool
  | ⟨.inl j,k⟩ => sα ⟨j,k⟩
  | ⟨.inr j,k⟩ => sβ ⟨j,k⟩

def which : Keys (Sum.elim a b) → Option L
  | ⟨.inl _,_⟩ => none
  | ⟨.inr j,_⟩ => some j

def leftKeys : Keys a ≃
    (univ.filter (fun i : Keys (Sum.elim a b) => which i = none) : Finset _) :=
  { toFun := fun ⟨j,i⟩ => ⟨⟨.inl j,i⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    invFun := fun ⟨⟨j,i⟩,hi⟩ => by
      cases j with
      | inl j => exact ⟨j,i⟩
      | inr j => exact (Option.some_ne_none _ (mem_filter.mp hi).2).elim
    left_inv := by rintro ⟨i,j⟩; rfl
    right_inv := by
      rintro ⟨⟨i,j⟩,hj⟩
      cases i with
      | inl i => rfl
      | inr i => exact (Option.some_ne_none _ (mem_filter.mp hj).2).elim }

def rightKeys (l : L) : Fin (b l) ≃
    (univ.filter (fun i : Keys (Sum.elim a b) => which i = some l) : Finset _) :=
  { toFun := fun k => ⟨⟨.inr l,k⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    invFun := fun ⟨⟨j,i⟩,hi⟩ => by
      cases j with
      | inl j => exact ((Option.some_ne_none _ (mem_filter.mp hi).2.symm).elim)
      | inr j => exact Fin.cast (congrArg b (Option.some.inj (mem_filter.mp hi).2)) i
    left_inv := by intro i; rfl
    right_inv := by
      rintro ⟨⟨j,i⟩,hi⟩
      cases j with
      | inl j => exact ((Option.some_ne_none _ (mem_filter.mp hi).2.symm).elim)
      | inr j =>
        have he : j = l := Option.some.inj (mem_filter.mp hi).2
        subst j
        rfl }

theorem merge_mass :
    mass (mergeSlope α β) (mergeSide sα sβ) univ ≤
      mass α sα univ + ∑ l, mass (fun i : Fin (b l) => β ⟨l,i⟩) (fun i => sβ ⟨l,i⟩) univ := by
  refine (triangle _ _ univ which).trans_eq ?_
  rw [Fintype.sum_option]
  rw [mass_reindex _ _ _ (leftKeys (a := a) (b := b)) α sα (fun ⟨_,_⟩ => rfl) (fun ⟨_,_⟩ => rfl)]
  congr 1
  exact sum_congr rfl fun l _ => mass_reindex _ _ _ (rightKeys (a := a) l) _ _ (fun _ => rfl) (fun _ => rfl)

end HilbertQuarter.Mesh
