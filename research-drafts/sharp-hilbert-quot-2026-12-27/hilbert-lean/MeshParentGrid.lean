import MeshCore

/-!
# Embedding translated parent cubes in the price grid

The embedding preserves the lattice coordinates that enter the
right-endpoint charge. An injective digit address supplies disjointness
for cubes of a common width.
-/
noncomputable section
namespace HilbertQuarter.Mesh
open MeshCharge

variable {J : Type} {p q N : ℕ}

def translatedParentGrid (L : J → ℕ) (origin : J → Fin (p+q) → ℕ)
    (fit : ∀ j i, origin j i+L j ≤ N)
    (separate : ∀ j k, j ≠ k → ∃ i,
      origin j i+L j ≤ origin k i ∨ origin k i+L k ≤ origin j i) :
    Lattice p q L ↪ Grid p q N where
  toFun k i := ⟨origin k.1 (finSumFinEquiv i)+(k.2 i).val,by
    have hh := (k.2 i).isLt
    have hg := fit k.1 (finSumFinEquiv i)
    omega⟩
  inj' := by
    rintro ⟨j,x⟩ ⟨k,y⟩ h
    have hj : j = k := by
      by_contra hn
      obtain ⟨i,hi⟩ := separate j k hn
      let t : Fin p ⊕ Fin q := finSumFinEquiv.symm i
      have he := congrArg Fin.val (congrFun h t)
      change origin j (finSumFinEquiv t)+(x t).val = origin k (finSumFinEquiv t)+(y t).val at he
      have ht : finSumFinEquiv t = i := Equiv.apply_symm_apply _ _
      rw [ht] at he
      have hx := (x t).isLt
      have hy := (y t).isLt
      rcases hi with hi | hi <;> omega
    subst k
    apply congrArg (Sigma.mk j)
    funext i
    apply Fin.ext
    have he := congrArg Fin.val (congrFun h i)
    change origin j (finSumFinEquiv i)+(x i).val = origin j (finSumFinEquiv i)+(y i).val at he
    omega

theorem translatedParentGrid_coord (L : J → ℕ) (origin : J → Fin (p+q) → ℕ)
    (fit : ∀ j i, origin j i+L j ≤ N)
    (separate : ∀ j k, j ≠ k → ∃ i,
      origin j i+L j ≤ origin k i ∨ origin k i+L k ≤ origin j i)
    (j : J) (x : Fin p ⊕ Fin q → Fin (L j)) (i : Fin p ⊕ Fin q) :
    ((translatedParentGrid L origin fit separate ⟨j,x⟩) i).val =
      origin j (finSumFinEquiv i)+(x i).val := rfl

theorem digit_parent_grid {K L : ℕ} (root : Fin (p+q) → ℕ)
    (address : J ↪ (Fin (p+q) → Fin K)) (fit : ∀ i, root i+K*L ≤ N) :
    ∃ φ : Lattice p q (fun _ : J => L) ↪ Grid p q N,
      ∀ j x i, (φ ⟨j,x⟩ i).val =
        (root (finSumFinEquiv i)+(address j (finSumFinEquiv i)).val*L)+(x i).val := by
  let origin (j : J) (i : Fin (p+q)) := root i + (address j i).val*L
  have hfit (j : J) (i : Fin (p+q)) : origin j i+L ≤ N := by
    have hh := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (address j i).isLt)
    rw [Nat.succ_mul] at hh
    exact (by unfold origin; omega : origin j i+L ≤ root i+K*L).trans (fit i)
  have hsep (j k : J) (h : j ≠ k) : ∃ i, origin j i+L ≤ origin k i ∨ origin k i+L ≤ origin j i := by
    have hne : address j ≠ address k := address.injective.ne h
    obtain ⟨i,hi⟩ : ∃ i, address j i ≠ address k i := by
      by_contra! hh
      exact hne (funext hh)
    rcases lt_or_gt_of_ne hi with hl | hl
    · have hh := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at hh
      exact ⟨i,Or.inl (by unfold origin; omega)⟩
    · have hh := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at hh
      exact ⟨i,Or.inr (by unfold origin; omega)⟩
  exact ⟨translatedParentGrid (fun _ => L) origin hfit hsep,fun _ _ _ => rfl⟩

/-- Split the horizontal coordinates into two nonempty groups, with the
first group at most one coordinate larger. -/
theorem balanced_groups {m : ℕ} (hm : 2 ≤ m) :
    ∃ p q : ℕ, m = p+(q+1) ∧ q+1 ≤ p ∧ p ≤ q+2 := by
  refine ⟨(m+1)/2,m/2-1,?_⟩
  omega

end HilbertQuarter.Mesh
