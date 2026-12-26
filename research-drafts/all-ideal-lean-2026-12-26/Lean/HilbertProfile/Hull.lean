import HilbertProfile.Slices

/-!
# Predecessor tests and the exterior boundary

For a lower set S, enlargement by its exterior boundary is exactly the
set of points whose immediate predecessors all belong to S. The order
of the zero predecessor ideal is capped at N, above every slice order.
-/

noncomputable section

namespace HilbertMax

open Finset
open scoped Classical

variable {m : ℕ} {D : Finset (Exp (m+2))}

def enlarged (S : Finset (Exp m)) : Finset (Exp m) :=
  (insert 0 ((S ×ˢ (univ : Finset (Fin m))).image (fun p => p.1 + Pi.single p.2 1))).filter
    fun a => ∀ (x : Exp m) (i : Fin m), a = x + Pi.single i 1 → x ∈ S

theorem enlarged_mem {S : Finset (Exp m)} {a : Exp m} :
    a ∈ enlarged S ↔ ∀ (x : Exp m) (i : Fin m), a = x + Pi.single i 1 → x ∈ S := by
  rw [enlarged,mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  by_cases ha : a = 0
  · exact mem_insert.mpr (Or.inl ha)
  obtain ⟨x,i,hx⟩ := peel_exp a ha
  exact mem_insert.mpr (Or.inr (mem_image.mpr
    ⟨(x,i),mem_product.mpr ⟨h _ _ hx,mem_univ _⟩,hx.symm⟩))

theorem enlarged_mono {S T : Finset (Exp m)} (h : S ⊆ T) : enlarged S ⊆ enlarged T :=
  fun _ ha => enlarged_mem.mpr fun x i he => h (enlarged_mem.mp ha x i he)

theorem subset_enlarged {S : Finset (Exp m)} (h : IsLowerSet (↑S : Set (Exp m))) :
    S ⊆ enlarged S := by
  intro a ha
  apply enlarged_mem.mpr
  rintro x i rfl
  exact h le_self_add ha

theorem base_enlarged (hl : IsLowerSet (↑D : Set (Exp (m+2)))) :
    baseSet D ⊆ enlarged (baseSet D) := by
  rw [← level_one hl]
  exact subset_enlarged (level_lower hl le_rfl)

theorem level_enlarged (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (hs : Stable D)
    {t : ℕ} (ht : 1 ≤ t) : level D t ⊆ enlarged (level D (t+1)) := by
  intro a ha
  apply enlarged_mem.mpr
  rintro x i rfl
  exact level_step hl hs ht ha

def prior (D : Finset (Exp (m+2))) (a : Exp m) : Set (Exp 2) :=
  {g | ∃ (x : Exp m) (i : Fin m), a = x + Pi.single i 1 ∧ g ∉ planeSlice D x}

theorem prior_outside (hl : IsLowerSet (↑D : Set (Exp (m+2)))) {a : Exp m} {g : Exp 2}
    (hg : g ∈ prior D a) : g ∉ planeSlice D a := by
  obtain ⟨x,i,rfl,hg⟩ := hg
  exact fun h => hg (mem_planeSlice.mpr
    (hl (append_le.mpr ⟨le_self_add,le_rfl⟩) (mem_planeSlice.mp h)))

private theorem prior_exists (D : Finset (Exp (m+2))) (N : ℕ) (a : Exp m) :
    ∃ n, n = N ∨ ∃ g ∈ prior D a, deg g = n := ⟨N,Or.inl rfl⟩

def priorOrder (D : Finset (Exp (m+2))) (N : ℕ) (a : Exp m) :=
  Nat.find (prior_exists D N a)

theorem prior_witness (hl : IsLowerSet (↑D : Set (Exp (m+2)))) {N : ℕ} {a : Exp m}
    (h : priorOrder D N a < N) :
    ∃ g ∈ prior D a, g ∉ planeSlice D a ∧ deg g = priorOrder D N a := by
  obtain h'|⟨g,hg,he⟩ := Nat.find_spec (prior_exists D N a)
  · exact (h.ne h').elim
  exact ⟨g,hg,prior_outside hl hg,he⟩

theorem prior_level {N t : ℕ} (ht : 1 ≤ t) (hn : t ≤ N) {a : Exp m} :
    t ≤ priorOrder D N a ↔ a ∈ enlarged (level D t) := by
  rw [enlarged_mem]
  constructor
  · intro h x i he
    rw [mem_level ht]
    obtain ⟨d,hd,hdeg⟩ := planeOrder_witness (planeSlice D x)
    rw [← hdeg]
    exact h.trans (Nat.find_min' (prior_exists D N a)
      (Or.inr ⟨d,⟨x,i,he,hd⟩,rfl⟩))
  · intro h
    obtain h'|⟨g,⟨x,i,he,hg⟩,hd⟩ := Nat.find_spec (prior_exists D N a)
    · exact hn.trans_eq h'.symm
    exact (((mem_level ht).mp (h x i he)).trans (planeOrder_le hg)).trans_eq hd

theorem level_support (D : Finset (Exp (m+2))) (t : ℕ) : level D t ⊆ baseSet D :=
  filter_subset _ _

theorem order_le_sup (D : Finset (Exp (m+2))) (a : Exp m) :
    planeOrder (planeSlice D a) ≤ (baseSet D).sup fun x => planeOrder (planeSlice D x) := by
  by_cases ha : a ∈ baseSet D
  · exact le_sup (f := fun x => planeOrder (planeSlice D x)) ha
  exact (planeOrder_le (a := 0) (fun h => ha (mem_baseSet.mpr ⟨0,h⟩))).trans (by simp)

end HilbertMax
