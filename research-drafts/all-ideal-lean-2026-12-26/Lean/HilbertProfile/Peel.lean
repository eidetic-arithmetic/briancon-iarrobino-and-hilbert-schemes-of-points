import HilbertProfile.Hull

/-!
# Peeling the bottom layer in the last variable

The enlarged staircase can contain no more than one positive-height
point per original point and the enlarged bottom layer. In the other
direction, the bottom layer and the shifted remainder fit disjointly
inside the staircase.
-/

noncomputable section

namespace HilbertMax

open Finset

variable {m : ℕ} {S : Finset (Exp (m+1))}

def flat (a : Exp m) : Exp (m+1) := Fin.append a (0 : Exp 1)

def vertical (m : ℕ) : Exp (m+1) := Pi.single (Fin.natAdd m 0) 1

def bottomLayer (S : Finset (Exp (m+1))) :=
  (S.image (front m 1)).filter fun a => flat a ∈ S

def peelLast (S : Finset (Exp (m+1))) :=
  (S.image (fun x => x - vertical m)).filter fun a => a + vertical m ∈ S

theorem flat_injective : Function.Injective (flat (m := m)) := by
  intro a b h
  have h' := congrArg (front m 1) h
  simpa [flat,front_append] using h'

theorem flat_ne_shift (a : Exp m) (x : Exp (m+1)) : flat a ≠ x + vertical m := by
  intro h
  have he := congrFun h (Fin.natAdd m 0)
  simp [flat,vertical] at he

theorem split_height (x : Exp (m+1)) :
    (∃ a, x = flat a) ∨ (∃ y, x = y + vertical m) := by
  by_cases h : x (Fin.natAdd m 0) = 0
  · left
    have hb : back m 1 x = 0 := by
      ext i
      rw [Subsingleton.elim i 0]
      exact h
    exact ⟨front m 1 x, by simpa [flat,hb] using (append_parts m 1 x).symm⟩
  right
  have he : vertical m ≤ x := by
    intro j
    by_cases hj : j = Fin.natAdd m 0
    · subst j
      simpa [vertical] using (show 1 ≤ x (Fin.natAdd m 0) from Nat.pos_of_ne_zero h)
    simp [vertical,Pi.single_eq_of_ne hj]
  exact ⟨x-vertical m,(tsub_add_cancel_of_le he).symm⟩

theorem mem_bottom {a : Exp m} : a ∈ bottomLayer S ↔ flat a ∈ S :=
  mem_filter.trans (and_iff_right_of_imp
    (fun h => mem_image.mpr ⟨_,h,front_append _ _⟩))

theorem mem_peel {x : Exp (m+1)} : x ∈ peelLast S ↔ x + vertical m ∈ S :=
  mem_filter.trans (and_iff_right_of_imp
    (fun h => mem_image.mpr ⟨_,h,add_tsub_cancel_right _ _⟩))

theorem peel_size (S : Finset (Exp (m+1))) :
    (bottomLayer S).card + (peelLast S).card ≤ S.card := by
  let T := (bottomLayer S).image flat
  let U := (peelLast S).image (· + vertical m)
  have ht : T ⊆ S := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_bottom.mp ha
  have hu : U ⊆ S := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_peel.mp ha
  have hd : Disjoint T U := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,he⟩ := mem_image.mp hy
    exact flat_ne_shift a y he.symm
  have h := card_le_card (union_subset ht hu)
  rwa [card_union_of_disjoint hd,card_image_of_injective _ flat_injective,
    card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at h

theorem enlarged_size (S : Finset (Exp (m+1))) :
    (enlarged S).card ≤ S.card + (enlarged (bottomLayer S)).card := by
  let U := S.image (· + vertical m)
  let T := (enlarged (bottomLayer S)).image flat
  have h : enlarged S ⊆ U ∪ T := by
    intro x hx
    rcases split_height x with ⟨a,rfl⟩|⟨y,rfl⟩
    · apply mem_union.mpr
      right
      refine mem_image.mpr ⟨a,enlarged_mem.mpr ?_,rfl⟩
      rintro b i rfl
      exact mem_bottom.mpr (enlarged_mem.mp hx (flat b) (Fin.castAdd 1 i)
        (append_left_step _ _ _))
    · exact mem_union.mpr (Or.inl (mem_image.mpr
        ⟨y,enlarged_mem.mp hx y (Fin.natAdd m 0) rfl,rfl⟩))
  exact (card_le_card h).trans ((card_union_le U T).trans (Nat.add_le_add card_image_le card_image_le))

theorem bottom_lower (hl : IsLowerSet (↑S : Set (Exp (m+1)))) :
    IsLowerSet (↑(bottomLayer S) : Set (Exp m)) :=
  fun _ _ h ha => mem_bottom.mpr (hl (append_le.mpr ⟨h,le_rfl⟩) (mem_bottom.mp ha))

theorem bottom_stable (hs : Stable S) : Stable (bottomLayer S) := by
  intro a i j hij h
  rw [mem_bottom,flat,append_left_step] at h ⊢
  exact hs _ _ _ (show Fin.castAdd 1 i < Fin.castAdd 1 j from hij) h

theorem peel_lower (hl : IsLowerSet (↑S : Set (Exp (m+1)))) :
    IsLowerSet (↑(peelLast S) : Set (Exp (m+1))) :=
  fun _ _ h ha => mem_peel.mpr (hl (add_le_add_left h _) (mem_peel.mp ha))

theorem peel_stable (hs : Stable S) : Stable (peelLast S) := by
  intro a i j hij h
  rw [mem_peel,add_right_comm] at h ⊢
  exact hs _ _ _ hij h

theorem bottom_peel (hs : Stable S) :
    bottomLayer S ⊆ enlarged (bottomLayer (peelLast S)) := by
  intro a ha
  apply enlarged_mem.mpr
  rintro b i rfl
  rw [mem_bottom,flat,append_left_step] at ha
  rw [mem_bottom,mem_peel]
  exact hs _ _ _ (front_lt_back i 0) ha

end HilbertMax
