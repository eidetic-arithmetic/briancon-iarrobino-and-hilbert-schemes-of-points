import HilbertProfile.Coordinates
import HilbertProfile.Corrections

/-!
# Two-variable slices and their levels
-/

noncomputable section

namespace HilbertMax

open Finset

variable {m : ℕ} {D : Finset (Exp (m+2))}

def planeSlice (D : Finset (Exp (m+2))) (a : Exp m) : Plane :=
  (D.filter fun x => front m 2 x = a).image (back m 2)

def baseSet (D : Finset (Exp (m+2))) : Finset (Exp m) := D.image (front m 2)

def level (D : Finset (Exp (m+2))) (t : ℕ) : Finset (Exp m) :=
  (baseSet D).filter (fun a => t ≤ planeOrder (planeSlice D a))

theorem mem_planeSlice {a : Exp m} {b : Exp 2} :
    b ∈ planeSlice D a ↔ Fin.append a b ∈ D := by
  rw [planeSlice,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [← (mem_filter.mp hx).2, append_parts]
    exact (mem_filter.mp hx).1
  intro h
  exact ⟨_,mem_filter.mpr ⟨h,front_append _ _⟩,back_append _ _⟩

theorem planeSlice_lower (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (a : Exp m) :
    IsLowerSet (↑(planeSlice D a) : Set (Exp 2)) := by
  intro _ _ h hb
  exact mem_planeSlice.mpr (hl (append_le.mpr ⟨le_rfl,h⟩) (mem_planeSlice.mp hb))

theorem mem_baseSet {a : Exp m} : a ∈ baseSet D ↔ (planeSlice D a).Nonempty := by
  rw [baseSet,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨back m 2 x,mem_planeSlice.mpr (by rwa [append_parts])⟩
  rintro ⟨b,hb⟩
  exact ⟨_,mem_planeSlice.mp hb,front_append _ _⟩

theorem slice_card_sum : ∑ a ∈ baseSet D, (planeSlice D a).card = D.card := by
  have he (a) : (planeSlice D a).card = (D.filter fun x => front m 2 x = a).card := by
    apply card_image_of_injOn
    intro x hx y hy h
    have h' := ((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm
    exact (append_parts m 2 x).symm.trans ((congrArg₂ Fin.append h' h).trans (append_parts m 2 y))
  rw [card_eq_sum_card_fiberwise (s := D) (t := baseSet D) (f := front m 2)
    (fun x hx => mem_image_of_mem _ hx)]
  exact sum_congr rfl (fun _ _ => he _)

theorem order_subset {U V : Plane} (h : U ⊆ V) : planeOrder U ≤ planeOrder V := by
  obtain ⟨a,ha,he⟩ := planeOrder_witness V
  rw [← he]
  exact planeOrder_le (fun hx => ha (h hx))

theorem order_antitone (hl : IsLowerSet (↑D : Set (Exp (m+2)))) :
    Antitone fun a => planeOrder (planeSlice D a) := by
  intro a b hab
  exact order_subset (fun _ h => mem_planeSlice.mpr
    (hl (append_le.mpr ⟨hab,le_rfl⟩) (mem_planeSlice.mp h)))

theorem order_pos_iff (hl : IsLowerSet (↑D : Set (Exp (m+2)))) {a : Exp m} :
    0 < planeOrder (planeSlice D a) ↔ a ∈ baseSet D := by
  rw [mem_baseSet]
  constructor
  · intro h
    exact ⟨0,planeOrder_mem (by simpa)⟩
  rintro ⟨b,hb⟩
  obtain ⟨d,hd,he⟩ := planeOrder_witness (planeSlice D a)
  by_contra! h
  apply hd
  apply planeSlice_lower hl a _ hb
  exact fun i => (le_deg d i).trans (by omega)

theorem mem_level {t : ℕ} (ht : 1 ≤ t) {a : Exp m} :
    a ∈ level D t ↔ t ≤ planeOrder (planeSlice D a) := by
  rw [level,mem_filter]
  exact and_iff_right_of_imp (fun h => mem_baseSet.mpr
    ⟨0,planeOrder_mem (by rw [deg_zero]; omega)⟩)

theorem level_one (hl : IsLowerSet (↑D : Set (Exp (m+2)))) : level D 1 = baseSet D := by
  ext a
  exact (mem_level le_rfl).trans (order_pos_iff hl)

theorem level_lower (hl : IsLowerSet (↑D : Set (Exp (m+2)))) {t : ℕ} (ht : 1 ≤ t) :
    IsLowerSet (↑(level D t) : Set (Exp m)) := by
  intro _ _ h ha
  exact (mem_level ht).mpr (((mem_level ht).mp ha).trans (order_antitone hl h))

theorem level_stable (hs : Stable D) {t : ℕ} (ht : 1 ≤ t) : Stable (level D t) := by
  intro a i j hij h
  rw [mem_level ht] at h ⊢
  apply h.trans
  apply order_subset
  intro x hx
  rw [mem_planeSlice,append_left_step] at hx ⊢
  exact hs _ _ _ (show Fin.castAdd 2 i < Fin.castAdd 2 j from hij) hx

theorem level_step (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (hs : Stable D)
    {t : ℕ} (ht : 1 ≤ t) {a : Exp m} {i : Fin m} (h : a + Pi.single i 1 ∈ level D t) :
    a ∈ level D (t+1) := by
  rw [mem_level ht] at h
  rw [mem_level (by omega : 1 ≤ t+1)]
  obtain ⟨d,hd,he⟩ := planeOrder_witness (planeSlice D a)
  have hp := h.trans (order_antitone hl (show a ≤ a + Pi.single i 1 from le_self_add))
  change t ≤ planeOrder (planeSlice D a) at hp
  have hn : d ≠ 0 := by
    intro he'
    rw [he',deg_zero] at he
    omega
  obtain ⟨b,j,rfl⟩ := peel_exp d hn
  have hx : b ∉ planeSlice D (a + Pi.single i 1) := fun hx =>
    hd (mem_planeSlice.mpr (stable_step hs j (mem_planeSlice.mp hx)))
  rw [deg_add,deg_single] at he
  have := planeOrder_le hx
  omega

end HilbertMax
