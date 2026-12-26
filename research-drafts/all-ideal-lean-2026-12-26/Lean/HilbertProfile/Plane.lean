import HilbertMax.Simplex

/-!
# Monomial translation in a two-variable slice

We use the coordinate space indexed by the slice itself. Multiplication
is translation followed by truncation. On unrestricted source rows the
two first differences commute.
-/

noncomputable section

namespace HilbertMax

open Module Finset

variable {r : ℕ}

theorem peel_exp (a : Exp r) (ha : a ≠ 0) :
    ∃ (b : Exp r) (i : Fin r), a = b + Pi.single i 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have h : Pi.single (M := fun _ : Fin r => ℕ) i 1 ≤ a := by
    intro j
    by_cases hj : j = i
    · subst j
      simp
      exact Nat.pos_of_ne_zero hi
    simp [Pi.single_eq_of_ne hj]
  obtain ⟨b,hb⟩ := exists_add_of_le h
  exact ⟨b,i,hb.trans (add_comm _ _)⟩

theorem profile_exp_induction {P : Exp r → Prop} (h0 : P 0)
    (hs : ∀ (a : Exp r) (i : Fin r), P a → P (a + Pi.single i 1)) (a : Exp r) : P a := by
  induction a using WellFounded.induction (measure deg).wf with
  | h a ih =>
    by_cases ha : a = 0
    · rwa [ha]
    obtain ⟨b,i,rfl⟩ := peel_exp a ha
    exact hs _ i (ih b (show deg b < deg (b + Pi.single i 1) by simp))

abbrev Plane := Finset (Exp 2)
abbrev Rows (K : Type*) (V : Plane) := V → K

variable {K : Type*} [Field K] {U V : Plane}

def planeTranslate (hV : IsLowerSet (↑V : Set (Exp 2))) (d : Exp 2) : End K (Rows K V) where
  toFun f b := if h : d ≤ b.val then f ⟨b.val - d,hV tsub_le_self b.property⟩ else 0
  map_add' := by
    intro f g
    ext b
    by_cases h : d ≤ b.val <;> simp [h]
  map_smul' := by
    intro c f
    ext b
    by_cases h : d ≤ b.val <;> simp [h]

theorem translate_apply (hV : IsLowerSet (↑V : Set (Exp 2))) (d : Exp 2)
    (f : Rows K V) (b : V) (h : d ≤ b.val) :
    planeTranslate hV d f b = f ⟨b.val - d,hV tsub_le_self b.property⟩ := by
  simp [planeTranslate,h]

theorem translate_miss (hV : IsLowerSet (↑V : Set (Exp 2))) (d : Exp 2)
    (f : Rows K V) (b : V) (h : ¬d ≤ b.val) : planeTranslate hV d f b = 0 := by
  simp [planeTranslate,h]

theorem translate_zero (hV : IsLowerSet (↑V : Set (Exp 2))) (f : Rows K V) :
    planeTranslate hV 0 f = f := by
  ext b
  rw [translate_apply hV _ _ _ (by exact bot_le)]
  simp

theorem translate_add (hV : IsLowerSet (↑V : Set (Exp 2))) (a d : Exp 2) (f : Rows K V) :
    planeTranslate hV (a+d) f = planeTranslate hV a (planeTranslate hV d f) := by
  ext b
  by_cases h : a ≤ b.val
  · rw [translate_apply hV _ (planeTranslate _ _ _) _ h]
    by_cases h' : d ≤ b.val - a
    · rw [translate_apply hV d f _ h', translate_apply hV _ f _ (by
        rw [add_comm]; exact (le_tsub_iff_right h).mp h')]
      simp [tsub_tsub]
    rw [translate_miss hV d f _ h', translate_miss hV _ f _ (by
      rw [add_comm]; exact fun hx => h' ((le_tsub_iff_right h).mpr hx))]
  rw [translate_miss hV a _ _ h, translate_miss hV (a+d) _ _
    (fun hx => h ((le_self_add).trans hx))]

def rowDiff (hV : IsLowerSet (↑V : Set (Exp 2))) (d : Exp 2) :
    End K (Exp 2 → Rows K V) where
  toFun f a := f (a+d) - planeTranslate hV d (f a)
  map_add' := by
    intro f g
    ext a b
    simp
    ring
  map_smul' := by
    intro c f
    ext a b
    simp
    ring

theorem rowDiff_apply (hV : IsLowerSet (↑V : Set (Exp 2))) (d : Exp 2)
    (f : Exp 2 → Rows K V) (a) :
    rowDiff hV d f a = f (a+d) - planeTranslate hV d (f a) := rfl

theorem rowDiff_commute (hV : IsLowerSet (↑V : Set (Exp 2))) (d e : Exp 2)
    (f : Exp 2 → Rows K V) :
    rowDiff hV d (rowDiff hV e f) = rowDiff hV e (rowDiff hV d f) := by
  funext a
  simp only [rowDiff_apply, map_sub, ← translate_add, add_assoc, add_comm d e]
  abel

theorem rowDiff_unique (hV : IsLowerSet (↑V : Set (Exp 2))) (f : Exp 2 → Rows K V)
    (h0 : f 0 = 0) (h : ∀ i, rowDiff hV (Pi.single i 1) f = 0) : f = 0 := by
  funext a
  change f a = 0
  induction a using profile_exp_induction with
  | h0 => exact h0
  | hs a i ih =>
    have he := congrFun (h i) a
    simpa [rowDiff_apply,ih] using he

end HilbertMax
