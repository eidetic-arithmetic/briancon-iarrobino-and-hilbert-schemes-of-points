import HilbertProfile.Plane

/-!
# The relation on the two first differences

Restrict the rows of each first difference to the finite staircase U.
The resulting pair satisfies one linear equation. In the cokernel of
that equation a matrix entry can slide down both exponents together.
-/

noncomputable section

namespace HilbertMax

open Module Finset

abbrev Block (K : Type*) (U V : Plane) := U → Rows K V

variable {K : Type*} [Field K] {U V : Plane}

def extendBlock (U V : Plane) : Block K U V →ₗ[K] (Exp 2 → Rows K V) where
  toFun f a := if h : a ∈ U then f ⟨a,h⟩ else 0
  map_add' := by
    intro f g
    ext a b
    by_cases h : a ∈ U <;> simp [h]
  map_smul' := by
    intro c f
    ext a b
    by_cases h : a ∈ U <;> simp [h]

def readBlock (U V : Plane) : (Exp 2 → Rows K V) →ₗ[K] Block K U V where
  toFun f a := f a.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem extend_read {f : Exp 2 → Rows K V} (hf : ∀ a, a ∉ U → f a = 0) :
    extendBlock U V (readBlock U V f) = f := by
  funext a
  by_cases h : a ∈ U
  · simp [extendBlock, readBlock, h]
  simp [extendBlock, h, hf a h]

def blockDiff (U : Plane) (hV : IsLowerSet (↑V : Set (Exp 2))) (d : Exp 2) :
    End K (Block K U V) :=
  (readBlock U V).comp ((rowDiff hV d).comp (extendBlock U V))

def koszul (K : Type*) [Field K] (U : Plane) (hV : IsLowerSet (↑V : Set (Exp 2))) :
    Block K U V × Block K U V →ₗ[K] Block K U V :=
  (blockDiff U hV (Pi.single 1 1)).comp (LinearMap.fst _ _ _) -
    (blockDiff U hV (Pi.single 0 1)).comp (LinearMap.snd _ _ _)

theorem first_relation (U : Plane) (hV : IsLowerSet (↑V : Set (Exp 2)))
    (f : Exp 2 → Rows K V) (hf : ∀ i a, a ∉ U → rowDiff hV (Pi.single i 1) f a = 0) :
    (readBlock U V (rowDiff hV (Pi.single 0 1) f),
      readBlock U V (rowDiff hV (Pi.single 1 1) f)) ∈ (koszul K U hV).ker := by
  rw [LinearMap.mem_ker]
  simp only [koszul, blockDiff, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, extend_read (hf _), rowDiff_commute hV (Pi.single 1 1),
    sub_self]

def entry (K : Type*) [Field K] (U V : Plane) (a b : Exp 2) : Block K U V :=
  fun u v => if u.val = a ∧ v.val = b then 1 else 0

theorem entry_outside (K : Type*) [Field K] (U : Plane) (a : Exp 2) {b : Exp 2}
    (hb : b ∉ V) : entry K U V a b = 0 := by
  ext u v
  have h : v.val ≠ b := fun he => hb (he ▸ v.property)
  simp [entry,h]

private theorem entry_move (K : Type*) [Field K] (hV : IsLowerSet (↑V : Set (Exp 2)))
    (a b d : Exp 2) (u : U) :
    planeTranslate hV d (entry K U V a b u) = entry K U V a (b+d) u := by
  ext v
  by_cases h : d ≤ v.val
  · rw [translate_apply hV _ _ _ h]
    have he : v.val - d = b ↔ v.val = b+d := by
      constructor
      · intro hh
        rw [← hh, tsub_add_cancel_of_le h]
      rintro he
      rw [he, add_tsub_cancel_right]
    simp [entry,he]
  have he : v.val ≠ b+d := fun hx => h (hx.symm ▸ le_add_self)
  rw [translate_miss hV _ _ _ h]
  simp [entry,he]

theorem entry_diff (K : Type*) [Field K] (hV : IsLowerSet (↑V : Set (Exp 2)))
    {a : Exp 2} (ha : a ∈ U) (b d : Exp 2) :
    blockDiff U hV d (entry K U V a b) =
      (if d ≤ a then entry K U V (a-d) b else 0) - entry K U V a (b+d) := by
  have he (u : U) : extendBlock U V (entry K U V a b) u.val = entry K U V a b u := by
    simp [extendBlock]
  funext u
  change extendBlock U V (entry K U V a b) (u.val+d) - planeTranslate hV d (extendBlock U V (entry K U V a b) u.val) = _
  rw [he,entry_move,Pi.sub_apply]
  congr 1
  by_cases hu : u.val + d = a
  · have hd : d ≤ a := hu ▸ le_add_self
    rw [ite_eq_left hd,hu]
    have he' : a-d = u.val := by rw [← hu,add_tsub_cancel_right]
    funext v
    simp [extendBlock, entry, ha, he']
  funext v
  have hl : extendBlock U V (entry K U V a b) (u.val+d) v = 0 := by
    by_cases hx : u.val+d ∈ U <;> simp [extendBlock,entry,hx,hu]
  rw [hl]
  by_cases hd : d ≤ a
  · have hx : u.val ≠ a-d := fun hh => hu (by rw [hh,tsub_add_cancel_of_le hd])
    simp [entry,hd,hx]
  simp [hd]

end HilbertMax
