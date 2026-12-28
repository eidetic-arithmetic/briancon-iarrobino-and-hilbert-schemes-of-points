import SuccessorBound

/-!
# Counting the correct slices for a monomial piece

The capacity counts all successors below the cutoff. Successors need
not lie in the original box or in the piece.
-/
noncomputable section
namespace HilbertQuarter.Sample
open Branch Finset
variable {U J B : Type} [Fintype U] {a : B → Term J U} {w : J → U → ℕ} {H m : J → ℕ}

def Hits (a : B → Term J U) (j : J) (β : U → ℕ) :=
  ∃ x, (a x).1 = j ∧ (a x).2 ≤ β

def Capacity (a : B → Term J U) (w : J → U → ℕ) (H m : J → ℕ) :=
  ∀ j k, k < H j → ∀ E : Finset (U → ℕ),
    (∀ β ∈ E, Hits a j β ∧ dot (w j) β = k) → E.card ≤ m j

def Fits (a : B → Term J U) (w : J → U → ℕ) (H : J → ℕ) :=
  ∀ x, deg w (a x) < H (a x).1

def Convex (a : B → Term J U) :=
  ∀ j β, Hits a j β → ∀ y, (a y).1 = j → β ≤ (a y).2 → ∃ x, a x = (j,β)

theorem coord {w β : U → ℕ} (i : U) (hw : 0 < w i) : β i ≤ dot w β :=
  (Nat.le_mul_of_pos_left _ hw).trans (single_le_sum (f := fun j => w j * β j)
    (fun _ _ => Nat.zero_le _) (mem_univ i))

variable [Fintype J] [DecidableEq J]

theorem ideal (a : B → Term J U) (hw : ∀ j i, 0 < w j i) (H : J → ℕ) :
    ∃ s : Finset (Term J U), ∀ b, b ∈ s ↔ Hits a b.1 b.2 ∧ deg w b < H b.1 := by
  classical
  let t := univ.biUnion fun j : J =>
    (univ : Finset (U → Fin (H j))).image fun x => (j,fun i => (x i).val)
  refine ⟨t.filter fun b => Hits a b.1 b.2 ∧ deg w b < H b.1,?_⟩
  intro b
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  let z : U → Fin (H b.1) := fun i => ⟨b.2 i,(coord i (hw b.1 i)).trans_lt h.2⟩
  exact mem_biUnion.mpr ⟨b.1,mem_univ _,mem_image.mpr ⟨z,mem_univ _,rfl⟩⟩

omit [Fintype J] in
theorem count {s : Finset (Term J U)} (hc : Capacity a w H m)
    (hs : ∀ b, b ∈ s ↔ Hits a b.1 b.2 ∧ deg w b < H b.1) :
    Enough w H m s := by
  classical
  have hh (b : s) := (hs b.val).mp b.property
  refine ⟨fun b hb => ((hs b).mp hb).2,?_⟩
  intro j k
  let t := bin (fun b : s => b.val.1) (fun b => deg w b.val) j k
  have ht (b : s) (hb : b ∈ t) : b.val.1 = j ∧ deg w b.val = k :=
    (mem_filter.mp hb).2
  rcases t.eq_empty_or_nonempty with he | ⟨b,hb⟩
  · change t.card ≤ _
    simp [he]
  have hk : k < H j := by rw [← (ht _ hb).1,← (ht _ hb).2]; exact (hh b).2
  let q := fun b : s => b.val.2
  have hi : Set.InjOn q (t : Set s) := fun b hb b' hb' h =>
    Subtype.ext (Prod.ext ((ht _ hb).1.trans (ht _ hb').1.symm) h)
  change t.card ≤ _
  rw [← card_image_of_injOn hi]
  apply hc j k hk
  intro β hβ
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hβ
  rw [← (ht _ hc).1]
  exact ⟨(hh c).1,(ht c hc).2⟩

variable [DecidableEq U]

omit [Fintype U] in
theorem le_raise (β : U → ℕ) (u : U) : β ≤ raise β u := by
  intro i
  by_cases h : i = u <;> simp [raise,h]

omit [Fintype J] [DecidableEq J] in
theorem close {s : Finset (Term J U)}
    (hs : ∀ b, b ∈ s ↔ Hits a b.1 b.2 ∧ deg w b < H b.1) :
    Closed w H s := by
  intro b hb u h
  obtain ⟨x,he,hx⟩ := ((hs _).mp hb).1
  exact (hs _).mpr ⟨⟨x,he,hx.trans (le_raise _ _)⟩,h⟩

end HilbertQuarter.Sample
