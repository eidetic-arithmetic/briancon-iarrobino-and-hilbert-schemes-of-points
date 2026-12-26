import HilbertProfile.Plane

/-!
# Splitting exponent vectors into blocks

These identities also record how strong stability moves a unit of
degree from the first block to the second.
-/

namespace HilbertMax

open Finset

variable {m n : ℕ}

def front (m n : ℕ) (x : Exp (m+n)) : Exp m := fun i => x (Fin.castAdd n i)
def back (m n : ℕ) (x : Exp (m+n)) : Exp n := fun i => x (Fin.natAdd m i)

theorem front_append (a : Exp m) (b : Exp n) : front m n (Fin.append a b) = a := by
  ext; simp [front]

theorem back_append (a : Exp m) (b : Exp n) : back m n (Fin.append a b) = b := by
  ext; simp [back]

theorem append_parts (m n : ℕ) (x : Exp (m+n)) :
    Fin.append (front m n x) (back m n x) = x := by
  ext i
  cases i using Fin.addCases <;> simp [front,back]

theorem append_deg (a : Exp m) (b : Exp n) :
    deg (Fin.append a b) = deg a + deg b := by
  simp [deg, Fin.sum_univ_add]

theorem append_le {a c : Exp m} {b d : Exp n} :
    Fin.append a b ≤ Fin.append c d ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd n i),fun j => by simpa using h (Fin.natAdd m j)⟩
  · rintro ⟨h,k⟩ i
    cases i using Fin.addCases with
    | left i => simpa using h i
    | right j => simpa using k j

theorem append_add (a c : Exp m) (b d : Exp n) :
    Fin.append (a+c) (b+d) = Fin.append a b + Fin.append c d := by
  ext i
  cases i using Fin.addCases <;> simp

theorem append_sub (a c : Exp m) (b d : Exp n) :
    Fin.append (a-c) (b-d) = Fin.append a b - Fin.append c d := by
  ext i
  cases i using Fin.addCases <;> simp

theorem front_lt_back (i : Fin m) (j : Fin n) : Fin.castAdd n i < Fin.natAdd m j := by
  change i.val < m + j.val
  omega

theorem append_left_step (a : Exp m) (b : Exp n) (i : Fin m) :
    Fin.append (a + Pi.single i 1) b = Fin.append a b + Pi.single (Fin.castAdd n i) 1 := by
  ext j
  cases j using Fin.addCases with
  | left j => simp [Pi.single_apply,(Fin.castAdd_injective m n).eq_iff]
  | right j => simp [Pi.single_eq_of_ne (front_lt_back i j).ne']

theorem append_right_step (a : Exp m) (b : Exp n) (j : Fin n) :
    Fin.append a (b + Pi.single j 1) = Fin.append a b + Pi.single (Fin.natAdd m j) 1 := by
  ext i
  cases i using Fin.addCases with
  | left i => simp [Pi.single_eq_of_ne (front_lt_back i j).ne]
  | right i => simp [Pi.single_apply,(Fin.natAdd_injective n m).eq_iff]

theorem stable_step {D : Finset (Exp (m+n))} (hs : Stable D)
    {a : Exp m} {b : Exp n} {i : Fin m} (j : Fin n)
    (ha : Fin.append (a + Pi.single i 1) b ∈ D) :
    Fin.append a (b + Pi.single j 1) ∈ D := by
  rw [append_left_step] at ha
  rw [append_right_step]
  exact hs _ _ _ (front_lt_back i j) ha

end HilbertMax
