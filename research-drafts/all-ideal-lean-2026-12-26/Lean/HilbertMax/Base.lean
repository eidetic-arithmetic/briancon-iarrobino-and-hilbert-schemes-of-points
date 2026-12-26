import Mathlib

/-!
# Monomial coordinates for the Briançon–Iarrobino bound

A staircase is represented by its finite set of standard exponent vectors.
An arrow records one coefficient of a tangent vector on one monomial. We
allow *all* source and target exponents and require the entries outside
(complement × staircase) to be zero. Each equation expressing commutation
with monomial multiplication then identifies two entries or kills an entry.
-/

noncomputable section

namespace HilbertMax

open Module Finset

abbrev Exp (r : ℕ) := Fin r → ℕ
variable {r : ℕ}

def deg (a : Exp r) : ℕ := ∑ i, a i

def Stable (D : Finset (Exp r)) : Prop :=
  ∀ (a : Exp r) (i j : Fin r), i < j → a + Pi.single i 1 ∈ D → a + Pi.single j 1 ∈ D

def arrows (K : Type*) [Field K] (D : Finset (Exp r)) :
    Submodule K (Exp r → Exp r → K) where
  carrier := {c |
    (∀ a b, a ∈ D → c a b = 0) ∧
    (∀ a b, b ∉ D → c a b = 0) ∧
    ∀ a b d, a ∉ D → b ∈ D →
      c (a + d) b = if d ≤ b then c a (b - d) else 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf,hf',h⟩ ⟨hg,hg',k⟩
    refine ⟨fun a b ha => by simp [hf a b ha,hg a b ha],
      fun a b hb => by simp [hf' a b hb,hg' a b hb], fun a b d ha hb => ?_⟩
    by_cases hd : d ≤ b <;> simp [h a b d ha hb, k a b d ha hb, hd]
  smul_mem' := by
    rintro t f ⟨hf,hf',h⟩
    refine ⟨fun a b ha => by simp [hf a b ha],
      fun a b hb => by simp [hf' a b hb], fun a b d ha hb => ?_⟩
    by_cases hd : d ≤ b <;> simp [h a b d ha hb, hd]

variable {K : Type*} [Field K] {D : Finset (Exp r)}

@[simp] theorem deg_zero : deg (0 : Exp r) = 0 := by simp [deg]

@[simp] theorem deg_add (a b : Exp r) : deg (a + b) = deg a + deg b := by
  simp [deg, sum_add_distrib]

@[simp] theorem deg_single (i : Fin r) (n : ℕ) : deg (Pi.single i n) = n := by
  simp [deg, Pi.single_apply]

theorem le_deg (a : Exp r) (i : Fin r) : a i ≤ deg a :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem arrow_nonzero {c : arrows K D} {a b} (hc : c.val a b ≠ 0) :
    a ∉ D ∧ b ∈ D :=
  ⟨fun ha => hc (c.property.1 a b ha), by_contra fun hb => hc (c.property.2.1 a b hb)⟩

theorem arrow_support {c : arrows K D} {a b} (hc : c.val a b ≠ 0) :
    ∀ i, a i ≤ 2 * D.sup deg + 1 := by
  have hb := (arrow_nonzero hc).2
  intro i
  have hbi := (le_deg b i).trans (le_sup (f := deg) hb)
  by_cases h : a i ≤ b i
  · omega
  let d : Exp r := Pi.single i (b i + 1)
  have hda : d ≤ a := by
    intro j
    by_cases he : j = i
    · subst j; simp [d]; omega
    simp [d, Pi.single_eq_of_ne he]
  have hdb : ¬ d ≤ b := by
    intro hh
    simpa [d] using hh i
  obtain ⟨u, hu⟩ := exists_add_of_le hda
  rw [add_comm] at hu
  have hu' : u ∈ D := by
    by_contra h
    have h' := c.property.2.2 u b d h hb
    rw [← hu, if_neg hdb] at h'
    exact hc h'
  have hu'' := (le_deg u i).trans (le_sup (f := deg) hu')
  rw [hu]
  simp only [d, Pi.add_apply, Pi.single_eq_same]
  omega

instance arrowsFinite : FiniteDimensional K (arrows K D) := by
  classical
  let s := Set.Iic (fun _ : Fin r => 2 * D.sup deg + 1)
  let L : arrows K D →ₗ[K] (s → D → K) := {
    toFun := fun c a b => c.val a b
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective L
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext a b
  by_contra h
  exact h (congrFun (congrFun hc ⟨a, arrow_support (c := c) h⟩)
    ⟨b, (arrow_nonzero (c := c) h).2⟩)

end HilbertMax
