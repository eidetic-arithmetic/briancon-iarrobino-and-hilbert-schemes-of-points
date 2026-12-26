import HilbertMax.Base

/-!
# Degrees and simplices

Peeling off the first coordinate gives Pascal's recursion directly on
the exponent vectors. The shell of degree `k` supplies the source indices
of the tangent maps at a power of the maximal ideal.
-/

noncomputable section
namespace HilbertMax

open Module Finset

def simplex (r k : ℕ) : Finset (Exp r) :=
  (Finset.Iic (fun _ => k)).filter (fun a => deg a < k)

def shell (r k : ℕ) : Finset (Exp r) := simplex r (k+1) \ simplex r k

variable {r k : ℕ} {a : Exp r}

@[simp] theorem mem_simplex : a ∈ simplex r k ↔ deg a < k := by
  simp only [simplex, mem_filter, mem_Iic, and_iff_right_iff_imp]
  exact fun h i => (le_deg a i).trans h.le

@[simp] theorem mem_shell : a ∈ shell r k ↔ deg a = k := by
  rw [shell, mem_sdiff, mem_simplex, mem_simplex]
  omega

theorem deg_mono {a b : Exp r} (h : a ≤ b) : deg a ≤ deg b :=
  sum_le_sum (fun i _ => h i)

theorem simplex_lower (r k : ℕ) : IsLowerSet (↑(simplex r k) : Set (Exp r)) :=
  fun _ _ h hb => mem_simplex.mpr ((deg_mono h).trans_lt (mem_simplex.mp hb))

private theorem deg_cons (i : ℕ) (a : Exp r) :
    deg (r := r+1) (Fin.cons i a) = i + deg a := by
  simp [deg, Fin.sum_univ_succ]

private theorem simplex_succ_card (r k : ℕ) :
    (simplex (r+1) (k+1)).card = (simplex r (k+1)).card + (simplex (r+1) k).card := by
  let z : Exp r → Exp (r+1) := Fin.cons (α := fun _ => ℕ) 0
  let s : Exp (r+1) → Exp (r+1) := fun a => a + Pi.single 0 1
  have h : simplex (r+1) (k+1) =
      (simplex r (k+1)).image z ∪ (simplex (r+1) k).image s := by
    ext b
    simp only [mem_union, mem_image, mem_simplex]
    constructor
    · intro hb
      by_cases h0 : b 0 = 0
      · have he : z (Fin.tail b) = b := by simp [z, ← h0]
        have hdeg := congrArg deg he
        rw [show z (Fin.tail b) = Fin.cons (α := fun _ => ℕ) 0 (Fin.tail b) from rfl,
          deg_cons] at hdeg
        exact Or.inl ⟨_, by omega, he⟩
      · have hs : Pi.single (M := fun _ : Fin (r+1) => ℕ) 0 1 ≤ b := by
          intro i
          by_cases hi : i = 0
          · subst i; simp; omega
          simp [Pi.single_eq_of_ne hi]
        obtain ⟨a, ha⟩ := exists_add_of_le hs
        rw [add_comm _ a] at ha
        rw [ha, deg_add, deg_single] at hb
        exact Or.inr ⟨a, by omega, ha.symm⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · simpa [z,deg_cons] using ha
      · simpa [s] using ha
  have hd : Disjoint ((simplex r (k+1)).image z) ((simplex (r+1) k).image s) := by
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    obtain ⟨c, _, hc⟩ := mem_image.mp ha'
    simpa [s,z] using congrFun hc 0
  have hz : Function.Injective z := by
    intro a b h
    simpa [z] using congrArg (Fin.tail (α := fun _ : Fin (r+1) => ℕ)) h
  have hs : Function.Injective s := fun _ _ h => add_right_cancel h
  rw [h, card_union_of_disjoint hd, card_image_of_injective _ hz, card_image_of_injective _ hs]

@[simp] theorem simplex_zero (r : ℕ) : simplex r 0 = ∅ := by
  ext; simp

theorem simplex_card_succ (r k : ℕ) : (simplex r (k+1)).card = (k+r).choose r := by
  induction r generalizing k with
  | zero =>
    have h : simplex 0 (k+1) = {0} := by
      ext a
      rw [Subsingleton.elim a 0]
      simp [deg]
    simp [h]
  | succ r ih =>
    induction k with
    | zero =>
      rw [simplex_succ_card, simplex_zero, card_empty, add_zero, ih]
      simp
    | succ k ihk =>
      rw [simplex_succ_card, ih, ihk]
      rw [show k+1+(r+1) = (k+1+r)+1 by omega, show k+(r+1) = k+1+r by omega,
        Nat.choose_succ_succ]

theorem simplex_card (r : ℕ) (hk : 1 ≤ k) :
    (simplex r k).card = (k + r - 1).choose r := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [simplex_card_succ, show l.succ + r - 1 = l + r by omega]

theorem shell_card (r k : ℕ) : (shell (r+1) k).card = (k+r).choose r := by
  have h : simplex (r+1) k ⊆ simplex (r+1) (k+1) := by
    intro a ha
    exact mem_simplex.mpr ((mem_simplex.mp ha).trans (Nat.lt_succ_self _))
  rw [shell, card_sdiff_of_subset h, simplex_succ_card, Nat.add_sub_cancel, simplex_card_succ]

end HilbertMax
