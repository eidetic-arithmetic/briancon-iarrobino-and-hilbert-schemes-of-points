import HilbertMax.Simplex
import Probes.Initial

/-!
# One weight for the whole bounded-degree argument

Use the separating-weight lemma from the probe library to break ties
after first comparing total degree, then the sum of the variable indices
counted with multiplicity. In particular moving from an earlier to a
later variable raises weight.
-/

noncomputable section
namespace HilbertMax

open Finset

variable {r M : ℕ}

def unitExp (i : Fin r) : Exp r := Pi.single i 1

@[simp] theorem deg_unit (i : Fin r) : deg (unitExp i) = 1 := deg_single i 1

def degreeWeight (r : ℕ) : Exp r →+ ℕ where
  toFun := deg
  map_zero' := deg_zero
  map_add' := deg_add

def indexWeight (r : ℕ) : Exp r →+ ℕ where
  toFun a := ∑ i, i.val * a i
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,sum_add_distrib]

@[simp] theorem indexWeight_unit (i : Fin r) : indexWeight r (unitExp i) = i.val := by
  simp [indexWeight,unitExp,Pi.single_apply]

/-- Adjoin the leading key `u` while using `v` to break ties. -/
def refineKey (S : Finset (Exp r)) (u v : Exp r →+ ℕ) : Exp r →+ ℕ :=
  v + (S.sup v + 1) • u

theorem refineKey_lt {S : Finset (Exp r)} {u v : Exp r →+ ℕ} {a b : Exp r}
    (ha : a ∈ S) (h : u a < u b) : refineKey S u v a < refineKey S u v b := by
  have hv := le_sup (f := v) ha
  have hm := Nat.mul_le_mul_left (S.sup v + 1) h
  rw [Nat.mul_succ] at hm
  simp only [refineKey,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,smul_eq_mul]
  omega

theorem refineKey_inj {S : Finset (Exp r)} {u v : Exp r →+ ℕ}
    (hv : Set.InjOn v (↑S : Set (Exp r))) :
    Set.InjOn (refineKey S u v) (↑S : Set (Exp r)) := by
  intro a ha b hb he
  rcases lt_trichotomy (u a) (u b) with h|h|h
  · exact ((refineKey_lt (v := v) ha h).ne he).elim
  · exact hv ha hb (by simpa [refineKey,h] using he)
  exact ((refineKey_lt (v := v) hb h).ne he.symm).elim

structure OrderedWeight (M : ℕ) (w : Exp r →+ ℕ) : Prop where
  inj : Set.InjOn w (↑(simplex r M) : Set (Exp r))
  degree : ∀ a b, deg a < M → deg a < deg b → w a < w b
  index : ∀ i j : Fin r, i < j → w (unitExp i) < w (unitExp j)

theorem orderedWeight_exists (r M : ℕ) : ∃ w : Exp r →+ ℕ, OrderedWeight M w := by
  let S := simplex r (M+2)
  let T := (Set.univ : Set Unit) ×ˢ (↑S : Set (Exp r))
  obtain ⟨v,f,hv⟩ := Probes.separating_weight T (Set.finite_univ.prod S.finite_toSet)
  have hvs : Set.InjOn v (↑S : Set (Exp r)) := by
    intro a ha b hb h
    exact congrArg Prod.snd (hv (x₁ := ((),a)) (x₂ := ((),b)) ⟨trivial,ha⟩ ⟨trivial,hb⟩
      (by simp [h]))
  let u := refineKey S (indexWeight r) v
  refine ⟨refineKey S (degreeWeight r) u, ?_, ?_, ?_⟩
  · apply Set.InjOn.mono _ (refineKey_inj (refineKey_inj hvs))
    intro a ha
    exact mem_simplex.mpr (lt_trans (mem_simplex.mp ha) (by omega))
  · intro a b ha h
    exact refineKey_lt (mem_simplex.mpr (by omega)) h
  · intro i j h
    have hi : unitExp i ∈ S := mem_simplex.mpr (by simp)
    have hu : u (unitExp i) < u (unitExp j) :=
      refineKey_lt hi (by simp [h])
    simp [refineKey,degreeWeight]
    exact hu

end HilbertMax
