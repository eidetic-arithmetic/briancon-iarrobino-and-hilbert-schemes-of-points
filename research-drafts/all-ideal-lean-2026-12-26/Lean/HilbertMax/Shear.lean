import HilbertMax.Transport
import HilbertMax.Weights

/-!
# The first off-diagonal coefficient of a shear

We need only one shear, replacing the later variable by the sum of
the two variables. All other terms decrease the chosen weight, and
the coefficient of the first replacement is the original exponent.
-/

noncomputable section
namespace HilbertMax
open Module Finset MvPolynomial

variable {r : ℕ} {K : Type*} [Field K] {i j : Fin r}

@[simp] theorem mon_unit (i : Fin r) : mon K (unitExp i) = X i := by
  simp [unitExp]

theorem unit_le {a : Exp r} : unitExp i ≤ a ↔ 0 < a i := by
  constructor
  · intro h; have := h i; simp [unitExp] at this; omega
  intro h k
  by_cases hk : k = i
  · subst k; simp [unitExp]; omega
  simp [unitExp,Pi.single_eq_of_ne hk]

theorem exp_induction {P : Exp r → Prop} (a : Exp r) (z : P 0)
    (s : ∀ u i, P u → P (u + unitExp i)) : P a := by
  by_cases ha : a = 0
  · rwa [ha]
  obtain ⟨i,hi⟩ : ∃ i, 0 < a i := by
    by_contra! h
    exact ha (funext fun i => Nat.eq_zero_of_le_zero (h i))
  obtain ⟨u,hu⟩ := exists_add_of_le (unit_le.mpr hi)
  rw [add_comm] at hu
  have hdeg : deg u < deg a := by rw [hu,deg_add,deg_unit]; omega
  rw [hu]
  exact s u i (exp_induction u z s)
termination_by deg a

def shear (K : Type*) [Field K] (h : i < j) : Change K r :=
  changeVars (fun x => if x = j then X j + X i else X x)
    (fun x => if x = j then X j - X i else X x)
    (by
      intro x
      by_cases hx : x = j
      · subst x; simp only [ite_true,map_add,aeval_X,ite_eq_right h.ne,sub_add_cancel]
      simp only [ite_eq_right hx,aeval_X])
    (by
      intro x
      by_cases hx : x = j
      · subst x; simp only [ite_true,map_sub,aeval_X,ite_eq_right h.ne,add_sub_cancel_right]
      simp only [ite_eq_right hx,aeval_X])

theorem shear_X (h : i < j) (x : Fin r) :
    shear K h (X x) = if x = j then X j + X i else X x :=
  changeVars_apply ..

theorem shear_step (h : i < j) (a : Exp r) (x : Fin r) :
    shear K h (mon K (a + unitExp x)) =
      mon K (unitExp x) * shear K h (mon K a) +
        if x = j then mon K (unitExp i) * shear K h (mon K a) else 0 := by
  rw [mon_add,map_mul,mon_unit,mon_unit,shear_X]
  by_cases hx : x = j <;> simp [hx] <;> ring

variable {w : Exp r →+ ℕ}

theorem shear_support (h : i < j) (hw : w (unitExp i) < w (unitExp j)) (a b : Exp r)
    (hb : coef b (shear K h (mon K a)) ≠ 0) :
    deg a = deg b ∧ (a = b ∨ w b < w a) := by
  induction a using exp_induction generalizing b with
  | z =>
    have he : (0 : Exp r) = b := by
      by_contra hn
      have hm : shear K h (mon K (0 : Exp r)) = mon K 0 := by simp
      rw [hm,coef_mon,ite_eq_right hn] at hb
      exact hb rfl
    exact ⟨congrArg deg he, Or.inl he⟩
  | s u x ih =>
    rw [shear_step,map_add,coef_mul] at hb
    by_cases h1 : (if unitExp x ≤ b then
        coef (b-unitExp x) (shear K h (mon K u)) else 0) = 0
    · rw [h1,zero_add] at hb
      split at hb
      next hx =>
        subst x
        rw [coef_mul] at hb
        split at hb
        next he =>
          have hh := tsub_add_cancel_of_le he
          obtain ⟨hd,hu⟩ := ih _ hb
          have hu' : w (b-unitExp i) ≤ w u := hu.elim (fun e => by rw [e]) le_of_lt
          have hd' := congrArg deg hh
          have hw' := congrArg w hh
          rw [deg_add,deg_unit] at hd'
          rw [map_add] at hw'
          exact ⟨by rw [deg_add,deg_unit]; omega,Or.inr (by rw [map_add]; omega)⟩
        exact (hb rfl).elim
      simp at hb
    split at h1
    next he =>
      have hh := tsub_add_cancel_of_le he
      obtain ⟨hd,hu⟩ := ih _ h1
      refine ⟨by rw [← hh,deg_add,deg_add,hd],?_⟩
      rcases hu with e|lt
      · exact Or.inl ((congrArg (· + unitExp x) e).trans hh)
      exact Or.inr (by rw [← hh,map_add,map_add]; omega)
    contradiction

theorem shear_diag (h : i < j) (hw : w (unitExp i) < w (unitExp j)) (a : Exp r) :
    coef a (shear K h (mon K a)) = 1 := by
  induction a using exp_induction with
  | z =>
    have hm : shear K h (mon K (0 : Exp r)) = mon K 0 := by simp
    rw [hm,coef_mon,ite_eq_left rfl]
  | s u x ih =>
    rw [shear_step,map_add,coef_mul,ite_eq_left le_add_self,add_tsub_cancel_right,ih]
    split
    next hx =>
      subst x
      rw [coef_mul]
      split
      next he =>
        rw [add_eq_left]
        by_contra hz
        have ht := congrArg w (tsub_add_cancel_of_le he)
        rw [map_add,map_add] at ht
        rcases (shear_support h hw u _ hz).2 with hc|hc
        · have := congrArg w hc
          omega
        omega
      simp
    simp

theorem shear_first (h : i < j) (hw : w (unitExp i) < w (unitExp j)) (a : Exp r) :
    coef (a + unitExp i) (shear K h (mon K (a + unitExp j))) = (a j : K) + 1 := by
  rw [shear_step,ite_eq_left rfl,map_add,coef_mul,coef_mul,ite_eq_left le_add_self,
    add_tsub_cancel_right,shear_diag h hw]
  split
  next hle =>
    have hj := unit_le.mp hle
    simp [unitExp,Pi.single_eq_of_ne h.ne'] at hj
    obtain ⟨u,hu⟩ := exists_add_of_le (unit_le.mpr hj)
    rw [add_comm] at hu
    have hdeg : deg u < deg a := by rw [hu,deg_add,deg_unit]; omega
    rw [hu,add_right_comm,add_tsub_cancel_right,shear_first h hw u]
    simp [unitExp]
  next hle =>
    have hj : a j = 0 := by
      by_contra ha
      exact hle (le_trans (unit_le.mpr (Nat.pos_of_ne_zero ha)) le_self_add)
    simp [hj]
termination_by deg a

end HilbertMax
