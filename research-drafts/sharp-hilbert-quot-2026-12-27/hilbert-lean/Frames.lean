import Std
namespace HilbertQuarter.Frames

theorem young (x y m : Nat) :
    (m+1)*x*y^m ≤ x^(m+1) + m*y^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have box : 2*x*y ≤ x*x + y*y := by
      rcases Nat.le_total x y with h | h
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        subst y
        grind
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        subst x
        grind
    have a := Nat.mul_le_mul_left x ih
    have b := Nat.mul_le_mul_left ((m+1)*y^m) box
    simp only [Nat.pow_succ] at a ⊢
    grind

theorem point (h b w m n t : Nat) (hb : b^(m+1) ≤ w*h^m) :
    (m+1)*b*n*t^m ≤ w*n^(m+1) + m*h*t^(m+1) := by
  by_cases hh : h = 0
  · subst h
    cases m with
    | zero =>
      simp at hb
      simpa using Nat.mul_le_mul_right n hb
    | succ m =>
      have he : b = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply (Nat.pow_le_pow_iff_left (n := m+1+1) (by omega)).mp
        simpa using hb
      simp [he]
  have a := young (b*n) (h*t) m
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at a
  have c := Nat.mul_le_mul_right (n^(m+1)) hb
  apply Nat.le_of_mul_le_mul_left (c := h^m) _ (Nat.pow_pos (by omega))
  rw [Nat.pow_succ h m] at a
  grind

abbrev mass (l : List (Nat × Nat)) := (l.map Prod.fst).sum
abbrev cost (l : List (Nat × Nat)) := (l.map Prod.snd).sum

theorem linear (l : List (Nat × Nat)) (w m n t : Nat)
    (h : ∀ z ∈ l, z.2^(m+1) ≤ w*z.1^m) :
    (m+1)*cost l*n*t^m ≤ l.length*w*n^(m+1) + m*mass l*t^(m+1) := by
  induction l with
  | nil => simp [cost,mass]
  | cons a l ih =>
    have a1 := point a.1 a.2 w m n t (h a (by simp))
    have a2 := ih (fun z hz => h z (by simp [hz]))
    simp only [cost,mass,List.map_cons,List.sum_cons,List.length_cons] at a2 ⊢
    grind

/-- Homogeneous frame bound, with empty positions allowed. -/
theorem aggregate (l : List (Nat × Nat)) (w m : Nat)
    (h : ∀ z ∈ l, z.2^(m+1) ≤ w*z.1^m) :
    (cost l)^(m+1) ≤ l.length*w*(mass l)^m := by
  by_cases hn : mass l = 0
  · cases m with
    | zero =>
      have a := linear l w 0 1 1 h
      simpa using a
    | succ m =>
      have a := linear l w (m+1) 1 (l.length*w+1) h
      rw [hn] at a
      simp only [Nat.one_pow, Nat.mul_one, Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at a
      have ht : cost l = 0 := by
        by_cases hz : cost l = 0
        · exact hz
        have hk : 1 ≤ (m+1+1)*cost l := Nat.mul_pos (by omega) (by omega)
        have hx : 1 ≤ (l.length*w+1)^m := Nat.pow_pos (by omega)
        rw [Nat.pow_succ] at a
        have c := Nat.mul_le_mul hk (Nat.mul_le_mul_right (l.length*w+1) hx)
        omega
      simp [ht]
  have a := linear l w m (mass l) (cost l) h
  apply Nat.le_of_mul_le_mul_left (c := mass l) _ (by omega)
  simp only [Nat.pow_succ] at a ⊢
  grind
end HilbertQuarter.Frames
