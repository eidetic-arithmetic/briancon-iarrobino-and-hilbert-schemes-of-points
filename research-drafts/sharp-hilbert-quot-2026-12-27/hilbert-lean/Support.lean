import Std

namespace HilbertQuarter.Support

/-- Total volume on a finite support. -/
def volume (S : List (Nat × Nat)) : Nat := (S.map Prod.fst).sum
/-- Total normalized contribution on a finite support. -/
def mass (S : List (Nat × Nat)) : Nat := (S.map Prod.snd).sum


theorem member_le_sum : ∀ L : List Nat, ∀ a, a ∈ L → a ≤ L.sum := by
  intro L
  induction L with
  | nil => simp
  | cons b L ih =>
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp
      · have h := ih a ha
        simp only [List.sum_cons]
        omega

/-- A distinguished point of maximum normalized ratio, stated without division. -/
def MaxRatio (S : List (Nat × Nat)) (v₀ y₀ : Nat) : Prop :=
  (v₀, y₀) ∈ S ∧ ∀ p ∈ S, p.2 * v₀ ≤ y₀ * p.1

theorem cross_sum (S : List (Nat × Nat)) (v₀ y₀ : Nat)
    (hmax : ∀ p ∈ S, p.2 * v₀ ≤ y₀ * p.1) :
    mass S * v₀ ≤ y₀ * volume S := by
  induction S with
  | nil => simp [mass, volume]
  | cons p S ih =>
      change (p.2 + mass S) * v₀ ≤ y₀ * (p.1 + volume S)
      have hp := hmax p (by simp)
      have ht := ih (by
        intro q hq
        exact hmax q (by simp [hq]))
      calc
        (p.2 + mass S) * v₀ = p.2 * v₀ + mass S * v₀ := by simp [Nat.add_mul]
        _ ≤ y₀ * p.1 + y₀ * volume S := Nat.add_le_add hp ht
        _ = y₀ * (p.1 + volume S) := by simp [Nat.mul_add]

/-- Raise the max-ratio comparison to the exact integral exponent. -/
theorem normalized_power_product {S : List (Nat × Nat)} {r m v₀ y₀ : Nat}
    (_hr : 0 < r) (hd : r ≤ 2*m) (_hv : 0 < v₀)
    (hmax : MaxRatio S v₀ y₀)
    (hlocal : ∀ p ∈ S, p.2 ^ r ≤ p.1 ^ (2*m)) :
    mass S ^ r * v₀ ^ r ≤ volume S ^ (2*m) * v₀ ^ r := by
  rcases hmax with ⟨hpivot, hratio⟩
  have hcross := cross_sum S v₀ y₀ hratio
  have hpow := Nat.pow_le_pow_left hcross r
  have hpiv := hlocal (v₀, y₀) hpivot
  have h1 : mass S ^ r * v₀ ^ r ≤ y₀ ^ r * volume S ^ r := by
    simpa [Nat.mul_pow] using hpow
  have h2 : y₀ ^ r * volume S ^ r ≤ v₀ ^ (2*m) * volume S ^ r :=
    Nat.mul_le_mul_right _ hpiv
  have h3 : v₀ ^ (2*m) * volume S ^ r ≤ volume S ^ (2*m) * v₀ ^ r := by
    have hvle : v₀ ≤ volume S := by
      unfold volume
      apply member_le_sum
      rw [List.mem_map]
      exact ⟨(v₀, y₀), hpivot, rfl⟩
    have hpowle : v₀ ^ (2*m-r) ≤ volume S ^ (2*m-r) := Nat.pow_le_pow_left hvle _
    have heq1 : 2*m = r + (2*m-r) := by omega
    have hsub : r + (2*m-r) - r = 2*m-r := by omega
    calc
      v₀ ^ (2*m) * volume S ^ r
          = (v₀ ^ r * v₀ ^ (2*m-r)) * volume S ^ r := by
              rw [heq1, Nat.pow_add, hsub]
      _ ≤ (v₀ ^ r * volume S ^ (2*m-r)) * volume S ^ r := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowle)
      _ = volume S ^ (2*m-r) * volume S ^ r * v₀ ^ r := by ac_rfl
      _ = volume S ^ (2*m) * v₀ ^ r := by
            have heq2 : 2*m-r+r = 2*m := by omega
            rw [← Nat.pow_add, heq2]
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- Sharp finite-support bound, in exact integer powers. -/
theorem sharp_power_bound {S : List (Nat × Nat)} {r m v₀ y₀ : Nat}
    (_hr : 0 < r) (hd : r ≤ 2*m) (hv : 0 < v₀)
    (hmax : MaxRatio S v₀ y₀)
    (hlocal : ∀ p ∈ S, p.2 ^ r ≤ p.1 ^ (2*m)) :
    mass S ^ r ≤ volume S ^ (2*m) := by
  have h := normalized_power_product _hr hd hv hmax hlocal
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos hv)

/-- A quantitative support concentration inequality. If the maximal support
occupies at most `volume - gap`, then the power bound loses at least the
corresponding exact integer amount. -/
theorem concentration_loss {S : List (Nat × Nat)} {r m v₀ y₀ gap : Nat}
    (_hr : 0 < r) (hd : r ≤ 2*m) (_hv : 0 < v₀)
    (hmax : MaxRatio S v₀ y₀)
    (hlocal : ∀ p ∈ S, p.2 ^ r ≤ p.1 ^ (2*m))
    (hgap : gap ≤ volume S - v₀) :
    mass S ^ r * v₀ ^ r ≤ (volume S - gap) ^ (2*m-r) * volume S ^ r * v₀ ^ r := by
  rcases hmax with ⟨hpivot, hratio⟩
  have hcross := cross_sum S v₀ y₀ hratio
  have hpow := Nat.pow_le_pow_left hcross r
  have hpiv := hlocal (v₀, y₀) hpivot
  have h1 : mass S ^ r * v₀ ^ r ≤ y₀ ^ r * volume S ^ r := by
    simpa [Nat.mul_pow] using hpow
  have h2 : y₀ ^ r * volume S ^ r ≤ v₀ ^ (2*m) * volume S ^ r := Nat.mul_le_mul_right _ hpiv
  have h3 : v₀ ^ (2*m) * volume S ^ r ≤ (volume S-gap) ^ (2*m-r) * volume S ^ r * v₀ ^ r := by
    have hvbound : v₀ ≤ volume S := by
      unfold volume
      apply member_le_sum
      rw [List.mem_map]
      exact ⟨(v₀, y₀), hpivot, rfl⟩
    have hadd : gap + v₀ ≤ volume S := (Nat.le_sub_iff_add_le hvbound).mp hgap
    have hgapbound : gap ≤ volume S := Nat.le_trans (Nat.le_add_right _ _) hadd
    have hvle : v₀ ≤ volume S - gap := (Nat.le_sub_iff_add_le hgapbound).mpr (by omega)
    have hpowle : v₀ ^ (2*m-r) ≤ (volume S-gap) ^ (2*m-r) := Nat.pow_le_pow_left hvle _
    have heq : 2*m = r + (2*m-r) := by omega
    have hsub : r + (2*m-r) - r = 2*m-r := by omega
    calc
      v₀ ^ (2*m) * volume S ^ r
          = (v₀ ^ r * v₀ ^ (2*m-r)) * volume S ^ r := by rw [heq, Nat.pow_add, hsub]
      _ ≤ (v₀ ^ r * (volume S-gap) ^ (2*m-r)) * volume S ^ r := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowle)
      _ = (volume S-gap) ^ (2*m-r) * volume S ^ r * v₀ ^ r := by ac_rfl
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

theorem pivot (S : List (Nat × Nat)) (hne : S ≠ [])
    (pos : ∀ p ∈ S, 0 < p.1) : ∃ v y, MaxRatio S v y := by
  induction S with
  | nil => contradiction
  | cons p S ih =>
    by_cases hs : S = []
    · subst S
      exact ⟨p.1,p.2,by simp [MaxRatio]⟩
    obtain ⟨v,y,hm,hx⟩ := ih hs (fun q h => pos q (by simp [h]))
    by_cases a : p.2*v ≤ y*p.1
    · exact ⟨v,y, by simp [hm], by simp [a]; exact fun i j hij => hx (i,j) hij⟩
    refine ⟨p.1,p.2, by simp, ?_⟩
    intro q h
    rcases List.mem_cons.mp h with eq | h
    · subst q; exact Nat.le_refl _
    have hv : 0 < v := pos (v,y) (by simp [hm])
    apply Nat.le_of_mul_le_mul_right _ hv
    have h1 := Nat.mul_le_mul_right p.1 (hx q h)
    have h2 := Nat.mul_le_mul_right q.1 (Nat.le_of_not_ge a)
    grind

theorem concentration (S : List (Nat × Nat)) (r m gap : Nat)
    (hr : 0 < r) (hd : r ≤ 2*m)
    (pos : ∀ p ∈ S, 0 < p.1)
    (localBound : ∀ p ∈ S, p.2 ^ r ≤ p.1 ^ (2*m))
    (small : ∀ p ∈ S, p.1 + gap ≤ volume S) :
    mass S ^ r ≤ (volume S - gap) ^ (2*m-r) * volume S ^ r := by
  by_cases h : S = []
  · subst S; simp [mass, Nat.zero_pow hr]
  obtain ⟨v,y,hm⟩ := pivot S h pos
  have hv : 0 < v := pos (v,y) hm.1
  have hs : v + gap ≤ volume S := small (v,y) hm.1
  exact Nat.le_of_mul_le_mul_right
    (concentration_loss hr hd hv hm localBound (by omega)) (Nat.pow_pos hv)
end HilbertQuarter.Support
