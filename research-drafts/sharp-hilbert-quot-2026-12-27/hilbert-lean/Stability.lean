import Limits

namespace HilbertQuarter.Stability
open Aggregate

theorem ratio_sum {L : List Point} {P : Point}
    (hratio : ∀ Q ∈ L, y Q * v P ≤ y P * v Q) :
    (L.map y).sum * v P ≤ y P * (L.map v).sum := by
  have hcross := Support.cross_sum (L.map pair) (v P) (y P) (by
    intro q hq
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hq
    exact hratio Q hQ)
  simp only [Support.mass, Support.volume, List.map_map, Function.comp_def,
    pair] at hcross
  exact hcross

/-- The maximum-ratio point controls the full contribution before the final
power bound is relaxed to the total volume. -/
theorem pivot_bound {L : List Point} {e w m d : Nat}
    (hm : 1 ≤ m) (ok : ∀ P ∈ L, valid P e w m d)
    {P : Point} (hP : P ∈ L)
    (hratio : ∀ Q ∈ L, y Q * v P ≤ y P * v Q) :
    (d * (L.map y).sum)^(m+1) ≤
      (e*w)^2 * (v P)^(m-1) * (L.map v).sum^(m+1) := by
  have hcross := ratio_sum hratio
  have hscaled := Nat.mul_le_mul_left d hcross
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hscaled
  have hpow := Nat.pow_le_pow_left hscaled (m+1)
  rw [Nat.mul_pow, Nat.mul_pow (d * y P)] at hpow
  have hlocal := local_bound (ok P hP)
  rw [show 2*m = (m-1)+(m+1) by omega, Nat.pow_add (v P)] at hlocal
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (ok P hP).1 (n := m+1))
  exact Nat.le_trans hpow (by
    calc
      (d*y P)^(m+1) * (L.map v).sum^(m+1) ≤
          ((e*w)^2 * ((v P)^(m-1) * (v P)^(m+1))) *
            (L.map v).sum^(m+1) := Nat.mul_le_mul_right _ hlocal
      _ = (e*w)^2 * (v P)^(m-1) * (L.map v).sum^(m+1) *
            (v P)^(m+1) := by ac_rfl)


/-- If the lifted contribution is at least the fraction `a / b` of its
global ceiling, one support carries at least this fraction of both volume
and contribution and reaches the same fraction of its own local ceiling.
The three conclusions use the same maximum-ratio point. -/
theorem support_near_equality {L : List Point} {e w m d a b : Nat}
    (hne : L ≠ []) (hm : 2 ≤ m) (hw : 0 < e*w)
    (ok : ∀ P ∈ L, valid P e w m d)
    (near : a * ((e*w)^2 * (L.map v).sum^(2*m)) ≤
      b * (d * (L.map y).sum)^(m+1)) :
    ∃ P ∈ L, (∀ Q ∈ L, y Q * v P ≤ y P * v Q) ∧
      a * (L.map v).sum ≤ b * v P ∧
      a * (L.map y).sum ≤ b * y P ∧
      a * ((e*w)^2 * (v P)^(2*m)) ≤ b * (d*y P)^(m+1) := by
  have hpairs : L.map pair ≠ [] := by simpa
  have hpos : ∀ p ∈ L.map pair, 0 < p.1 := by
    intro q hq
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hq
    exact (ok Q hQ).1
  obtain ⟨u, z, hmem, hratio⟩ := Support.pivot (L.map pair) hpairs hpos
  obtain ⟨P, hP, heq⟩ := List.mem_map.mp hmem
  obtain ⟨ev, ey⟩ := Prod.mk.inj heq
  change v P = u at ev
  change y P = z at ey
  subst u
  subst z
  have hratio' : ∀ Q ∈ L, y Q * v P ≤ y P * v Q := by
    intro Q hQ
    exact hratio (pair Q) (List.mem_map.mpr ⟨Q,hQ,rfl⟩)
  refine ⟨P,hP,hratio',?_⟩
  let V := (L.map v).sum
  let Y := (L.map y).sum
  let C := (e*w)^2
  have hle : v P ≤ V :=
    Support.member_le_sum _ _ (List.mem_map.mpr ⟨P,hP,rfl⟩)
  have hV : 0 < V := Nat.lt_of_lt_of_le (ok P hP).1 hle
  have hC : 0 < C := Nat.pow_pos hw
  have hpivot : (d*Y)^(m+1) ≤ C * (v P)^(m-1) * V^(m+1) :=
    pivot_bound (by omega) ok hP hratio'
  have hlinear : (d*Y)^(m+1) * V ≤ (C * V^(2*m)) * v P := by
    calc
      (d*Y)^(m+1) * V ≤ (C * (v P)^(m-1) * V^(m+1)) * V :=
        Nat.mul_le_mul_right _ hpivot
      _ = (C * (v P)^(m-2) * V^(m+1+1)) * v P := by
        rw [Nat.pow_succ V (m+1), show m-1 = (m-2)+1 by omega, Nat.pow_succ (v P)]
        ac_rfl
      _ ≤ (C * V^(m-2) * V^(m+1+1)) * v P :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)))
      _ = (C * V^(2*m)) * v P := by
        rw [Nat.mul_assoc C, ← Nat.pow_add, show m-2+(m+1+1) = 2*m by omega]
  have hvolume : a * V ≤ b * v P := by
    apply Nat.le_of_mul_le_mul_left (c := C * V^(2*m)) _ (Nat.mul_pos hC (Nat.pow_pos hV))
    calc
      (C * V^(2*m)) * (a * V) = (a * (C * V^(2*m))) * V := by ac_rfl
      _ ≤ (b * (d*Y)^(m+1)) * V := Nat.mul_le_mul_right _ near
      _ = b * ((d*Y)^(m+1) * V) := by ac_rfl
      _ ≤ b * ((C * V^(2*m)) * v P) := Nat.mul_le_mul_left _ hlinear
      _ = (C * V^(2*m)) * (b * v P) := by ac_rfl
  have hcross : Y * v P ≤ y P * V := ratio_sum hratio'
  refine ⟨hvolume, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hV
    calc
      (a * Y) * V = Y * (a * V) := by ac_rfl
      _ ≤ Y * (b * v P) := Nat.mul_le_mul_left _ hvolume
      _ = b * (Y * v P) := by ac_rfl
      _ ≤ b * (y P * V) := Nat.mul_le_mul_left _ hcross
      _ = (b * y P) * V := by ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hV (n := m+1))
    have hscaled := Nat.mul_le_mul_left d hcross
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hscaled
    have hpow := Nat.pow_le_pow_left hscaled (m+1)
    rw [Nat.mul_pow, Nat.mul_pow (d*y P)] at hpow
    calc
      (a * (C * (v P)^(2*m))) * V^(m+1) ≤
          (a * (C * V^(2*m))) * (v P)^(m+1) := by
        rw [show 2*m = (m-1)+(m+1) by omega, Nat.pow_add (v P) (m-1) (m+1), Nat.pow_add V (m-1) (m+1)]
        calc
          (a * (C * ((v P)^(m-1) * (v P)^(m+1)))) * V^(m+1) =
              (a * (C * (v P)^(m-1))) * ((v P)^(m+1) * V^(m+1)) := by ac_rfl
          _ ≤ (a * (C * V^(m-1))) * ((v P)^(m+1) * V^(m+1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left hle _)))
          _ = (a * (C * (V^(m-1) * V^(m+1)))) * (v P)^(m+1) := by ac_rfl
      _ ≤ (b * (d*Y)^(m+1)) * (v P)^(m+1) := Nat.mul_le_mul_right _ near
      _ = b * ((d*Y)^(m+1) * (v P)^(m+1)) := by ac_rfl
      _ ≤ b * ((d*y P)^(m+1) * V^(m+1)) := Nat.mul_le_mul_left _ hpow
      _ = (b * (d*y P)^(m+1)) * V^(m+1) := by ac_rfl

/-- Transfer near equality against the coefficient in the dimension estimate
to the exact support bound of the certificate. The hypothesis measures the
contribution after overhead has been deducted. -/
theorem certificate_support {m A B k e n dim a b : Nat}
    (c : Limits.Certificate m A B k e n dim)
    (hm : 2 ≤ m) (hB : 0 < B) (hn : 0 < n) (hw : 0 < e*c.w)
    (near : a * (A * Limits.scale m e n) ≤
      b * (B * (c.points.map y).sum^(m+1))) :
    ∃ P ∈ c.points, (∀ Q ∈ c.points, y Q * v P ≤ y P * v Q) ∧
      a * n ≤ b * v P ∧
      a * (c.points.map y).sum ≤ b * y P ∧
      a * ((e*c.w)^2 * (v P)^(2*m)) ≤ b * (c.d*y P)^(m+1) := by
  have hne : c.points ≠ [] := by
    intro h
    have ht := c.total
    simp [h] at ht
    omega
  have hscaled :
      a * ((e*c.w)^2 * (c.points.map v).sum^(2*m)) ≤
        b * (c.d * (c.points.map y).sum)^(m+1) := by
    rw [c.total]
    apply Nat.le_of_mul_le_mul_left (c := B) _ hB
    have hcoef := Nat.mul_le_mul_left (a * Limits.scale m e n) c.coefficient
    have hnear := Nat.mul_le_mul_left (c.d^(m+1)) near
    calc
      B * (a * ((e*c.w)^2 * n^(2*m))) =
          (a * Limits.scale m e n) * (B * c.w^2) := by
        rw [Nat.mul_pow, Limits.scale]
        ac_rfl
      _ ≤ (a * Limits.scale m e n) * (A * c.d^(m+1)) := hcoef
      _ = c.d^(m+1) * (a * (A * Limits.scale m e n)) := by ac_rfl
      _ ≤ c.d^(m+1) * (b * (B * (c.points.map y).sum^(m+1))) := hnear
      _ = B * (b * (c.d * (c.points.map y).sum)^(m+1)) := by
        rw [Nat.mul_pow]
        ac_rfl
  simpa only [c.total] using support_near_equality hne hm hw c.budgets hscaled

/-- If the raw dimension reaches the fraction `a / b` of the powered
benchmark, the certificate loses at most `1 / t` of that dimension to
overhead, whenever `b * t^(m+1) ≤ a * k^(m+1)`. -/
theorem certificate_net_near_equality {m A B k e n dim a b t : Nat}
    (c : Limits.Certificate m A B k e n dim) (ha : 0 < a) (hB : 0 < B)
    (hk : 0 < k)
    (tol : b * t^(m+1) ≤ a * k^(m+1))
    (near : a * (A * Limits.scale m e n) ≤ b * (B * dim^(m+1))) :
    ((t-1)^(m+1)*a) * (A * Limits.scale m e n) ≤
      (t^(m+1)*b) * (B * (c.points.map y).sum^(m+1)) := by
  let r := m+1
  let Y := (c.points.map y).sum
  let E := dim-Y
  have herror : t*E ≤ dim := by
    apply (Nat.pow_le_pow_iff_left (n := r) (by dsimp [r]; omega)).mp
    apply Nat.le_of_mul_le_mul_left (c := a * B * k^r) _
      (Nat.mul_pos (Nat.mul_pos ha hB) (Nat.pow_pos hk))
    rw [Nat.mul_pow]
    calc
      (a * B * k^r) * (t^r * E^r) = t^r * (a * (B * ((k*E)^r))) := by
        rw [Nat.mul_pow]
        ac_rfl
      _ ≤ t^r * (a * (A * Limits.scale m e n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c.loss)
      _ ≤ t^r * (b * (B * dim^r)) := Nat.mul_le_mul_left _ near
      _ = (b * t^r) * (B * dim^r) := by ac_rfl
      _ ≤ (a * k^r) * (B * dim^r) := Nat.mul_le_mul_right _ tol
      _ = (a * B * k^r) * dim^r := by ac_rfl
  have hy : (t-1)*dim ≤ t*Y := by
    have hh := Nat.mul_le_mul_left t (show dim ≤ Y+E by dsimp [E]; omega)
    rw [Nat.mul_add] at hh
    by_cases ht : t = 0
    · simp [ht]
    · have heq : t*dim = (t-1)*dim + dim := by
        calc
          t * dim = ((t-1)+1) * dim := by
            rw [Nat.sub_add_cancel (show 1 ≤ t by omega)]
          _ = (t-1)*dim + dim := by rw [Nat.add_mul, Nat.one_mul]
      omega
  have hpow := Nat.pow_le_pow_left hy r
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  calc
    ((t-1)^r*a) * (A * Limits.scale m e n) =
        (t-1)^r * (a * (A * Limits.scale m e n)) := by ac_rfl
    _ ≤ (t-1)^r * (b * (B * dim^r)) := Nat.mul_le_mul_left _ near
    _ = (b * B) * ((t-1)^r * dim^r) := by ac_rfl
    _ ≤ (b * B) * (t^r * Y^r) := Nat.mul_le_mul_left _ hpow
    _ = (t^r*b) * (B * Y^r) := by ac_rfl

/-- A raw near-optimal dimension certificate concentrates on one support,
with an explicit attenuation from the overhead tolerance. -/
theorem certificate_dimension_support {m A B k e n dim a b t : Nat}
    (c : Limits.Certificate m A B k e n dim)
    (hm : 2 ≤ m) (ha : 0 < a) (hB : 0 < B) (hk : 0 < k)
    (hn : 0 < n) (hw : 0 < e*c.w)
    (tol : b * t^(m+1) ≤ a * k^(m+1))
    (near : a * (A * Limits.scale m e n) ≤ b * (B * dim^(m+1))) :
    ∃ P ∈ c.points, (∀ Q ∈ c.points, y Q * v P ≤ y P * v Q) ∧
      ((t-1)^(m+1)*a) * n ≤ (t^(m+1)*b) * v P ∧
      ((t-1)^(m+1)*a) * (c.points.map y).sum ≤ (t^(m+1)*b) * y P ∧
      ((t-1)^(m+1)*a) * ((e*c.w)^2 * (v P)^(2*m)) ≤
        (t^(m+1)*b) * (c.d*y P)^(m+1) :=
  certificate_support c hm hB hn hw (certificate_net_near_equality c ha hB hk tol near)

end HilbertQuarter.Stability
