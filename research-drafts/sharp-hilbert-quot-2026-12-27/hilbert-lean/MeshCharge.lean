import MeshGrid
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Charging the minimum of the two supporting prices
-/
noncomputable section
namespace HilbertQuarter.MeshCharge
open Finset Dual Prices
open scoped BigOperators

abbrev Grid (p q N : ℕ) := Fin p ⊕ Fin q → Fin N

def X {p q N : ℕ} (u : Grid p q N) : ℝ := ∑ i : Fin p, (((u (.inl i)).val : ℝ)+1)

def Y {p q N : ℕ} (u : Grid p q N) : ℝ := ∑ i : Fin q, (((u (.inr i)).val : ℝ)+1)

def volume {p q N : ℕ} (D : Finset (Grid p q N)) (A B : Grid p q N → ℕ) (d : ℕ) : ℝ :=
  (∑ u ∈ D, (X u*A u + Y u*B u)) / d

def oracle {p q N : ℕ} (D : Finset (Grid p q N)) (A B : Grid p q N → ℕ)
    (T : ℕ) (z : Plan) : ℝ :=
  ∑ u ∈ D, (↑(min (F T z (A u)) (G T z (B u))) : ℝ)

private def cost (x : ℝ) (s : List ℕ) : ℝ := (s.map fun a : ℕ => x/(a : ℝ)).sum

private def residual (x y : ℝ) : List ℕ → List ℕ → ℝ
  | a::s,b::t => max 0 (1 - (x/a + y/b)) + residual x y s t
  | _,_ => 0

private theorem residual_nonneg (x y : ℝ) (s t : List ℕ) : 0 ≤ residual x y s t := by
  induction s generalizing t with
  | nil => simp [residual]
  | cons a s ih =>
    cases t with
    | nil => simp [residual]
    | cons b t => exact add_nonneg (le_max_left _ _) (ih t)

private theorem amortize (x y : ℝ) (s t : List ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (min s.length t.length : ℕ) ≤ cost x s + cost y t + residual x y s t := by
  induction s generalizing t with
  | nil =>
    simpa [cost,residual] using (show 0 ≤ cost y t from List.sum_nonneg (by
      intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; positivity))
  | cons a s ih =>
    cases t with
    | nil =>
      simpa [cost,residual] using (show 0 ≤ cost x (a::s) from List.sum_nonneg (by
        intro c hc; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc; positivity))
    | cons b t =>
      have ht := ih t
      simp only [List.length_cons,
        show min (s.length+1) (t.length+1) = min s.length t.length+1 by omega,
        Nat.cast_add,Nat.cast_one,residual,cost,List.map_cons,List.sum_cons]
      have hb := le_max_right 0 (1 - (x/(a : ℝ) + y/(b : ℝ)))
      unfold cost at ht
      linarith only [ht,hb]

private theorem cost_tickets (x : ℝ) (hx : 0 ≤ x) (f : Trace) (T : ℕ) :
    cost x (tickets f T) ≤ x*T := by
  induction T with
  | zero => simp [tickets,cost]
  | succ T ih =>
    have hr : cost x (List.replicate (f T) (f T)) ≤ x := by
      simp only [cost,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
      by_cases ht : f T = 0
      · simpa [ht] using hx
      have ht' : (f T : ℝ) ≠ 0 := by exact_mod_cast ht
      exact le_of_eq (by field_simp)
    rw [tickets,Nat.cast_succ,mul_add,mul_one]
    unfold cost at *
    rw [List.map_append,List.sum_append]
    exact add_le_add ih hr

private theorem residual_mono (x y : ℝ) (s t : List ℕ) (a b : ℕ) :
    residual x y (s.take a) (t.take b) ≤ residual x y s t := by
  induction s generalizing t a b with
  | nil => simp [residual]
  | cons z s ih =>
    cases t with
    | nil => cases a <;> simp [residual]
    | cons w t =>
      cases a with
      | zero => exact residual_nonneg x y _ _
      | succ a =>
        cases b with
        | zero => cases s <;> exact residual_nonneg x y _ _
        | succ b =>
          simp only [List.take_succ_cons,residual]
          exact add_le_add (le_refl _) (ih t a b)

private theorem one_charge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (T : ℕ) (z : Plan) (a b : ℕ) :
    (min (F T z a) (G T z b) : ℕ) ≤
      x*a + y*b + residual x y (tickets (left z) T) (tickets (right z) T) := by
  have h := amortize x y (tickets (left z) (min T a)) (tickets (right z) (min T b)) hx hy
  rw [length_tickets_cut,length_tickets_cut] at h
  refine h.trans (add_le_add ?_ ?_)
  · refine add_le_add ((cost_tickets x hx _ _).trans ?_) ((cost_tickets y hy _ _).trans ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.min_le_right T a) hx
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.min_le_right T b) hy
  · rw [← take_tickets_cut,← take_tickets_cut]
    exact residual_mono _ _ _ _ _ _

private theorem positive_tickets (f : Trace) (T : ℕ) : ∀ a ∈ tickets f T, 0 < a := by
  induction T with
  | zero => simp [tickets]
  | succ T ih =>
    intro a ha
    rw [tickets,List.mem_append,List.mem_replicate] at ha
    rcases ha with ha | ⟨h,rfl⟩
    · exact ih a ha
    · omega

private theorem ticket {p q N a b : ℕ} {c : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    (↑(p+q+1).factorial : ℝ)*c^(p+q) *
      (∑ u : Grid p q N, max 0 (1 - (c*X u/a + c*Y u/b))) ≤ (a : ℝ)^p*(b : ℝ)^q := by
  let w : Fin p ⊕ Fin q → ℝ := Sum.elim (fun _ => c/a) (fun _ => c/b)
  have hw : ∀ i, 0 ≤ w i := by
    intro i; cases i <;> dsimp [w] <;> positivity
  have ht := MeshGrid.simplex N w hw 1
  have hn : (0 : ℝ) ≤ 1 := by norm_num
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,max_eq_right hn,one_pow] at ht
  have hprod : ∏ i, w i = (c/a)^p*(c/b)^q := by
    rw [Fintype.prod_sum_type]
    simp [w,div_pow]
  have hsum (u : Grid p q N) : ∑ i, w i*((u i).val+1 : ℝ) = c*X u/a + c*Y u/b := by
    rw [Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,X,Y]
    ring
  simp_rw [hprod,hsum] at ht
  have h := mul_le_mul_of_nonneg_right ht (show 0 ≤ (a : ℝ)^p*(b : ℝ)^q by positivity)
  rw [one_mul] at h
  refine (le_of_eq ?_).trans h
  rw [pow_add c,div_pow,div_pow]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  field_simp
  exact Finset.sum_congr rfl (fun x _ => by rw [mul_comm (X x) (b : ℝ)])

private theorem sum_charge {p q N : ℕ} {c : ℝ} (hc : 0 < c) (s t : List ℕ)
    (hs : ∀ a ∈ s, 0 < a) (ht : ∀ b ∈ t, 0 < b) :
    (↑(p+q+1).factorial : ℝ)*c^(p+q) *
      (∑ u : Grid p q N, residual (c*X u) (c*Y u) s t) ≤ (score p q s t : ℝ) := by
  induction s generalizing t with
  | nil => simp [residual,score]
  | cons a s ih =>
    cases t with
    | nil => simp [residual,score]
    | cons b t =>
      simp only [residual,score,Finset.sum_add_distrib,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,mul_add]
      exact add_le_add (ticket hc (hs a (by simp)) (ht b (by simp)))
        (ih t (fun c hc => hs c (by simp [hc])) (fun c hc => ht c (by simp [hc])))

/-- Charge the linear support value once over occupied points. The
remaining positive charge is bounded by the common ticket score. -/
theorem oracle_bound {p q N d T : ℕ} (D : Finset (Grid p q N))
    (A B : Grid p q N → ℕ) (z : Plan) {k : ℝ} (hk : 0 < k) (hd : 0 < d) :
    oracle D A B T z ≤ k * volume D A B d +
      ((d : ℝ)/k)^(p+q) * (score p q (tickets (left z) T) (tickets (right z) T) : ℝ) /
        (↑(p+q+1).factorial : ℝ) := by
  let c := k/(d : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  let a := tickets (left z) T
  let b := tickets (right z) T
  have hD : oracle D A B T z ≤ k * volume D A B d +
      ∑ u ∈ D, residual (c*X u) (c*Y u) a b := by
    have he : k * volume D A B d = ∑ u ∈ D, ((c*X u)*A u + (c*Y u)*B u) := by
      rw [volume,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by dsimp [c]; ring)
    rw [oracle,he,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    exact one_charge _ _ (mul_nonneg hc.le (by unfold X; positivity))
      (mul_nonneg hc.le (by unfold Y; positivity)) T z (A u) (B u)
  apply hD.trans
  apply add_le_add (le_refl _)
  apply (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => residual_nonneg _ _ _ _)).trans
  have hp : 0 < (↑(p+q+1).factorial : ℝ)*c^(p+q) := by positivity
  have hs := sum_charge (p := p) (q := q) (N := N) hc a b
    (positive_tickets (left z) T) (positive_tickets (right z) T)
  rw [show ((d : ℝ)/k)^(p+q)*(score p q a b : ℝ)/(↑(p+q+1).factorial : ℝ) =
      (score p q a b : ℝ) / ((↑(p+q+1).factorial : ℝ)*c^(p+q)) by
      rw [div_pow,div_eq_div_iff (by positivity) hp.ne']
      dsimp only [c]
      rw [div_pow]
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
      field_simp]
  exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hs)

end HilbertQuarter.MeshCharge
