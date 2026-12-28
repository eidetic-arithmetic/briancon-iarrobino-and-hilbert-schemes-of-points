import SchemePieces
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Summing branch costs across subdivisions and positions

A common time denominator expresses the intersection terms as inner
products. The single-branch fees occupy separate coordinates.
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Branch
variable {I : Type} [Fintype I] [DecidableEq I]

def sqMass (σ : I → Slope) (side : I → Bool) (s : Finset I) :=
  ∑ i ∈ s, (2 * (σ i).fee + ∑ j ∈ s, if side i = side j then (σ i).hit (σ j) else 0)

def mass (σ : I → Slope) (side : I → Bool) (s : Finset I) : ℝ :=
  Real.sqrt (sqMass σ side s : ℝ)

omit [DecidableEq I] in
theorem total_eq (σ : I → Slope) (side : I → Bool) :
    total σ side = sqMass σ side univ := by
  simp only [total,score,sum_add_distrib,group,sqMass]
  rw [add_add_add_comm]
  congr 1
  · simp only [sum_filter]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases side i <;> simp
  · simp only [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases h : side i <;> simp

variable (σ : I → Slope) (side : I → Bool)

def denom : ℕ := ∏ i, (σ i).d

omit [DecidableEq I] in
theorem denom_pos : 0 < denom σ :=
  prod_pos fun i _ => (σ i).hd

def cutoff (i : I) : ℕ := denom σ / (σ i).d * (σ i).a

omit [DecidableEq I] in
theorem cutoff_mul (i : I) : cutoff σ i * (σ i).d = denom σ * (σ i).a := by
  unfold cutoff denom
  rw [Nat.mul_right_comm, Nat.div_mul_cancel (dvd_prod_of_mem (fun j => (σ j).d) (mem_univ i))]

def timeCount : ℕ := ∑ i, cutoff σ i

omit [DecidableEq I] in
theorem cutoff_le (i : I) : cutoff σ i ≤ timeCount σ :=
  single_le_sum (fun j _ => Nat.zero_le (cutoff σ j)) (mem_univ i)

abbrev Coord := (Bool × Fin (timeCount σ)) ⊕ I

def atom (i : I) : Coord σ → ℝ
  | .inl (b,t) => if side i = b ∧ t.val < cutoff σ i then
      (σ i).d / Real.sqrt (denom σ : ℝ) else 0
  | .inr j => if i = j then Real.sqrt (2 * ((σ i).fee : ℝ)) else 0

omit [DecidableEq I] in
theorem cutoff_min (i j : I) :
    min (cutoff σ i) (cutoff σ j) * ((σ i).d * (σ j).d) =
      denom σ * (σ i).hit (σ j) := by
  have h1 : cutoff σ i * ((σ i).d * (σ j).d) = denom σ * ((σ i).a * (σ j).d) := by
    rw [← Nat.mul_assoc, cutoff_mul, Nat.mul_assoc]
  have h2 : cutoff σ j * ((σ i).d * (σ j).d) = denom σ * ((σ i).d * (σ j).a) := by
    rw [Nat.mul_comm (σ i).d, ← Nat.mul_assoc, cutoff_mul, Nat.mul_assoc, Nat.mul_comm (σ j).a]
  unfold Slope.hit
  rcases le_total (cutoff σ i) (cutoff σ j) with h | h
  · have he : (σ i).a * (σ j).d ≤ (σ i).d * (σ j).a :=
      (Nat.le_of_mul_le_mul_left (by
        rw [← h1,← h2]
        exact Nat.mul_le_mul_right _ h) (denom_pos σ))
    rw [min_eq_left h,min_eq_left he,h1]
  · have he : (σ i).d * (σ j).a ≤ (σ i).a * (σ j).d :=
      (Nat.le_of_mul_le_mul_left (by
        rw [← h2,← h1]
        exact Nat.mul_le_mul_right _ h) (denom_pos σ))
    rw [min_eq_right h,min_eq_right he,h2]

theorem count_times {M a b : ℕ} (ha : a ≤ M) :
    (univ.filter (fun t : Fin M => t.val < a ∧ t.val < b)).card = min a b := by
  rw [← Fintype.card_coe]
  let f : {t : Fin M // t ∈ univ.filter (fun t : Fin M => t.val < a ∧ t.val < b)} ≃
      Fin (min a b) :=
    { toFun := fun t => ⟨t.val.val, lt_min ((mem_filter.mp t.property).2.1)
          ((mem_filter.mp t.property).2.2)⟩
      invFun := fun t => ⟨⟨t.val,t.isLt.trans_le ((min_le_left _ _).trans ha)⟩,
        mem_filter.mpr ⟨mem_univ _,t.isLt.trans_le (min_le_left _ _),
          t.isLt.trans_le (min_le_right _ _)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr f,Fintype.card_fin]

theorem time_dot (i j : I) :
    (∑ z : Bool × Fin (timeCount σ),
      atom σ side i (.inl z) * atom σ side j (.inl z)) =
      if side i = side j then ((σ i).hit (σ j) : ℝ) else 0 := by
  have hp : 0 < (denom σ : ℝ) := by exact_mod_cast denom_pos σ
  have hr := Real.sq_sqrt hp.le
  by_cases h : side i = side j
  · rw [ite_eq_left h,Fintype.sum_prod_type]
    simp only [atom,← h,ite_mul,mul_ite,mul_zero,zero_mul,← ite_and]
    have he (b : Bool) : (∑ t : Fin (timeCount σ),
        if (side i = b ∧ t.val < cutoff σ j) ∧ side i = b ∧ t.val < cutoff σ i then
          ((σ i).d : ℝ) / Real.sqrt (denom σ) * (((σ j).d : ℝ) / Real.sqrt (denom σ))
        else 0) =
        if side i = b then (((min (cutoff σ i) (cutoff σ j) : ℕ) : ℝ) *
          (((σ i).d : ℝ) / Real.sqrt (denom σ) * (((σ j).d : ℝ) / Real.sqrt (denom σ)))) else 0 := by
      by_cases hh : side i = b
      · simp only [hh,true_and,ite_true,and_comm,← sum_filter,sum_const,nsmul_eq_mul,
          count_times (cutoff_le σ i)]
      · simp [hh]
    simp_rw [he]
    rw [Fintype.sum_ite_eq,div_mul_div_comm,← pow_two,hr,← mul_div_assoc]
    apply (div_eq_iff hp.ne').2
    exact_mod_cast (cutoff_min σ i j).trans (Nat.mul_comm _ _)
  · rw [ite_eq_right h]
    apply sum_eq_zero
    rintro ⟨b,t⟩ _
    have he : ¬ ((side i = b ∧ t.val < cutoff σ i) ∧ side j = b ∧ t.val < cutoff σ j) :=
      fun e => h (e.1.1.trans e.2.1.symm)
    by_cases h1 : side i = b ∧ t.val < cutoff σ i
    · have h2 : ¬(side j = b ∧ t.val < cutoff σ j) := fun e => he ⟨h1,e⟩
      simp [atom,h2]
    · simp [atom,h1]

theorem fee_dot (i j : I) :
    (∑ z : I, atom σ side i (.inr z) * atom σ side j (.inr z)) =
      if i = j then (2 * ((σ i).fee : ℝ)) else 0 := by
  simp only [atom,ite_mul,zero_mul,Fintype.sum_ite_eq,mul_ite,mul_zero]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    rw [← pow_two,Real.sq_sqrt (by positivity)]
  simp [h]

def vector (s : Finset I) : Coord σ → ℝ :=
  fun z => ∑ i ∈ s, atom σ side i z

theorem squared (s : Finset I) :
    (∑ z : Coord σ, (vector σ side s z)^2) = (sqMass σ side s : ℝ) := by
  simp only [vector,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Coord σ)))]
  simp_rw [Fintype.sum_sum_type,time_dot,fee_dot]
  unfold sqMass
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ite,Nat.cast_zero]
  apply sum_congr rfl
  intro i hi
  rw [sum_add_distrib,add_comm]
  simp [hi,eq_comm, Slope.symm (σ i)]

theorem triangle {J : Type} [Fintype J] [DecidableEq J] (s : Finset I) (g : I → J) :
    mass σ side s ≤ ∑ j, mass σ side (s.filter fun i => g i = j) := by
  let part := fun j => s.filter fun i => g i = j
  have hv (z : Coord σ) : vector σ side s z = ∑ j, vector σ side (part j) z := by
    simp only [vector,part,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (Fintype.sum_ite_eq (g i) fun _ => atom σ side i z).symm
  have hbound (i j : J) :
      (∑ z : Coord σ, vector σ side (part i) z * vector σ side (part j) z) ≤
        mass σ side (part i) * mass σ side (part j) := by
    have h := sum_mul_sq_le_sq_mul_sq univ (vector σ side (part i)) (vector σ side (part j))
    rw [squared,squared] at h
    have hpos : 0 ≤ mass σ side (part i) * mass σ side (part j) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have he : (mass σ side (part i) * mass σ side (part j))^2 =
        (sqMass σ side (part i) : ℝ) * (sqMass σ side (part j) : ℝ) := by
      unfold mass
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [← he] at h
    nlinarith only [h,hpos,sq_nonneg ((∑ z : Coord σ,
      vector σ side (part i) z * vector σ side (part j) z) -
          mass σ side (part i) * mass σ side (part j))]
  change Real.sqrt (sqMass σ side s : ℝ) ≤ _
  apply Real.sqrt_le_iff.mpr
  refine ⟨sum_nonneg (fun _ _ => Real.sqrt_nonneg _),?_⟩
  rw [← squared]
  simp only [hv,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Coord σ)))]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => hbound j i


omit [Fintype I] [DecidableEq I] in
theorem mass_reindex {J : Type} [Fintype J] (s : Finset I)
    (f : J ≃ s) (a : J → Slope) (b : J → Bool)
    (ha : ∀ j, σ (f j).val = a j) (hb : ∀ j, side (f j).val = b j) :
    mass σ side s = mass a b univ := by
  unfold mass sqMass
  congr 2
  let F := fun i => 2*(σ i).fee + ∑ j ∈ s, if side i = side j then (σ i).hit (σ j) else 0
  change ∑ i ∈ s, F i = _
  rw [← sum_finset_coe F s]
  refine (f.sum_comp (fun i => F i.val)).symm.trans ?_
  apply sum_congr rfl
  intro j _
  unfold F
  rw [← sum_finset_coe _ s]
  refine congrArg (2 * (σ (f j).val).fee + ·) ((f.sum_comp
    (fun i => if side (f j).val = side i.val then (σ (f j).val).hit (σ i.val) else 0)).symm) |>.trans ?_
  simp_rw [ha,hb]

end HilbertQuarter.Mesh
