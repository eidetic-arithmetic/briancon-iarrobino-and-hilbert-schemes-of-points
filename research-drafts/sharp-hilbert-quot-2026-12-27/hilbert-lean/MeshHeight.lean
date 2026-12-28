import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stable slopes on a finite uniform refinement

The average drop in each coordinate is a nonnegative martingale on the
refinement tree. A bounded convex price detects variations even when
there is no bound on the finest drops.
-/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped BigOperators Classical
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def avg {α : Type*} [Fintype α] (f : α → R) : R :=
  (∑ a, f a) / Fintype.card α

theorem avg_mono {α : Type*} [Fintype α] {f g : α → R}
    (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

theorem avg_nonneg {α : Type*} [Fintype α] {f : α → R}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun a _ => h a) (by positivity)

@[simp] theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : R) :
    avg (fun _ : α => c) = c := by
  have hc : (Fintype.card α : R) ≠ 0 := by positivity
  simp [avg, hc, mul_div_cancel_left₀]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_sub {α : Type*} [Fintype α] (f g : α → R) :
    avg (fun a => f a - g a) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_add {α : Type*} [Fintype α] (f g : α → R) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_mul {α : Type*} [Fintype α] (c : R) (f : α → R) :
    avg (fun a => c * f a) = c * avg f := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc]
  rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ι → R) :
    avg (fun a => ∑ i, f a i) = ∑ i, avg (fun a => f a i) := by
  simp only [avg, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → R) : avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → R) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
    Finset.sum_mul, mul_inv_rev, mul_assoc]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_snoc {A : Type*} [Fintype A] {j : ℕ} (f : (Fin (j + 1) → A) → R) :
    avg f = avg (fun p : Fin j → A => avg (fun a => f (Fin.snoc p a))) := by
  rw [← avg_equiv ((Equiv.prodComm (Fin j → A) A).trans
    (Fin.snocEquiv (fun _ : Fin (j + 1) => A))) f, avg_prod]
  rfl

theorem le_card_mul_avg {α : Type*} [Fintype α] (f : α → R)
    (h : ∀ a, 0 ≤ f a) (a : α) : f a ≤ Fintype.card α * avg f := by
  have : Nonempty α := ⟨a⟩
  have hc : (Fintype.card α : R) ≠ 0 := by positivity
  rw [avg, mul_div_cancel₀ _ hc]
  exact Finset.single_le_sum (fun b _ => h b) (Finset.mem_univ a)

def price (x : R) : R := x ^ 2 / (1 + x)

def gap (x y : R) : R := (x - y) ^ 2 / ((1 + x) * (1 + y) ^ 2)

theorem price_nonneg {x : R} (hx : 0 ≤ x) : 0 ≤ price x := by
  unfold price
  positivity

theorem price_le {x : R} (hx : 0 ≤ x) : price x ≤ x := by
  unfold price
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

theorem gap_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ gap x y := by
  unfold gap
  positivity

theorem tangent_identity {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap x y = price x - price y - (1 - 1 / (1 + y) ^ 2) * (x - y) := by
  have hx' : (1 + x) ≠ 0 := by positivity
  have hy' : (1 + y) ≠ 0 := by positivity
  unfold gap price
  field_simp
  ring

def detection (B η : R) : R := η ^ 2 / ((1 + B + η) * (1 + B) ^ 2)

theorem detection_pos {B η : R} (hB : 0 < B) (hη : 0 < η) : 0 < detection B η := by
  unfold detection
  positivity

theorem detection_le_gap {x y B η : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (hB : y ≤ B)
    (hη : 0 < η) (hd : η ≤ |x - y|) : detection B η ≤ gap x y := by
  let d := |x - y|
  have hB₀ : 0 ≤ B := hy.trans hB
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hd₁ : η ≤ d := hd
  have hs : x ≤ B + d := by
    have h := le_abs_self (x - y)
    change x - y ≤ d at h
    linarith
  have h₁ : η * (1 + x) ≤ d * (1 + B + η) := calc
    _ ≤ η * (1 + B + d) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hd₁ (show 0 ≤ 1 + B by positivity)]
  have h₂ : η ^ 2 * (1 + x) ≤ d ^ 2 * (1 + B + η) := by
    calc
      _ = η * (η * (1 + x)) := by ring
      _ ≤ d * (d * (1 + B + η)) := by gcongr
      _ = _ := by ring
  unfold detection gap
  rw [← sq_abs (x - y)]
  change _ ≤ d ^ 2 / _
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ = (η ^ 2 * (1 + x)) * (1 + y) ^ 2 := by ring
    _ ≤ (d ^ 2 * (1 + B + η)) * (1 + B) ^ 2 := by gcongr
    _ = _ := by ring

theorem avg_gap {A : Type*} [Fintype A] [Nonempty A] {x : A → R} {y : R}
    (hx : ∀ a, 0 ≤ x a) (hy : 0 ≤ y) (havg : avg x = y) :
    avg (fun a => gap (x a) y) = avg (fun a => price (x a)) - price y := by
  simp_rw [tangent_identity (hx _) hy]
  rw [avg_sub, avg_sub, avg_const, avg_mul, avg_sub, avg_const, havg, sub_self,
    mul_zero, sub_zero]

section Refinement
variable {A ι : Type*} [Fintype A] [Nonempty A] [Fintype ι]

abbrev SlopeFamily (R A ι : Type*) := (j : ℕ) → (Fin j → A) → ι → R

variable (s : SlopeFamily R A ι)

def slopeMass (j : ℕ) : R := avg (fun p => ∑ i, s j p i)

def energy (j : ℕ) : R := avg (fun p => ∑ i, price (s j p i))

def variation (j : ℕ) (p : Fin j → A) : R :=
  ∑ i, avg (fun a => gap (s (j + 1) (Fin.snoc p a) i) (s j p i))

def stable (B η : R) (j : ℕ) (p : Fin j → A) : Prop :=
  (∀ i, s j p i ≤ B) ∧ (∀ (a : A) i, |s (j + 1) (Fin.snoc p a) i - s j p i| ≤ η)

def unstableFraction (B η : R) (j : ℕ) : R :=
  avg (fun p => if stable s B η j p then 0 else 1)

omit [LinearOrder R] [IsStrictOrderedRing R] [Nonempty A] in
theorem slopeMass_const {J : ℕ}
    (hav : ∀ j < J, ∀ p i, avg (fun a => s (j + 1) (Fin.snoc p a) i) = s j p i) :
    ∀ j ≤ J, slopeMass s j = slopeMass s 0 := by
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    rw [← ih (by omega)]
    unfold slopeMass
    rw [avg_snoc]
    simp only [avg_sum, hav _ (by omega : j < J)]

theorem variation_eq {j : ℕ}
    (hs : ∀ j p i, 0 ≤ s j p i)
    (hav : ∀ p i, avg (fun a => s (j + 1) (Fin.snoc p a) i) = s j p i) :
    avg (variation s j) = energy s (j + 1) - energy s j := by
  unfold variation energy
  simp_rw [avg_gap (fun a => hs _ _ _) (hs _ _ _) (hav _ _), Finset.sum_sub_distrib,
    avg_sub]
  rw [avg_snoc (f := fun p => ∑ i, price (s (j + 1) p i))]
  simp_rw [avg_sum]

omit [Nonempty A] in
theorem variation_nonneg (hs : ∀ j p i, 0 ≤ s j p i)
    (j : ℕ) (p : Fin j → A) : 0 ≤ variation s j p :=
  Finset.sum_nonneg fun i _ => avg_nonneg fun a =>
    gap_nonneg (hs (j + 1) (Fin.snoc p a) i) (hs j p i)

omit [Nonempty A] in
theorem unstableFraction_le (hs : ∀ j p i, 0 ≤ s j p i)
    {B η : R} (hB : 0 < B) (hη : 0 < η) (j : ℕ) :
    unstableFraction s B η j ≤
      slopeMass s j / B + (Fintype.card A / detection B η) * avg (variation s j) := by
  have hδ := detection_pos hB hη
  have hmass : ∀ p : Fin j → A, 0 ≤ ∑ i, s j p i :=
    fun p => Finset.sum_nonneg fun i _ => hs j p i
  have hv : ∀ p : Fin j → A, 0 ≤ variation s j p := variation_nonneg s hs j
  have hpoint : ∀ p : Fin j → A, (if stable s B η j p then (0 : R) else 1) ≤
      (∑ i, s j p i) / B + (Fintype.card A / detection B η) * variation s j p := by
    intro p
    have hm' : 0 ≤ (∑ i, s j p i) / B := div_nonneg (hmass p) hB.le
    have hv' : 0 ≤ (Fintype.card A / detection B η) * variation s j p :=
      mul_nonneg (by positivity) (hv p)
    by_cases hst : stable s B η j p
    · simp [hst, add_nonneg hm' hv']
    simp only [hst, ite_false]
    by_cases hb : ∀ i, s j p i ≤ B
    · have hclose : ¬ ∀ (a : A) i, |s (j + 1) (Fin.snoc p a) i - s j p i| ≤ η :=
        fun h => hst ⟨hb, h⟩
      push Not at hclose
      obtain ⟨a, i, hai⟩ := hclose
      let G (k : ι) (b : A) := gap (s (j + 1) (Fin.snoc p b) k) (s j p k)
      have hG (k : ι) (b : A) : 0 ≤ G k b :=
        gap_nonneg (hs (j + 1) (Fin.snoc p b) k) (hs j p k)
      have hi : avg (G i) ≤ ∑ k, avg (G k) :=
        Finset.single_le_sum (fun k _ => avg_nonneg (hG k)) (Finset.mem_univ i)
      have hl := le_card_mul_avg (G i) (hG i) a
      have hle : detection B η ≤ (Fintype.card A : R) * variation s j p :=
        (detection_le_gap (hs (j + 1) (Fin.snoc p a) i) (hs j p i) (hb i) hη hai.le).trans
          (hl.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
      have hone : 1 ≤ (Fintype.card A / detection B η) * variation s j p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
        exact hle
      linarith
    · push Not at hb
      obtain ⟨i, hi⟩ := hb
      have hsum : s j p i ≤ ∑ i, s j p i :=
        Finset.single_le_sum (fun k _ => hs j p k) (Finset.mem_univ i)
      have hone : 1 ≤ (∑ i, s j p i) / B :=
        (le_div_iff₀ hB).2 (by simpa using hi.le.trans hsum)
      linarith
  unfold unstableFraction slopeMass
  apply (avg_mono hpoint).trans_eq
  rw [avg_add, avg_mul]
  congr 1
  simp only [avg, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring

theorem exists_stable_level_from (hs : ∀ j p i, 0 ≤ s j p i) (j₀ : ℕ) {J : ℕ}
    (hav : ∀ j < j₀ + J, ∀ p i, avg (fun a => s (j + 1) (Fin.snoc p a) i) = s j p i)
    {M B η : R} (hM : slopeMass s 0 ≤ M) (hB : 0 < B) (hη : 0 < η) (hJ : 0 < J) :
    ∃ j, j₀ ≤ j ∧ j < j₀ + J ∧ unstableFraction s B η j ≤
      M / B + (Fintype.card A / detection B η) * (M / J) := by
  let E (i : ℕ) := energy s (j₀ + i)
  have hstart : 0 ≤ E 0 :=
    avg_nonneg fun p => Finset.sum_nonneg fun i _ => price_nonneg (hs (j₀ + 0) p i)
  have hend : E J ≤ M := calc
    _ ≤ slopeMass s (j₀ + J) := avg_mono fun p => Finset.sum_le_sum fun i _ =>
      price_le (hs (j₀ + J) p i)
    _ = slopeMass s 0 := slopeMass_const s hav (j₀ + J) le_rfl
    _ ≤ M := hM
  have hgap : ∃ i < J, E (i + 1) - E i ≤ M / J := by
    by_contra! hnot
    have hlow : ∀ i ≤ J, (i : R) * (M / J) ≤ E i := by
      intro i
      induction i with
      | zero => simpa using hstart
      | succ i ih =>
        intro hi
        have hlt : i < J := by omega
        specialize ih hlt.le
        push_cast
        linarith [hnot i hlt]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    have hJr : (0 : R) < (i + 1 : ℕ) := by positivity
    have hlarge : ((i + 1 : ℕ) : R) * (M / (i + 1 : ℕ)) < E (i + 1) := by
      have h := hlow i (Nat.le_succ i)
      push_cast
      push_cast at h
      have h' := hnot i (Nat.lt_succ_self i)
      push_cast at h'
      linarith
    rw [mul_div_cancel₀ _ hJr.ne'] at hlarge
    exact (hlarge.not_ge hend)
  obtain ⟨i, hi, hgap⟩ := hgap
  have hj : j₀ + i < j₀ + J := by omega
  refine ⟨j₀ + i, by omega, hj, (unstableFraction_le s hs hB hη (j₀ + i)).trans ?_⟩
  rw [slopeMass_const s hav (j₀ + i) hj.le, variation_eq s hs (hav (j₀ + i) hj)]
  have hcoeff : 0 ≤ (Fintype.card A : R) / detection B η := by
    have := detection_pos hB hη
    positivity
  have hgap' : energy s (j₀ + i + 1) - energy s (j₀ + i) ≤ M / J := by
    simpa only [E, Nat.add_assoc] using hgap
  gcongr

theorem exists_stable_level (hs : ∀ j p i, 0 ≤ s j p i) {J : ℕ}
    (hav : ∀ j < J, ∀ p i, avg (fun a => s (j + 1) (Fin.snoc p a) i) = s j p i)
    {M B η : R} (hM : slopeMass s 0 ≤ M) (hB : 0 < B) (hη : 0 < η) (hJ : 0 < J) :
    ∃ j < J, unstableFraction s B η j ≤
      M / B + (Fintype.card A / detection B η) * (M / J) := by
  have h := exists_stable_level_from s hs 0 (by simpa using hav) hM hB hη hJ
  obtain ⟨j, _, hj, h⟩ := h
  exact ⟨j, by simpa using hj, h⟩

end Refinement
end HilbertQuarter.Mesh
