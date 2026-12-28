import MeshCapacity
import Mathlib.Data.Nat.Prime.Basic

/-!
# Successor capacity in a positive-slope box

A horizontal coordinate with weight coprime to the vertical weight
accounts for the congruence. The only loss comes from the successor
extension and a partially used last congruence block.
-/

noncomputable section
open scoped BigOperators
namespace HilbertQuarter.Mesh
open Finset Sample Branch

/-- The full copies charged for a horizontal cube and its extension. -/
def positiveCopies (m L E d : ℕ) : ℕ :=
  ((L + E) / d + 1) * (L + E) ^ (m - 1)

/-- The base cube's charge when its side is a multiple of the denominator. -/
def positiveCore (m L d : ℕ) : ℕ := (L / d) * L ^ (m - 1)

theorem positiveCore_mul {m L d : ℕ} (hm : 0 < m) (hdL : d ∣ L) :
    d * positiveCore m L d = L ^ m := by
  unfold positiveCore
  rw [← mul_assoc, Nat.mul_div_cancel' hdL, ← pow_succ', Nat.sub_add_cancel hm]

theorem positiveCore_le (m L E d : ℕ) :
    positiveCore m L d ≤ positiveCopies m L E d := by
  exact Nat.mul_le_mul
    ((Nat.div_le_div_right (Nat.le_add_right L E)).trans (Nat.le_succ _))
    (Nat.pow_le_pow_left (Nat.le_add_right L E) _)

theorem positiveCopies_mul {m L E d : ℕ} (hm : 0 < m) :
    d * positiveCopies m L E d ≤ (L + E + d) ^ m := by
  have hd : d * ((L + E) / d + 1) ≤ L + E + d := by
    rw [Nat.mul_add, mul_one, mul_comm d ((L + E) / d)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  calc
    _ = (d * ((L + E) / d + 1)) * (L + E) ^ (m - 1) := by rw [positiveCopies, mul_assoc]
    _ ≤ (L + E + d) * (L + E + d) ^ (m - 1) :=
      Nat.mul_le_mul hd (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hm]

variable {U J B : Type} [Fintype U] [DecidableEq U]

private theorem positive_width_product {j k : U} (hjk : j ≠ k) (L E d : ℕ) :
    (∏ i : {i : U // i ≠ j}, if i.val = k then (L + E) / d + 1 else L + E) =
      positiveCopies (Fintype.card {i : U // i ≠ j}) L E d := by
  let t : {i : U // i ≠ j} := ⟨k, hjk.symm⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ t)]
  have he : ∏ i ∈ Finset.univ.erase t, (if i.val = k then (L + E) / d + 1 else L + E) =
      ∏ _i ∈ Finset.univ.erase t, (L + E) := by
    apply Finset.prod_congr rfl
    intro i hi
    refine ite_eq_right fun hk => (Finset.mem_erase.mp hi).1 ?_
    exact Subtype.ext hk
  rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ]
  simp [t, positiveCopies, Nat.mul_comm]

theorem card_off_axis {j : U} {m : ℕ} (hcard : Fintype.card U = m + 1) :
    Fintype.card {i : U // i ≠ j} = m := by
  classical
  rw [Fintype.card_subtype_compl (fun i => i = j), hcard,
    Fintype.card_unique (α := {i : U // i = j})]
  omega

/-- Uniform capacity for all weight slices below the last weight of a
positive-slope piece. The term coordinates only need horizontal bounds. -/
theorem positive_capacity (a : B → Term J U) (l : J) (w origin : U → ℕ)
    {j k : U} (hjk : j ≠ k) {d H G L E : ℕ} (hd : 0 < d)
    (hwj : w j = d) (hcop : Nat.Coprime d (w k))
    (hw : ∀ i, i ≠ j → d ≤ w i) (hG : G ≤ d * E)
    (hterms : ∀ b, (a b).1 = l → H ≤ dot w (a b).2 + G + 1 ∧
      ∀ i, i ≠ j → origin i ≤ (a b).2 i ∧ (a b).2 i < origin i + L)
    {t : ℕ} (ht : t < H) (S : Finset (U → ℕ))
    (hS : ∀ y ∈ S, Hits a l y ∧ dot w y = t) :
    S.card ≤ positiveCopies (Fintype.card {i : U // i ≠ j}) L E d := by
  rw [← positive_width_product hjk L E d]
  let widths (i : U) := if i = k then (L + E) / d + 1 else L + E
  have hc : Nat.Coprime (w j) (w k) := by rwa [hwj]
  apply slice_congruence S w origin widths hjk (hwj.symm ▸ hd) hc t
  intro y hy
  obtain ⟨⟨b, hb, hby⟩, hyt⟩ := hS y hy
  refine ⟨hyt, fun i hi => ?_⟩
  obtain ⟨hweight, hbox⟩ := hterms b hb
  have hdisp := successor_width (w := w) hby i
  have hdisp' : d * (y i - (a b).2 i) ≤ d * E := by
    have he := Nat.mul_le_mul_right (y i - (a b).2 i) (hw i hi)
    have hg : dot w y - dot w (a b).2 ≤ G := by omega
    exact he.trans (hdisp.trans (hg.trans hG))
  have he := Nat.le_of_mul_le_mul_left hdisp' hd
  have hboxi := hbox i hi
  have hlo : origin i ≤ y i := hboxi.1.trans (hby i)
  have hhi : y i < origin i + (L + E) := by have := hby i; omega
  refine ⟨hlo, ?_⟩
  by_cases hik : i = k
  · have hd' : L + E < ((L + E) / d + 1) * d :=
      (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self _)
    simpa [widths, hik, hwj] using hhi.trans (Nat.add_lt_add_left hd' (origin i))
  · simpa [widths, hik] using hhi

/-- Taking a power of two for the common denominator makes every odd
numerator meet the congruence and branch coprimality conditions. -/
theorem coprime_odd_numerator (s a : ℕ) (ha : Odd a) : Nat.Coprime (2 ^ s) a :=
  ha.coprime_two_left.pow_left _

end HilbertQuarter.Mesh
