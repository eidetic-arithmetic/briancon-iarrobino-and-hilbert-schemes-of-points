import MeshCapacity

/-!
# Rectangular bounds for pieces without a tangent estimate

The longest side has weight one. The second longest side provides
the other weight. These choices incur no singular branch fee.
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Sample Branch
variable {U : Type} [Fintype U] [DecidableEq U]

def boxWeight (width : U → ℕ) (j : U) (i : U) : ℕ :=
  if i = j then 1 else width j / width i + 1

omit [Fintype U] in
theorem weight_pos (width : U → ℕ) (j i : U) : 0 < boxWeight width j i := by
  unfold boxWeight
  split
  · exact Nat.one_pos
  · exact Nat.succ_pos _

omit [Fintype U] in
theorem weighted_side (width : U → ℕ) {j i : U}
    (hi : 0 < width i) (hj : width i ≤ width j) :
    width j ≤ boxWeight width j i * width i ∧
      boxWeight width j i * width i ≤ 2 * width j := by
  by_cases h : i = j
  · subst i
    simp [boxWeight]
    omega
  simp only [boxWeight,h,ite_false,Nat.add_mul,one_mul]
  have hl := Nat.mul_div_le (width j) (width i)
  have hu := Nat.mod_add_div (width j) (width i)
  have hm := Nat.mod_lt (width j) hi
  rw [Nat.mul_comm (width i)] at hl hu
  omega

def boxHeight (origin width : U → ℕ) (j : U) :=
  dot (boxWeight width j) origin + 2 * Fintype.card U * width j + 1

def boxCopies (width : U → ℕ) (j : U) :=
  ∏ i : {i : U // i ≠ j}, (1 + 2 * Fintype.card U) * width i

def boxSlope (width : U → ℕ) (j k : U) : Slope where
  a := boxWeight width j k
  d := 1
  ha := weight_pos width j k
  hd := Nat.one_pos
  cop := Nat.coprime_one_right _

omit [Fintype U] in
theorem box_allowed (width : U → ℕ) {j k : U} (hne : j ≠ k) :
    Allowed (boxWeight width j) (boxSlope width j k) false := by
  use j, k
  simp [hne,boxSlope,boxWeight,Ne.symm hne]

variable {B J : Type}

theorem box_estimates (a : B → Term J U) (l : J) (origin width : U → ℕ)
    (j : U) (hw : ∀ i, 0 < width i) (hj : ∀ i, width i ≤ width j)
    (hbox : ∀ x, (a x).1 = l → ∀ i, origin i ≤ (a x).2 i ∧
      (a x).2 i < origin i + width i) :
    (∀ x, (a x).1 = l → dot (boxWeight width j) (a x).2 < boxHeight origin width j) ∧
    (∀ h < boxHeight origin width j, ∀ E : Finset (U → ℕ),
      (∀ β ∈ E, Hits a l β ∧ dot (boxWeight width j) β = h) → E.card ≤ boxCopies width j) := by
  let w := boxWeight width j
  let G := 2 * Fintype.card U * width j
  have hG : (∑ i, w i * width i) ≤ G := by
    refine (sum_le_sum (fun i _ => (weighted_side width (hw i) (hj i)).2)).trans_eq ?_
    simp [G,mul_assoc,mul_left_comm]
  have h0 (x : B) (hx : (a x).1 = l) : dot w origin ≤ dot w (a x).2 :=
    dot_mono fun i => (hbox x hx i).1
  refine ⟨?_,?_⟩
  · intro x hx
    change dot w (a x).2 < dot w origin + G + 1
    have he : dot w (a x).2 ≤ dot w origin + ∑ i, w i * width i := by
      unfold dot
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (hbox x hx i).2.le
    omega
  · intro n hn E hE
    apply slice_drop E w origin (fun i => (1 + 2 * Fintype.card U) * width i) j
      (weight_pos _ _ _) n
    intro β hβ
    refine ⟨(hE β hβ).2,?_⟩
    intro i _
    have hroom := successor_box (a := a) l w origin width (G := G)
      (fun x hx => ⟨Nat.add_le_add_right (Nat.add_le_add_right (h0 x hx) G) 1,hbox x hx⟩)
      (hE β hβ).1 ((hE β hβ).2.symm ▸ hn) i (weight_pos width j i)
    have hg : G / w i ≤ 2 * Fintype.card U * width i := by
      apply Nat.div_le_of_le_mul
      have hb := Nat.mul_le_mul_left (2 * Fintype.card U) (weighted_side width (hw i) (hj i)).1
      unfold G
      convert hb using 1
      ring
    rw [Nat.add_mul,one_mul]
    omega

end HilbertQuarter.Mesh
