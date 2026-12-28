import BorelBox
import MeshCarry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Borel ordering on a finite affine slab

Move a standard exponent from an earlier to a later coordinate. Before the
move, choose the receiving exponent in a short admissible interval and use
a distinct coordinate to round to the inner face of the slab. This works
for any pair of coordinates, including the one used as height in a graph.
-/

noncomputable section
open scoped BigOperators

namespace HilbertQuarter.Box

variable {K U : Type} [Field K] [Fintype U] [DecidableEq U]
  {e n r : ℕ} {u : U ≃ Fin r} {O : Finset (Idx U e n)}

/-- Reverse a nonzero Borel exchange on the complement to get an exchange
on standard terms. The binomial uses the final receiving exponent. -/
theorem Borel.trade_standard (h : Borel K u O) {b : Idx U e n} (hb : b ∈ O)
    {i j : U} (hij : u i < u j) {d : ℕ} (hi : d ≤ (b.2 i).val) (hj : (b.2 j).val + d < n)
    (hn : (((b.2 j).val + d).choose d : K) ≠ 0) : trade b j i d hi hj ∈ O := by
  classical
  let a := trade b j i d hi hj
  have hne : i ≠ j := fun he => hij.ne (congrArg u he)
  have hai : (a.2 i).val = (b.2 i).val - d := by simp [a, trade, Box.set, hne]
  have haj : (a.2 j).val = (b.2 j).val + d := trade_read hi hj
  have hi' : (a.2 i).val + d < n := by rw [hai, Nat.sub_add_cancel hi]; exact (b.2 i).isLt
  have hj' : d ≤ (a.2 j).val := by rw [haj]; omega
  have he : trade a i j d hj' hi' = b := by
    refine Prod.ext rfl (funext fun l => Fin.ext ?_)
    rcases eq_or_ne l i with rfl | hli
    · rw [trade_read, hai, Nat.sub_add_cancel hi]
    rcases eq_or_ne l j with rfl | hlj
    · simp [trade, Box.set, hne.symm, haj]
    · simp [a, trade, Box.set, hli, hlj]
  by_contra ha
  exact h a ha i j hij d hj' hi' (haj.symm ▸ hn) (he.symm ▸ hb)

end HilbertQuarter.Box

namespace HilbertQuarter.Mesh
open Box

variable {K U : Type} {R : Type*} [Field K] [Fintype U] [DecidableEq U]
  [Field R]
  {e n r : ℕ} {u : U ≃ Fin r} {O : Finset (Idx U e n)}

/-- The linear functional defining the slab, in lattice coordinates. -/
def affineValue (w : U → R) (a : Idx U e n) : R :=
  ∑ l, w l * ((a.2 l).val : R)

private theorem affineValue_set (w : U → R) (a : Idx U e n) (l : U) (s : Fin n) :
    affineValue w (Box.set a l s) = affineValue w a + w l * ((s.val : R) - (a.2 l).val) := by
  unfold affineValue
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l),
    ← Finset.sum_erase_add _ (fun j => w j * ((a.2 j).val : R)) (Finset.mem_univ l)]
  have he : ∑ j ∈ Finset.univ.erase l, w j * (((Box.set a l s).2 j).val : R) =
      ∑ j ∈ Finset.univ.erase l, w j * ((a.2 j).val : R) :=
    Finset.sum_congr rfl fun j hj => by simp [Box.set, (Finset.mem_erase.mp hj).1]
  rw [he]
  simp only [Box.set, Function.update_self]
  ring

private theorem affineValue_trade {w : U → R} {b : Idx U e n} {i j : U}
    (hne : i ≠ j) {d : ℕ} (hi : d ≤ (b.2 i).val) (hj : (b.2 j).val + d < n) :
    affineValue w (trade b j i d hi hj) = affineValue w b + (w j - w i) * (d : R) := by
  rw [trade, affineValue_set, affineValue_set]
  simp only [Box.set, Function.update_of_ne hne.symm, Nat.cast_sub hi, Nat.cast_add]
  ring

variable [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]

/-- Uniform two-sided comparison with a tangent slab in the indicated
lattice neighborhood. -/
def AffineSlab (O : Finset (Idx U e n)) (a : Idx U e n) (W : ℕ)
    (w : U → R) (c err : R) : Prop :=
  ∀ b : Idx U e n, b.1 = a.1 →
    (∀ l, (a.2 l).val ≤ (b.2 l).val + W ∧ (b.2 l).val ≤ (a.2 l).val + W) →
    (affineValue w b + err ≤ c → b ∈ O) ∧ (b ∈ O → affineValue w b ≤ c + err)

variable {w : U → R} {a : Idx U e n} {B W : ℕ} {c err E : R}

/-- A positive weight in a different coordinate permits rounding to the
inner face after prescribing the receiving coordinate. -/
private theorem slab_source {j k : U} (hkj : k ≠ j) (hjk : 0 ≤ w j) (hwk : 0 < w k)
    (hE : |affineValue w a - c| ≤ E)
    (hroom : err + E + w j * (B : R) ≤ w k * (W : R))
    (hroom' : E ≤ err + w k * (W : R))
    (hlow : W ≤ (a.2 k).val) (hhigh : (a.2 k).val + W < n)
    {s : ℕ} (hs : (a.2 j).val ≤ s) (hsB : s ≤ (a.2 j).val + B) (hsn : s < n) :
    ∃ b : Idx U e n, b.1 = a.1 ∧ (b.2 j).val = s ∧
      (∀ l, (a.2 l).val ≤ (b.2 l).val + (W+B) ∧
        (b.2 l).val ≤ (a.2 l).val + (W+B)) ∧
      affineValue w b + err ≤ c ∧ c - err - w k < affineValue w b := by
  let T := c - err - affineValue w a - w j * ((s : R) - (a.2 j).val)
  let z := ((a.2 k).val : R) + T / w k
  have hEs := abs_le.mp hE
  have hs0 : (0 : R) ≤ s - (a.2 j).val := sub_nonneg.mpr (by exact_mod_cast hs)
  have hs1 : (s : R) - (a.2 j).val ≤ B := by
    have he : (s : R) ≤ (a.2 j).val + (B : R) := by exact_mod_cast hsB
    linarith
  have hj0 := mul_nonneg hjk hs0
  have hj1 := mul_le_mul_of_nonneg_left hs1 hjk
  have hz0 : ((a.2 k).val : R) - W ≤ z := by
    have hd : -(W : R) ≤ T / w k := by
      apply (le_div_iff₀ hwk).2
      dsimp only [T]
      rw [neg_mul, mul_comm (W : R)]
      linarith
    dsimp only [z]
    linarith
  have hz1 : z ≤ ((a.2 k).val : R) + W := by
    have hd : T / w k ≤ (W : R) := by
      apply (div_le_iff₀ hwk).2
      dsimp only [T]
      rw [mul_comm (W : R)]
      linarith
    dsimp only [z]
    linarith
  have hz0' : (((a.2 k).val - W : ℕ) : R) ≤ z := by
    rw [Nat.cast_sub hlow]
    exact hz0
  have hz1' : z ≤ (((a.2 k).val + W : ℕ) : R) := by
    rw [Nat.cast_add]
    exact hz1
  have hznonneg : 0 ≤ z := (Nat.cast_nonneg _).trans hz0'
  have hfloor0 := Nat.le_floor hz0'
  have hfloor1 := Nat.floor_le_of_le hz1'
  let b := Box.set (Box.set a j ⟨s, hsn⟩) k ⟨⌊z⌋₊, hfloor1.trans_lt hhigh⟩
  have hfloorle := mul_le_mul_of_nonneg_left (Nat.floor_le hznonneg) hwk.le
  have hfloorlt := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one z) hwk
  have hzt : w k * (z - (a.2 k).val) = T := by
    dsimp only [z]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hwk.ne']
  have hweight : affineValue w b = affineValue w a +
      w j * ((s : R) - (a.2 j).val) + w k * ((⌊z⌋₊ : R) - (a.2 k).val) := by
    dsimp only [b]
    rw [affineValue_set, affineValue_set]
    simp [Box.set, hkj]
  refine ⟨b, rfl, by simp [b, Box.set, hkj.symm], ?_, ?_, ?_⟩
  · intro l
    rcases eq_or_ne l k with rfl | hlk
    · simp only [b, Box.set, Function.update_self]
      omega
    rcases eq_or_ne l j with rfl | hlj
    · simp only [b, Box.set, Function.update_of_ne hlk, Function.update_self]
      omega
    · simp [b, Box.set, hlk, hlj]
  · rw [hweight]
    simp only [mul_sub, T] at hzt hfloorle ⊢
    linarith
  · rw [hweight]
    simp only [mul_sub, mul_add, mul_one, T] at hzt hfloorlt ⊢
    linarith

/-- An interior affine slab orders the receiving and sending weights up to
an explicit error. The same bound works in every characteristic. -/
theorem affineSlab_borel_order (hO : Borel K u O) (hB : 0 < B)
    (hslab : AffineSlab O a (W + 2 * B) w c err)
    (hE : |affineValue w a - c| ≤ E) (herr : 0 ≤ err)
    (hlow : ∀ l, W + 2 * B ≤ (a.2 l).val)
    (hhigh : ∀ l, (a.2 l).val + (W + 2 * B) < n)
    {i j k : U} (hij : u i < u j) (hkj : k ≠ j)
    (hwj : 0 ≤ w j) (hwk : 0 < w k)
    (hroom : err + E + w j * (B : R) ≤ w k * (W : R)) :
    w j ≤ w i + 4 * (2 * err + w k) / (B : R) := by
  have hne : i ≠ j := fun he => hij.ne (congrArg u he)
  obtain ⟨d, hBd, hdB, hc⟩ := exists_carry_step K hB
  obtain ⟨s, hs, hsd, hcarry⟩ := hc (a.2 j).val
  have hsB : s ≤ (a.2 j).val + B := by omega
  have hsn : s < n := by have := hhigh j; omega
  have hroom' : E ≤ err + w k * (W : R) := by
    have := mul_nonneg hwj (Nat.cast_nonneg B)
    linarith
  obtain ⟨b, hbpos, hbj, hbnear, hbcut, hbclose⟩ :=
    slab_source hkj hwj hwk hE hroom hroom'
      (by have := hlow k; omega) (by have := hhigh k; omega) hs hsB hsn
  have hb : b ∈ O := (hslab b hbpos (fun l => by obtain ⟨_, _⟩ := hbnear l; omega)).1 hbcut
  have hdi : d ≤ (b.2 i).val := by have := hlow i; have := (hbnear i).1; omega
  have hdj : (b.2 j).val + d < n := by have := hhigh j; omega
  let b' := trade b j i d hdi hdj
  have hb' : b' ∈ O := hO.trade_standard hb hij hdi hdj (hbj.symm ▸ hcarry)
  have hb'cut : affineValue w b' ≤ c + err := by
    apply (hslab b' hbpos ?_).2 hb'
    intro l
    have := hbnear l
    rcases eq_or_ne l j with rfl | hlj
    · simp only [b', trade_read]
      omega
    rcases eq_or_ne l i with rfl | hli
    · simp only [b', trade, Box.set, Function.update_of_ne hne, Function.update_self]
      omega
    · simp only [b', trade, Box.set, Function.update_of_ne hli, Function.update_of_ne hlj]
      omega
  change affineValue w (trade b j i d hdi hdj) ≤ c + err at hb'cut
  rw [affineValue_trade hne hdi hdj] at hb'cut
  have hbound : (w j - w i) * (d : R) ≤ 2 * err + w k := by linarith
  have hBR : (0 : R) < B := by exact_mod_cast hB
  rw [← sub_le_iff_le_add']
  apply (le_div_iff₀ hBR).2
  by_cases hw : w j ≤ w i
  · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) hBR.le
    linarith
  · have hBdr : (B : R) ≤ 4 * (d : R) := by exact_mod_cast hBd
    calc
      (w j - w i) * (B : R) ≤ (w j - w i) * (4 * (d : R)) :=
        mul_le_mul_of_nonneg_left hBdr (sub_nonneg.mpr (le_of_not_ge hw))
      _ = 4 * ((w j - w i) * (d : R)) := by ring
      _ ≤ 4 * (2 * err + w k) := mul_le_mul_of_nonneg_left hbound (by norm_num)

/-- Two weights bounded below suffice to order every pair simultaneously.
Either weight can serve as the rounding direction when the other receives
the transfer. -/
theorem affineSlab_borel_all (hO : Borel K u O) (hB : 0 < B)
    (hslab : AffineSlab O a (W + 2 * B) w c err)
    (hE : |affineValue w a - c| ≤ E) (herr : 0 ≤ err)
    (hlow : ∀ l, W + 2 * B ≤ (a.2 l).val)
    (hhigh : ∀ l, (a.2 l).val + (W + 2 * B) < n)
    {μ M : R} (hμ : 0 < μ) (hw : ∀ l, 0 ≤ w l ∧ w l ≤ M)
    (hpivots : ∃ k₁ k₂ : U, k₁ ≠ k₂ ∧ μ ≤ w k₁ ∧ μ ≤ w k₂)
    (hroom : err + E + M * (B : R) ≤ μ * (W : R)) :
    ∀ i j, u i < u j → w j ≤ w i + 4 * (2 * err + M) / (B : R) := by
  rintro i j hij
  obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := hpivots
  obtain ⟨k, hkj, hk⟩ : ∃ k, k ≠ j ∧ μ ≤ w k := by
    by_cases hj : k₁ = j
    · exact ⟨k₂, fun h => hne (hj.trans h.symm), hk₂⟩
    · exact ⟨k₁, hj, hk₁⟩
  have hroom' : err + E + w j * (B : R) ≤ w k * (W : R) := by
    have hl := mul_le_mul_of_nonneg_right (hw j).2 (Nat.cast_nonneg B : (0 : R) ≤ B)
    have hr := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg W : (0 : R) ≤ W)
    linarith
  have horder := affineSlab_borel_order hO hB hslab hE herr hlow hhigh hij hkj
    (hw j).1 (hμ.trans_le hk) hroom'
  refine horder.trans (add_le_add le_rfl ?_)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg B)
  linarith [(hw k).2]

omit [Fintype U] [DecidableEq U] [FloorSemiring R] in
/-- Normalize the comparison by the last weight. If the error is smaller
than that weight, every earlier slope is positive. -/
theorem positive_slope_of_approx_order {i j : U} {η : R}
    (hj : η < w j) (hη : 0 ≤ η) (horder : w j ≤ w i + η) :
    0 < w i / w j ∧ 1 - η / w j ≤ w i / w j := by
  have hwj : 0 < w j := hη.trans_lt hj
  refine ⟨div_pos (by linarith) hwj, ?_⟩
  rw [← div_self hwj.ne', ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hwj.le

end HilbertQuarter.Mesh
