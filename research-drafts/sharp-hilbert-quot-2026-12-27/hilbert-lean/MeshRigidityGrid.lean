import MeshRigidity
import MeshCentralBudget

/-!
# An aligned rectangle in a grid of full parent cubes

Only whole parents enter the rectangular charge. A lower bound on the
average drop in one coordinate is then enough to charge the occupied
part of the rectangle.
-/

noncomputable section
namespace HilbertQuarter.MeshRigidity
open scoped Classical BigOperators
open Finset Mesh

variable {ι I : Type*} [Fintype ι] [Fintype I]

structure AlignedCubes (ι I : Type*) (P N : ℕ) where
  root : Point ι
  address : I → Point ι
  points : (I × Digit ι P) ↪ Digit ι N
  coord : ∀ a z i, (points (a, z) i : ℕ) = root i + address a i * P + (z i : ℕ)

namespace AlignedCubes
variable {P N : ℕ} (A : AlignedCubes ι I P N)

def origin (a : I) : Point ι := fun i => A.root i + A.address a i * P
def sites : Finset (Digit ι N) := univ.map A.points

omit [Fintype ι] [Fintype I] in
theorem site_coord (a : I) (z : Digit ι P) (i : ι) :
    (A.points (a, z) i : ℕ) = A.origin a i + (z i : ℕ) := A.coord a z i

theorem sum_sites {R : Type*} [AddCommMonoid R] (f : Digit ι N → R) :
    ∑ x ∈ A.sites, f x = ∑ z, f (A.points z) := by
  rw [sites, sum_map]

theorem card_sites : A.sites.card = Fintype.card I * P ^ Fintype.card ι := by
  simp [sites, Digit]

/-- The two endpoints of an aligned interval do not cut a parent cell. -/
private theorem aligned_axis {P r a b c z : ℕ} (hz : z < P)
    (hlo : r + b * P ≤ r + a * P + z)
    (hhi : r + a * P + z < r + b * P + c * P) :
    r + b * P ≤ r + a * P ∧ r + a * P + P ≤ r + b * P + c * P := by
  have hab : b ≤ a := by
    by_contra! h
    have h' := Nat.mul_le_mul_right P (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h'
    omega
  have hac : a + 1 ≤ b + c := by
    by_contra! h
    have h' := Nat.mul_le_mul_right P (show b + c ≤ a by omega)
    rw [Nat.add_mul] at h'
    omega
  have hlo' := Nat.mul_le_mul_right P hab
  have hhi' := Nat.mul_le_mul_right P hac
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hhi'
  omega

omit [Fintype I] in
theorem rectangle_mem_iff (b : Point ι) (i : ι) (W H : ℕ)
    (hW : P ∣ W) (hH : P ∣ H)
    (fit : ∀ l, (A.root l + b l * P) + (if l = i then H+W else W) ≤ N)
    (a : I) (z : Digit ι P) :
    A.points (a, z) ∈ rectangle (fun l => A.root l + b l * P) i W H fit ↔
      ∀ l, A.root l + b l * P ≤ A.origin a l ∧
        A.origin a l + P ≤ A.root l + b l * P + (if l = i then H+W else W) := by
  rw [mem_rectangle]
  constructor
  · intro h l
    have hdvd : P ∣ (if l = i then H + W else W) := by
      by_cases he : l = i <;> simp [he, hW, dvd_add hH hW]
    obtain ⟨r, hr⟩ := hdvd
    have hrr := hr.trans (Nat.mul_comm _ _)
    have ht := h l
    rw [hrr, A.coord] at ht
    rw [hrr]
    exact aligned_axis (z l).isLt ht.1 ht.2
  · intro h l
    have hl := (h l).1
    have hh := (h l).2
    have hz := (z l).isLt
    rw [A.site_coord]
    omega

omit [Fintype I] in
theorem sum_drop_cube (hP : 0 < P) (g : Point ι → ℝ) (i : ι) (a : I) :
    (∑ z : Digit ι P, drop g i (A.points (a, z))) =
      Fintype.card (Digit ι P) * slope g P (A.origin a) i := by
  let h : Digit ι P → Point ι := fun z l => A.origin a l + (z l : ℕ)
  have he (z : Digit ι P) : (fun l => (A.points (a, z) l : ℕ)) = h z :=
    funext (A.site_coord a z)
  have hn : Nonempty (Digit ι P) := ⟨fun _ => ⟨0, hP⟩⟩
  have hcard : (Fintype.card (Digit ι P) : ℝ) ≠ 0 := by positivity
  unfold slope cubeAvg avg
  rw [mul_div_cancel₀ _ hcard]
  apply Finset.sum_congr rfl
  intro z _
  unfold drop
  rw [he, A.coord]
  rfl

theorem rectangle_drop_lower (hP : 0 < P) (b : Point ι) (i : ι) (W H : ℕ)
    (hW : P ∣ W) (hH : P ∣ H)
    (fit : ∀ l, (A.root l + b l * P) + (if l = i then H+W else W) ≤ N)
    (g : Point ι → ℝ) (hg : Antitone g) {τ : ℝ}
    (hs : ∀ a, 1 - τ ≤ slope g P (A.origin a) i) :
    let Q := rectangle (fun l => A.root l + b l * P) i W H fit
    (1 - τ) * ((Q ∩ A.sites).card : ℝ) ≤ ∑ x ∈ Q, drop g i x := by
  intro Q
  let K := univ.filter fun a : I => ∀ l, A.root l + b l * P ≤ A.origin a l ∧
    A.origin a l + P ≤ A.root l + b l * P + (if l = i then H+W else W)
  have hmem (a : I) (z : Digit ι P) : A.points (a,z) ∈ Q ↔ a ∈ K := by
    rw [A.rectangle_mem_iff b i W H hW hH fit]
    simp [K]
  have he : Q ∩ A.sites = (K ×ˢ (univ : Finset (Digit ι P))).map A.points := by
    ext x
    rw [mem_inter, sites, mem_map, mem_map]
    constructor
    · rintro ⟨hx, ⟨⟨a,z⟩,_,rfl⟩⟩
      exact ⟨(a,z), mem_product.mpr ⟨(hmem a z).mp hx, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨a,z⟩,hz,rfl⟩
      exact ⟨(hmem a z).mpr (mem_product.mp hz).1, ⟨(a,z), mem_univ _,rfl⟩⟩
  have hlower : (1 - τ) * ((Q ∩ A.sites).card : ℝ) ≤ ∑ x ∈ Q ∩ A.sites, drop g i x := by
    rw [he, card_map, card_product, card_univ, Nat.cast_mul, sum_map, sum_product]
    calc
      _ = ∑ _ ∈ K, (Fintype.card (Digit ι P) : ℝ) * (1 - τ) := by simp; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro a _
        rw [A.sum_drop_cube hP g i]
        exact mul_le_mul_of_nonneg_left (hs a) (by positivity)
  refine hlower.trans (sum_le_sum_of_subset_of_nonneg (inter_subset_left) fun x _ _ => ?_)
  apply sub_nonneg.mpr
  apply hg
  intro l
  by_cases h : l = i <;> simp [h]

end AlignedCubes

theorem rectangle_card_le (b : Point ι) (i : ι) (W H : ℕ) {N : ℕ}
    (fit : ∀ l, b l + (if l = i then H+W else W) ≤ N) :
    (rectangle b i W H fit).card ≤ W ^ (Fintype.card ι - 1) * (H + W) := by
  unfold rectangle
  refine card_image_le.trans_eq ?_
  change (univ : Finset (({l : ι // l ≠ i} → Fin W) × Fin (H+W))).card = _
  rw [card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
    Fintype.card_fin, card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end HilbertQuarter.MeshRigidity
