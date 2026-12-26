import HilbertMax.Monomials

/-!
# Monomial coordinates on a quotient

For a monomial ideal, coordinate extraction simply takes the listed
coefficients. For a general ideal we will instead use a greedy basis
and its triangular reductions.
-/

noncomputable section
namespace HilbertMax

open Finset Module

variable {r : ℕ} {K : Type*} [Field K] {D : Finset (Exp r)} {I : Ideal (Poly K r)}

def synth (D : Finset (Exp r)) : (D → K) →ₗ[K] Poly K r :=
  Fintype.linearCombination K (fun i : D => mon K i.val)

theorem synth_apply (x : D → K) :
    synth D x = ∑ i : D, x i • mon K i.val := rfl

@[simp] theorem coef_synth (x : D → K) (b : D) : coef b.val (synth D x) = x b := by
  rw [synth_apply,map_sum,sum_eq_single b]
  · simp
  · intro i _ hi
    simp [show i.val ≠ b.val from fun h => hi (Subtype.ext h)]
  simp

/-- Coordinates in the standard monomials. -/
structure Frame (I : Ideal (Poly K r)) (D : Finset (Exp r)) where
  coord : (Poly K r ⧸ I) ≃ₗ[K] (D → K)
  coord_mon : ∀ i j : D, coord (quo I (mon K i.val)) j = if i = j then 1 else 0

namespace Frame
set_option synthInstance.maxHeartbeats 100000

variable (B : Frame I D)

def reduction (a : Exp r) : D → K := B.coord (quo I (mon K a))

@[simp] theorem reduction_mem (i j : D) : B.reduction i.val j = if i = j then 1 else 0 :=
  B.coord_mon i j

theorem reconstruct (x : D → K) : B.coord (quo I (synth D x)) = x := by
  simp only [synth_apply,map_sum]
  funext j
  simp only [Finset.sum_apply]
  rw [sum_eq_single j]
  · rw [map_smul,map_smul,Pi.smul_apply,B.coord_mon]; simp
  · intro i _ hi
    rw [map_smul,map_smul,Pi.smul_apply,B.coord_mon]; simp [hi]
  simp

theorem reconstruct_quo (x : Poly K r ⧸ I) : quo I (synth D (B.coord x)) = x :=
  B.coord.injective (B.reconstruct (B.coord x))

theorem mul_formula (d : Exp r) (x : Poly K r ⧸ I) (b : D) :
    B.coord (mon K d • x) b =
      ∑ u : D, B.coord x u * B.reduction (u.val+d) b := by
  conv_lhs => rw [← B.reconstruct_quo x, ← quo_mul,synth_apply,mul_sum]
  simp only [map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro u _
  rw [mul_smul_comm,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,
    mul_comm (mon K d), ← mon_add]
  rfl

include B in
theorem length_eq : lengthK I = D.card := by
  rw [lengthK,B.coord.finrank_eq,finrank_pi,Fintype.card_coe]

include B in
theorem finite : FiniteDimensional K (Poly K r ⧸ I) :=
  FiniteDimensional.of_injective B.coord.toLinearMap B.coord.injective

end Frame

variable (K) (D) (hD : IsLowerSet (↑D : Set (Exp r)))

def stairFrame : Frame (stairIdeal K D hD) D := by
  let I := stairIdeal K D hD
  let F := (quo I).comp (synth D)
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have ht := (quo_eq_zero I (synth D x)).mp hx
    funext b
    exact (coef_synth x b).symm.trans (ht b.val b.property)
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨p,rfl⟩ := quo_surjective I y
    refine ⟨fun b => coef b.val p, ?_⟩
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, quo_eq_zero]
    intro b hb
    simpa only [map_sub,sub_eq_zero] using
      (show coef b (synth D (fun u => coef u.val p)) = coef b p from
        coef_synth (fun u : D => coef u.val p) ⟨b,hb⟩)
  refine ⟨(LinearEquiv.ofBijective F ⟨hi,hs⟩).symm, ?_⟩
  intro i j
  have he : quo I (mon K i.val) = (LinearEquiv.ofBijective F ⟨hi,hs⟩) (Pi.single i 1) := by
    simp [F,synth,Fintype.linearCombination_apply_single]
  rw [he, LinearEquiv.symm_apply_apply, Pi.single_apply]
  simp [eq_comm]

theorem stair_coord (p : Poly K r) (b : D) :
    (stairFrame K D hD).coord (quo (stairIdeal K D hD) p) b = coef b.val p := by
  let B := stairFrame K D hD
  let I := stairIdeal K D hD
  have hh := B.reconstruct_quo (quo I p)
  rw [← sub_eq_zero, ← map_sub, quo_eq_zero] at hh
  have he := hh b.val b.property
  rwa [map_sub,coef_synth,sub_eq_zero] at he

theorem stair_mul (x : Poly K r ⧸ stairIdeal K D hD) (d : Exp r) (b : D) :
    (stairFrame K D hD).coord (mon K d • x) b =
      if d ≤ b.val then
        (stairFrame K D hD).coord x ⟨b.val-d,hD tsub_le_self b.property⟩ else 0 := by
  obtain ⟨p,rfl⟩ := quo_surjective (stairIdeal K D hD) x
  rw [← quo_mul,stair_coord,coef_mul]
  split
  · exact (stair_coord K D hD p ⟨b.val-d,hD tsub_le_self b.property⟩).symm
  rfl

theorem stair_length : lengthK (stairIdeal K D hD) = D.card :=
  (stairFrame K D hD).length_eq

end HilbertMax
