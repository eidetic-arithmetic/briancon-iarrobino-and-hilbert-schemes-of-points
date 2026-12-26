import HilbertMax.Optimal
import HilbertMax.Shear

/-!
# When a staircase cannot gain weight

Under a shear, the old standard monomials still form a basis, by a
unitriangular calculation. If that basis is weight-optimal in the new
quotient, every old nonstandard monomial still vanishes. In characteristic
zero the first off-diagonal coefficient therefore forces stability.
-/

noncomputable section
namespace HilbertMax
open Module Finset

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable {r M : ℕ} {K : Type*} [Field K] {i j : Fin r} {w : Exp r →+ ℕ}
    {D : Finset (Exp r)} (hl : IsLowerSet (↑D : Set (Exp r))) (h : i < j)

def sheared (hl : IsLowerSet (↑D : Set (Exp r))) (h : i < j) (K : Type*) [Field K] : Ideal (Poly K r) :=
  pull (shear K h) (stairIdeal K D hl)

theorem sheared_length : lengthK (sheared hl h K) = D.card := by
  rw [sheared,pull_length,stair_length]

theorem sheared_tang : tang (sheared hl h K) = finrank K (arrows K D) := by
  have := (stairFrame K D hl).finite
  rw [sheared,pull_tang,stair_tangent]

def oldCoord : (Poly K r ⧸ sheared hl h K) →ₗ[K] (D → K) :=
  (stairFrame K D hl).coord.toLinearMap.comp (pullQuo (shear K h) _).toLinearMap

theorem oldCoord_label (a : Exp r) (b : D) :
    oldCoord hl h (label (sheared hl h K) a) b =
      coef b.val (shear K h (mon K a)) := stair_coord K D hl _ b

theorem sheared_vanish (hw : w (unitExp i) < w (unitExp j)) (hM : D ⊆ simplex r M) :
    Vanish (sheared hl h K) M := by
  intro a ha
  rw [label,quo_eq_zero,sheared,mem_pull,mem_stairIdeal]
  intro b hb
  by_contra hn
  have he := (shear_support h hw _ _ hn).1
  exact (mem_simplex.mp (hM hb)).not_ge (he ▸ ha)

/-- The largest nonzero input coefficient can be read off unchanged. -/
theorem shear_detect (hw : w (unitExp i) < w (unitExp j)) (x : D → K)
    (hx : ∃ u, x u ≠ 0) :
    ∃ u : D, x u ≠ 0 ∧
      oldCoord hl h (∑ v : D, x v • label (sheared hl h K) v.val) u = x u := by
  classical
  let S := univ.filter (fun u => x u ≠ 0)
  obtain ⟨u,hu⟩ := hx
  obtain ⟨b,hb,hmax⟩ := S.exists_max_image (fun v => w v.val)
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  refine ⟨b,(mem_filter.mp hb).2,?_⟩
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,oldCoord_label]
  rw [sum_eq_single b]
  · rw [shear_diag h hw,mul_one]
  · intro v _ hv
    by_contra hn
    obtain ⟨hxv,hc⟩ := mul_ne_zero_iff.mp hn
    have he := (shear_support h hw _ _ hc).2.resolve_left (fun e => hv (Subtype.ext e))
    exact he.not_ge (hmax v (mem_filter.mpr ⟨mem_univ _,hxv⟩))
  simp

theorem sheared_frame (hw : w (unitExp i) < w (unitExp j)) :
    Nonempty (Frame (sheared hl h K) D) := by
  let J := sheared hl h K
  let q := fun u : D => label J u.val
  have hi : LinearIndependent K q := by
    rw [Fintype.linearIndependent_iff]
    intro x hx u
    by_contra hu
    obtain ⟨b,hb,he⟩ := shear_detect hl h hw x ⟨u,hu⟩
    change (∑ v : D, x v • label J v.val) = 0 at hx
    rw [hx,map_zero,Pi.zero_apply] at he
    exact hb he.symm
  have hc : Fintype.card D = finrank K (Poly K r ⧸ J) :=
    (Fintype.card_coe _).trans (sheared_length hl h).symm
  have := (stairFrame K D hl).finite
  have : FiniteDimensional K (Poly K r ⧸ J) := pull_finite (shear K h) (stairIdeal K D hl)
  let e := basisOfLinearIndependentOfCardEqFinrank' q hi hc
  refine ⟨e.equivFun,fun a b => ?_⟩
  have he : quo J (mon K a.val) = e a := by
    rw [show (e : D → _) = q from coe_basisOfLinearIndependentOfCardEqFinrank' ..]
    rfl
  rw [he,Basis.equivFun_self]

theorem sheared_vanish_outside (hw : w (unitExp i) < w (unitExp j))
    (B : Frame (sheared hl h K) D) (ht : B.Triangular w) (a : Exp r) (ha : a ∉ D) :
    label (sheared hl h K) a = 0 := by
  by_contra hn
  have hx : ∃ u : D, B.reduction a u ≠ 0 := by
    by_contra! hz
    apply hn
    rw [B.label_expansion]
    exact sum_eq_zero (fun u _ => by rw [hz,zero_smul])
  obtain ⟨b,hb,he⟩ := shear_detect hl h hw _ hx
  rw [← B.label_expansion,oldCoord_label] at he
  have hne : a ≠ b.val := fun e => ha (e ▸ b.property)
  have hlt := (ht a b hb).resolve_left hne
  have hgt := (shear_support h hw a b.val (he ▸ hb : coef b.val (shear K h (mon K a)) ≠ 0)).2
  exact hlt.not_ge (hgt.resolve_left hne).le

theorem shear_step_stable [CharZero K] (hw : OrderedWeight M w) (hM : D ⊆ simplex r M)
    (ho : Optimal (sheared hl h K) D w) (a : Exp r) (ha : a + unitExp i ∈ D) :
    a + unitExp j ∈ D := by
  obtain ⟨B⟩ := sheared_frame (K := K) hl h (hw.index _ _ h)
  have ht := B.triangular_of_optimal (sheared_vanish hl h (hw.index _ _ h) hM) hw ho
  by_contra hn
  have he := sheared_vanish_outside hl h (hw.index _ _ h) B ht _ hn
  have hc := oldCoord_label (K := K) hl h (a+unitExp j) ⟨a+unitExp i,ha⟩
  rw [he,map_zero,Pi.zero_apply,shear_first h (hw.index _ _ h)] at hc
  exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (a j)) : ((a j+1:ℕ) : K) ≠ 0)
    (by rw [Nat.cast_add,Nat.cast_one,hc.symm])

end HilbertMax
