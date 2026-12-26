import HilbertMax.Remainder
import HilbertMax.Filtered

/-!
# Tangent specialization without a geometric family

Take weights in which reduction of a nonstandard monomial raises weight.
On a highest source-minus-target diagonal the two sums in the remainder
relation collapse to the single arrow equation. The filtered dimension
comparison now proves semicontinuity directly, in every characteristic.
-/

noncomputable section
namespace HilbertMax

open Module Finset

variable {r : ℕ} {K : Type*} [Field K] {D : Finset (Exp r)} {I : Ideal (Poly K r)}

def shift (w : Exp r →+ ℕ) (a b : Exp r) : ℤ := w a - (w b : ℤ)

namespace Frame

variable (B : Frame I D) (w : Exp r →+ ℕ)

def Triangular : Prop :=
  ∀ (a : Exp r) (b : D), B.reduction a b ≠ 0 → a = b.val ∨ w a < w b.val

private theorem top_relation (hl : IsLowerSet (↑D : Set (Exp r))) (hw : B.Triangular w)
    (f : Tangent I) (a d : Exp r) (b : D) (ha : a ∉ D)
    (ht : ∀ x y, shift w (a+d) b.val < shift w x y → B.entries f x y = 0) :
    B.entries f (a+d) b.val = if d ≤ b.val then B.entries f a (b.val-d) else 0 := by
  have hs (u : D) : B.reduction a u * B.entries f (u.val+d) b.val = 0 := by
    by_cases hu : B.reduction a u = 0
    · rw [hu,zero_mul]
    have h := (hw _ _ hu).resolve_left (fun e => ha (e ▸ u.property))
    rw [ht _ _ (by simp only [shift,map_add,Nat.cast_add]; omega),mul_zero]
  have he (u : D) (hne : u.val+d ≠ b.val) :
      B.entries f a u.val * B.reduction (u.val+d) b = 0 := by
    by_cases hu : B.reduction (u.val+d) b = 0
    · rw [hu,mul_zero]
    have h := (hw _ _ hu).resolve_left hne
    rw [map_add] at h
    rw [ht _ _ (by simp only [shift,map_add,Nat.cast_add]; omega),zero_mul]
  rw [B.entries_add,sum_eq_zero (fun u _ => hs u),add_zero]
  split
  next hd =>
    let v : D := ⟨b.val-d,hl tsub_le_self b.property⟩
    have hv : v.val+d = b.val := tsub_add_cancel_of_le hd
    rw [sum_eq_single v]
    · rw [hv,B.reduction_mem,ite_eq_left rfl,mul_one]
    · intro u _ huv
      exact he u (fun e => huv (Subtype.ext (add_right_cancel (e.trans hv.symm))))
    simp
  next hd =>
    apply sum_eq_zero
    intro u _
    exact he u (fun e => hd (e ▸ le_add_self))

theorem leading_arrows (hl : IsLowerSet (↑D : Set (Exp r))) (hw : B.Triangular w)
    (f : Tangent I) (t : ℤ)
    (ht : ∀ x y, t < shift w x y → B.entries f x y = 0) :
    diagonalPart (shift w) t (B.entries f) ∈ arrows K D := by
  refine ⟨fun a b ha => by simp [diagonalPart,B.entries_source f a b ha],
    fun a b hb => by simp [diagonalPart,B.entries_target f a b hb], ?_⟩
  intro a b d ha hb
  change (if shift w (a+d) b = t then B.entries f (a+d) b else 0) =
    if d ≤ b then (if shift w a (b-d) = t then B.entries f a (b-d) else 0) else 0
  by_cases he : shift w (a+d) b = t
  · subst t
    have h := B.top_relation w hl hw f a d ⟨b,hb⟩ ha ht
    change B.entries f (a+d) b = if d ≤ b then B.entries f a (b-d) else 0 at h
    rw [ite_eq_left rfl,h]
    split
    next hd =>
      have hh : w (b-d) + w d = w b := by rw [← map_add,tsub_add_cancel_of_le hd]
      have hh' : shift w a (b-d) = shift w (a+d) b := by
        simp only [shift,map_add,Nat.cast_add]; omega
      simp [hh']
    rfl
  rw [ite_eq_right he]
  split
  next hd =>
    have hh : w (b-d) + w d = w b := by rw [← map_add,tsub_add_cancel_of_le hd]
    have hh' : shift w a (b-d) = shift w (a+d) b := by
      simp only [shift,map_add,Nat.cast_add]; omega
    simp [hh',he]
  rfl

theorem specialize (hl : IsLowerSet (↑D : Set (Exp r))) (hw : B.Triangular w)
    (hI : Punctual I) : tang I ≤ finrank K (arrows K D) := by
  obtain ⟨N,hN⟩ := hI
  have := B.finite
  have := tangent_finite I
  let S := (Finset.Iic (fun _ : Fin r => 2*N) ×ˢ D).image (fun p => shift w p.1 p.2)
  refine leading_matrix_bound B.entries B.entries_injective (shift w) S ?_ _ (B.leading_arrows w hl hw)
  · intro f a b h
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_Iic.mpr ?_, ?_⟩,rfl⟩
    · intro i
      exact le_of_not_gt (fun he => h (B.entries_vanish f a b (hN i) he.le))
    · by_contra hb
      exact h (B.entries_target f a b hb)

end Frame

theorem stair_punctual (K : Type*) [Field K] (hl : IsLowerSet (↑D : Set (Exp r))) :
    Punctual (stairIdeal K D hl) := by
  refine ⟨D.sup deg + 1, fun i => ?_⟩
  rw [← mon_single,mon_mem_stairIdeal]
  intro h
  have := le_sup (f := deg) h
  rw [deg_single] at this
  omega

theorem stair_specialize (K : Type*) [Field K] (hl : IsLowerSet (↑D : Set (Exp r))) :
    tang (stairIdeal K D hl) ≤ finrank K (arrows K D) := by
  apply (stairFrame K D hl).specialize 0 hl _ (stair_punctual K hl)
  intro a b h
  left
  by_contra ha
  rw [Frame.reduction,stair_coord,coef_mon,ite_eq_right ha] at h
  exact h rfl

end HilbertMax
