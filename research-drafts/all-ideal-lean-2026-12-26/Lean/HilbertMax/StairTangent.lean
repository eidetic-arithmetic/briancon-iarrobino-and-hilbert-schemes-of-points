import HilbertMax.Coordinates
import HilbertMax.ArrowDimension

/-!
# From arrows to actual tangent vectors

Extend the arrow matrix on the full monomial basis. The zero source rows
allow us to restrict this linear map to the ideal, where the arrow equations
are exactly what is needed for polynomial linearity.
-/

noncomputable section
namespace HilbertMax
set_option synthInstance.maxHeartbeats 80000

open Module Finset

variable {r : ℕ} {K : Type*} [Field K] {D : Finset (Exp r)}
    (hD : IsLowerSet (↑D : Set (Exp r)))

private def output (c : arrows K D) : Poly K r →ₗ[K] Poly K r ⧸ stairIdeal K D hD :=
  extend (fun a => (stairFrame K D hD).coord.symm (fun b : D => c.val a b.val))

private theorem output_mon (c : arrows K D) (a : Exp r) (b : D) :
    (stairFrame K D hD).coord (output hD c (mon K a)) b = c.val a b.val := by
  simp [output]

private theorem outputShift (c : arrows K D) (a d : Exp r) (ha : a ∉ D) :
    output hD c (mon K d * mon K a) = mon K d • output hD c (mon K a) := by
  apply (stairFrame K D hD).coord.injective
  funext b
  rw [mul_comm,← mon_add,output_mon,stair_mul,c.property.2.2 a b.val d ha b.property]
  split
  · exact (output_mon hD c a ⟨b.val-d,hD tsub_le_self b.property⟩).symm
  rfl

private theorem output_linear (c : arrows K D) (p q : Poly K r) (hq : q ∈ stairIdeal K D hD) :
    output hD c (p*q) = p • output hD c q := by
  induction p using poly_induction with
  | z => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,add_smul]
  | sm t x hx => rw [smul_mul_assoc,map_smul,hx,smul_assoc]
  | m d _ =>
    refine poly_induction (P := fun y => output hD c (mon K d * y) = mon K d • output hD c y) q (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [mul_add,map_add,hx,hy,map_add,smul_add]
    · intro t x hx; rw [mul_smul_comm,map_smul,hx,map_smul,smul_comm]
    · exact fun a ha => outputShift hD c a d (fun h => ha (hq a h))

private theorem output_ext {F G : Poly K r →ₗ[K] Poly K r ⧸ stairIdeal K D hD}
    (h : ∀ a b, (stairFrame K D hD).coord (F (mon K a)) b =
        (stairFrame K D hD).coord (G (mon K a)) b) : F = G := by
  apply LinearMap.ext
  intro p
  obtain ⟨s,hs⟩ := mon_expansion p
  conv_lhs => rw [hs,map_sum]
  conv_rhs => rw [hs,map_sum]
  apply sum_congr rfl
  intro a _
  rw [map_smul,map_smul]
  exact congrArg (_ • ·) ((stairFrame K D hD).coord.injective (funext (h a)))

def arrowLift : arrows K D →ₗ[K] Tangent (stairIdeal K D hD) where
  toFun c := {
    toFun := fun x => output hD c x.val
    map_add' := fun x y => map_add (output hD c) x.val y.val
    map_smul' := fun p q => output_linear hD c p q.val q.property }
  map_add' c e := by
    have he : output hD (c+e) = output hD c + output hD e := by
      apply output_ext
      intro a b
      rw [LinearMap.add_apply,map_add,Pi.add_apply,output_mon,output_mon,output_mon]
      rfl
    ext x
    exact LinearMap.congr_fun he x.val
  map_smul' t c := by
    have he : output hD (t • c) = t • output hD c := by
      apply output_ext
      intro a b
      rw [LinearMap.smul_apply,map_smul,Pi.smul_apply,output_mon,output_mon]
      rfl
    ext x
    exact LinearMap.congr_fun he x.val

theorem arrowLift_injective : Function.Injective (arrowLift (K := K) hD) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext a b
  by_contra h
  obtain ⟨ha,hb⟩ := arrow_nonzero (c := c) h
  have he : output hD c (mon K a) = 0 :=
    LinearMap.congr_fun hc ⟨mon K a,mon_mem_stairIdeal.mpr ha⟩
  have he' := output_mon hD c a ⟨b,hb⟩
  rw [he,map_zero,Pi.zero_apply] at he'
  exact h he'.symm

theorem arrows_le_tang (K : Type*) [Field K] :
    finrank K (arrows K D) ≤ tang (stairIdeal K D hD) := by
  have := (stairFrame K D hD).finite
  have := tangent_finite (stairIdeal K D hD)
  exact LinearMap.finrank_le_finrank_of_injective (arrowLift_injective hD)

end HilbertMax
