import HilbertMax.Simplex

/-!
# Field independence and the lower bound

The arrow equations are preserved by *any* zero-preserving change of
coefficients. A flag cut out by successive coordinate kernels proves the
dimension comparison, without an extension of one field by another.
-/

noncomputable section
namespace HilbertMax
open Module Finset

variable {r : ℕ} {K L : Type*} [Field K] [Field L]

private theorem dim_le_by_coordinates {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W]
    (f : V → W)
    (h : ∀ x : V, x ≠ 0 → ∃ (u : V →ₗ[K] K) (v : W →ₗ[L] L),
      u x ≠ 0 ∧ v (f x) ≠ 0 ∧ ∀ y, u y = 0 → v (f y) = 0) :
    finrank K V ≤ finrank L W := by
  by_cases hz : ∀ x : V, x = 0
  · have : Subsingleton V := ⟨fun x y => (hz x).trans (hz y).symm⟩
    rw [finrank_zero_of_subsingleton]
    omega
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  obtain ⟨u,v,hu,hv,he⟩ := h x hx
  have hdu := LinearMap.finrank_range_add_finrank_ker u
  have hdv := LinearMap.finrank_range_add_finrank_ker v
  rw [LinearMap.range_eq_top.mpr (fun a => ⟨(a / u x) • x, by simp [hu]⟩),
    finrank_top, finrank_self] at hdu
  rw [LinearMap.range_eq_top.mpr (fun a => ⟨(a / v (f x)) • f x, by simp [hv]⟩),
    finrank_top, finrank_self] at hdv
  let g : u.ker → v.ker := fun y => ⟨f y, he y y.property⟩
  have hker : finrank K u.ker ≤ finrank L v.ker := by
    apply dim_le_by_coordinates g
    intro y hy
    obtain ⟨a,b,ha,hb,hab⟩ := h y (fun he => hy (Subtype.ext he))
    exact ⟨a.comp u.ker.subtype, b.comp v.ker.subtype, ha, hb, fun z => hab z⟩
  omega
termination_by finrank K V
decreasing_by
  rw [LinearMap.range_eq_top.mpr (fun a => ⟨(a / u x) • x, by simp [hu]⟩),
    finrank_top, finrank_self] at hdu
  omega

def arrowEval (D : Finset (Exp r)) (a b : Exp r) : arrows K D →ₗ[K] K where
  toFun t := t.val a b
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem arrows_compare (K L : Type*) [Field K] [Field L] (D : Finset (Exp r)) :
    finrank K (arrows K D) ≤ finrank L (arrows L D) := by
  classical
  let f (x : K) : L := if x = 0 then 0 else 1
  have hf : f 0 = 0 := by simp [f]
  let change : arrows K D → arrows L D := fun c =>
    ⟨fun a b => f (c.val a b), by
      refine ⟨fun a b ha => by simp [c.property.1 a b ha,hf],
        fun a b hb => by simp [c.property.2.1 a b hb,hf], fun a b d ha hb => ?_⟩
      simp only [c.property.2.2 a b d ha hb]
      split <;> simp [hf]⟩
  apply dim_le_by_coordinates change
  intro c hc
  obtain ⟨a,b,h⟩ : ∃ a b, c.val a b ≠ 0 := by
    by_contra! h
    exact hc (Subtype.ext (funext fun a => funext fun b => h a b))
  exact ⟨arrowEval D a b, arrowEval D a b, h, show f (c.val a b) ≠ 0 by simp [f,h],
    fun y hy => (congrArg f hy).trans hf⟩

theorem arrows_field_independent (K L : Type*) [Field K] [Field L] (D : Finset (Exp r)) :
    finrank K (arrows K D) = finrank L (arrows L D) :=
  le_antisymm (arrows_compare K L D) (arrows_compare L K D)

private def topEntries (K : Type*) [Field K] (r k : ℕ) :
    ((shell r k × shell r (k+1)) → K) →ₗ[K] arrows K (simplex r (k+1)) where
  toFun x := ⟨fun a b => if ha : a ∈ shell r (k+1) then
      if hb : b ∈ shell r k then x (⟨b,hb⟩,⟨a,ha⟩) else 0 else 0, by
    refine ⟨fun a b ha => ?_, fun a b hb => ?_, fun a b d ha hb => ?_⟩
    · have h : a ∉ shell r (k+1) := fun h => (mem_simplex.mp ha).ne (mem_shell.mp h)
      simp [h]
    · have h : b ∉ shell r k := by simp at *; omega
      simp [h]
    · by_cases hd : d = 0
      · simp [hd]
      have hd' : 0 < deg d := by
        by_contra! hz
        exact hd (funext fun i => Nat.eq_zero_of_le_zero ((le_deg d i).trans hz))
      have hx : a + d ∉ shell r (k+1) := by
        simp only [mem_simplex, mem_shell, deg_add] at ha ⊢
        omega
      by_cases hd : d ≤ b
      · have he : deg (b-d) + deg d = deg b := by rw [← deg_add, tsub_add_cancel_of_le hd]
        have hy : b-d ∉ shell r k := by
          simp only [mem_simplex, mem_shell] at hb ⊢
          omega
        simp [hx,hy]
      simp [hx,hd]⟩
  map_add' x y := by
    ext a b
    simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' t x := by
    ext a b
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
    split_ifs <;> simp

theorem simplex_arrows_lower (K : Type*) [Field K] (r k : ℕ) :
    (k+r).choose r * (k+1+r).choose r ≤ finrank K (arrows K (simplex (r+1) (k+1))) := by
  have hi : Function.Injective (topEntries K (r+1) k) := by
    intro x y h
    funext p
    simpa [topEntries,mem_shell.mp p.2.property,mem_shell.mp p.1.property] using
      congrFun (congrFun (congrArg Subtype.val h) p.2) p.1
  simpa [finrank_pi,Fintype.card_prod,shell_card] using LinearMap.finrank_le_finrank_of_injective hi

end HilbertMax
