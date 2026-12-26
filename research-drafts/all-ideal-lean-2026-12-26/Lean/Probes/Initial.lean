import Mathlib

/-!
# Initial vectors from positive weights

Choose additive weights separating any prescribed finite support, and
select each vector which increases the span. These vectors form a basis
and admit normalized functionals annihilating all earlier vectors.
-/

noncomputable section

namespace Probes

open Module Submodule Finset

variable {I ι : Type} {k A X : Type*} [Field k] [AddCommGroup A] [Module k A]

private theorem guarded_digit (u v B i j : ℕ) (hu : u < B) (hv : v < B)
    (he : u + B*i = v + B*j) : i = j ∧ u = v := by
  have hi : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
  exact ⟨hi, by rwa [hi, add_left_inj] at he⟩

theorem separating_weight [Fintype I] [Fintype ι] (S : Set (I × (ι → ℕ))) (hs : S.Finite) :
    ∃ (w : (ι → ℕ) →+ ℕ) (u : I → ℕ), Set.InjOn (fun p => w p.2 + u p.1) S := by
  classical
  have hex (T : Finset ι) : ∃ w : (ι → ℕ) →+ ℕ, ∀ p ∈ S, ∀ q ∈ S, w p.2 = w q.2 →
      ∀ i ∈ T, p.2 i = q.2 i := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert s T _ ih =>
      obtain ⟨w, hw⟩ := ih
      let B := hs.toFinset.sup (fun p => w p.2) + 1
      have hb (p) (hp : p ∈ S) : w p.2 < B :=
        Nat.lt_succ_of_le (le_sup (f := fun p => w p.2) (hs.mem_toFinset.mpr hp))
      let W : (ι → ℕ) →+ ℕ := {
        toFun := fun x => w x + B*x s
        map_zero' := by simp
        map_add' := by intros; simp [mul_add]; omega }
      refine ⟨W, ?_⟩
      intro p hp q hq he i hi
      obtain ⟨hs, he'⟩ := guarded_digit _ _ _ (p.2 s) (q.2 s) (hb p hp) (hb q hq) he
      rcases mem_insert.mp hi with rfl|h
      · exact hs
      exact hw p hp q hq he' i h
  obtain ⟨w, hw⟩ := hex univ
  let B := hs.toFinset.sup (fun p => w p.2) + 1
  have hb (p) (hp : p ∈ S) : w p.2 < B :=
    Nat.lt_succ_of_le (le_sup (f := fun p => w p.2) (hs.mem_toFinset.mpr hp))
  let e := Fintype.equivFin I
  refine ⟨w, fun i => B * (e i).val, ?_⟩
  intro p hp q hq he
  obtain ⟨hi, he'⟩ := guarded_digit _ _ _ (e p.1).val (e q.1).val (hb p hp) (hb q hq) he
  exact Prod.ext (e.injective (Fin.ext hi)) (funext fun i => hw p hp q hq he' i (mem_univ _))

def earlier (k : Type*) [Field k] [Module k A] (F : X → A) (w : X → ℕ) (x : X) :=
  span k (F '' {y | w y < w x})

def standard (k : Type*) [Field k] [Module k A] (F : X → A) (w : X → ℕ) :=
  {x | F x ∉ earlier k F w x}

theorem standard_nonzero {F : X → A} {w : X → ℕ} {x : X} (hx : x ∈ standard k F w) : F x ≠ 0 :=
  fun he => hx (he.symm ▸ (earlier k F w x).zero_mem)

theorem standard_span (F : X → A) (w : X → ℕ) (hf : span k (Set.range F) = ⊤) :
    span k (F '' standard k F w) = ⊤ := by
  apply top_unique
  conv_lhs => rw [← hf]
  apply span_le.mpr
  rintro _ ⟨x, rfl⟩
  induction x using WellFounded.induction (measure w).wf with
  | h x ih =>
    by_cases h : x ∈ standard k F w
    · exact subset_span (Set.mem_image_of_mem _ h)
    change ¬ F x ∉ earlier k F w x at h
    refine (span_le.mpr ?_ : earlier k F w x ≤ span k (F '' standard k F w)) (not_not.mp h)
    rintro _ ⟨y, hy, rfl⟩
    exact ih y hy

theorem triangular_dual (F : X → A) (w : X → ℕ) (x : standard k F w) :
    ∃ f : Dual k A, f (F x.val) = 1 ∧ ∀ y, w y < w x.val → f (F y) = 0 := by
  let L := earlier k F w x.val
  have h : L.mkQ (F x.val) ≠ 0 := fun he => x.property (Submodule.Quotient.mk_eq_zero L |>.mp he)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k h
  refine ⟨f.comp L.mkQ, hf, fun y hy => ?_⟩
  have he : L.mkQ (F y) = 0 :=
    (Submodule.Quotient.mk_eq_zero L).mpr (subset_span ⟨y, hy, rfl⟩)
  rw [LinearMap.comp_apply, he, map_zero]

theorem standard_card (F : X → A) (w : X → ℕ) [Fintype (standard k F w)]
    (hw : Set.InjOn w (Function.support F)) (hf : span k (Set.range F) = ⊤) :
    Fintype.card (standard k F w) = finrank k A := by
  classical
  let v := fun x : standard k F w => F x.val
  have hi : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    by_contra hx
    let S := univ.filter (fun y => c y ≠ 0)
    obtain ⟨y, hy, hm⟩ := S.exists_max_image (fun y => w y.val)
      ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
    obtain ⟨f, he, hl⟩ := triangular_dual F w y
    have h := congrArg f hc
    rw [map_sum, sum_eq_single_of_mem y (mem_univ y), map_smul, smul_eq_mul, map_zero] at h
    · exact (mem_filter.mp hy).2 (by simpa [v, he] using h)
    intro z _ hne
    by_cases hz : c z = 0
    · rw [hz, zero_smul, map_zero]
    have hlt : w z.val < w y.val := lt_of_le_of_ne (hm z (mem_filter.mpr ⟨mem_univ z, hz⟩))
      (fun h => hne (Subtype.ext (hw (standard_nonzero z.property) (standard_nonzero y.property) h)))
    rw [map_smul, show f (v z) = 0 from hl _ hlt, smul_zero]
  have hs : span k (Set.range v) = ⊤ := by
    rw [show Set.range v = F '' standard k F w from Set.image_eq_range _ _ |>.symm]
    exact standard_span F w hf
  exact (finrank_eq_card_basis (Basis.mk hi hs.ge)).symm

end Probes
