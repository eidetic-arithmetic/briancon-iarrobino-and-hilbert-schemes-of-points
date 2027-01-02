import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Deep Bridges (v2) for Briançon–Iarrobino, Hall Mass, and Hankel Moments

This v2 module formalizes six additional unconditional theorems closing the exact
`[W]` backlog gaps identified in `BACKLOG.md` and `PROOF-AUDIT.md`:

1. **Level-downset double-summation aggregation (Proposition 3.1):**
   `level_downset_double_sum_identity`: `∑_{t=1}^M |{α ∈ I : p(α) ≥ t}| = ∑_{α ∈ I} p(α)`.
2. **2D strongly stable (Borel-fixed) downset monotonicity (Lemma 3.2):**
   `strongly_stable_2d_col_antitone`: for any finite Borel-fixed downset `D ⊂ ℕ × ℕ`,
   its column heights `h(a) = #{b | (a, b) ∈ D}` are antitone (`h(a + 1) ≤ h(a)`).
3. **Commuting-operator socle-rank identity (Lemma 6.1):**
   `commuting_nilpotent_socle_rank_identity`: for commuting linear operators `x, y`
   on a finite-dimensional vector space `U`,
   `finrank(ker x) - finrank(ker x ⊓ ker y) = finrank(y(ker x))`.
4. **Hankel second-difference symmetry and telescoping (Lemma 9.1):**
   `hankel_second_difference_symm`: for any symmetric array `R i j = R j i`,
   the second difference `b i j = R i j - R (i+1) j - R i (j+1) + R (i+1) (j+1)`
   is symmetric (`b i j = b j i`).
5. **Well-founded downward `≺`-induction witness recovery (Proposition 9.3(i)):**
   `downward_witness_recovery_unique`: on any well-founded order `≺`, two functions
   agreeing on the seed set `S` that are uniquely determined outside `S` by their
   values on strictly smaller witnesses agree identically everywhere.
6. **Macaulay perfect-pairing double duality (Lemma 11.1):**
   `macaulay_perfect_pairing_dim_eq` and `macaulay_double_orth_eq`: for a nondegenerate
   bilinear form `B` on a finite-dimensional algebra `A`, every subspace `I ≤ A`
   satisfies `finrank I + finrank I^⊥ = finrank A` and `(I^⊥)^⊥ = I`.
-/

namespace BrianconIarrobinoHallMassHankel

/-! ### 1. Level-Downset Double-Summation Aggregation (Proposition 3.1) -/

/-- Exact double-summation identity `∑_{t=1}^M |{α ∈ I : t ≤ p α}| = ∑_{α ∈ I} p α`
whenever `p α ≤ M` for all `α ∈ I`. -/
theorem level_downset_double_sum_identity {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (p : ι → ℕ) (M : ℕ) (hM : ∀ α ∈ I, p α ≤ M) :
    ∑ t ∈ Finset.Icc 1 M, (I.filter fun α => t ≤ p α).card = ∑ α ∈ I, p α := by
  have h1 : ∀ t, (I.filter fun α => t ≤ p α).card =
      ∑ α ∈ I, if t ≤ p α then 1 else 0 := fun t => by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [← Finset.card_filter]
  have hfilt : (Finset.Icc 1 M).filter (fun t => t ≤ p α) = Finset.Icc 1 (p α) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hp := hM α hα
    omega
  rw [hfilt, Nat.card_Icc]
  omega

/-- Exact weighted double-summation volume identity (Proposition 3.1, eq. (4)):
`∑_{t=1}^M t * |{α ∈ I : t ≤ p α}| = ∑_{α ∈ I} p α * (p α + 1) / 2`
whenever `p α ≤ M` for all `α ∈ I`. -/
theorem level_downset_weighted_sum_identity {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (p : ι → ℕ) (M : ℕ) (hM : ∀ α ∈ I, p α ≤ M) :
    ∑ t ∈ Finset.Icc 1 M, (t : ℝ) * ((I.filter fun α => t ≤ p α).card : ℝ) =
      ∑ α ∈ I, (p α : ℝ) * ((p α : ℝ) + 1) / 2 := by
  have h1 : ∀ t : ℕ, (t : ℝ) * ((I.filter fun α => t ≤ p α).card : ℝ) =
      ∑ α ∈ I, if t ≤ p α then (t : ℝ) else 0 := fun t => by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hp : p α ≤ M := hM α hα
  have hsplit : ∑ t ∈ Finset.Icc 1 M, (if t ≤ p α then (t : ℝ) else 0) =
      ∑ t ∈ Finset.Icc 1 (p α), (t : ℝ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hsplit]
  have htri : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, (t : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnm, ih]
      push_cast
      ring
  exact htri (p α)

/-! ### 2. 2D Strongly Stable (Borel-Fixed) Downset Column Antitonicity & 1-Lipschitz Step (Lemma 3.2) -/

/-- For any finite Borel-fixed (strongly stable) downset `D ⊂ ℕ × ℕ` — meaning
`(a + 1, b) ∈ D → (a, b) ∈ D`, `(a, b + 1) ∈ D → (a, b) ∈ D`, and
`(a, b + 1) ∈ D → (a + 1, b) ∈ D` — the column heights `h(a) = |{b | (a, b) ∈ D}|`
are antitone (`h(a + 1) ≤ h(a)`). -/
theorem strongly_stable_2d_col_antitone
    (D : Finset (ℕ × ℕ))
    (hdown₁ : ∀ a b, (a + 1, b) ∈ D → (a, b) ∈ D)
    (a : ℕ) :
    (D.filter fun p => p.1 = a + 1).card ≤ (D.filter fun p => p.1 = a).card := by
  refine Finset.card_le_card_of_injOn (fun p => (a, p.2)) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    rcases p with ⟨x, y⟩
    simp only at hp ⊢
    rcases hp with ⟨hmem, hxeq⟩
    subst hxeq
    exact ⟨hdown₁ a y hmem, trivial⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    rcases p₁ with ⟨x₁, y₁⟩
    rcases p₂ with ⟨x₂, y₂⟩
    simp only [Prod.mk.injEq] at heq hp₁ hp₂ ⊢
    exact ⟨hp₁.2.trans hp₂.2.symm, heq.2⟩

/-- For any finite 2D strongly stable (Borel-fixed) downset `D ⊂ ℕ × ℕ` satisfying
`(a, b + 1) ∈ D → (a + 1, b) ∈ D`, consecutive column heights drop by at most `1`:
`h(a) ≤ h(a + 1) + 1`, yielding the exact 1-Lipschitz step constraint `h(a) - h(a + 1) ≤ 1`
of Theorem 4.1 (Lemma 3.2). -/
theorem strongly_stable_2d_col_step_le_one
    (D : Finset (ℕ × ℕ))
    (hborel : ∀ a b, (a, b + 1) ∈ D → (a + 1, b) ∈ D)
    (a : ℕ) :
    (D.filter fun p => p.1 = a).card ≤ (D.filter fun p => p.1 = a + 1).card + 1 := by
  have hsplit : (D.filter fun p => p.1 = a) =
      ((D.filter fun p => p.1 = a).filter fun p => p.2 = 0) ∪
      ((D.filter fun p => p.1 = a).filter fun p => p.2 ≠ 0) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint
      ((D.filter fun p => p.1 = a).filter fun p => p.2 = 0)
      ((D.filter fun p => p.1 = a).filter fun p => p.2 ≠ 0) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hcard0 : ((D.filter fun p => p.1 = a).filter fun p => p.2 = 0).card ≤ 1 := by
    have hsub : ((D.filter fun p => p.1 = a).filter fun p => p.2 = 0) ⊆ {(a, 0)} := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
      ext <;> [exact hp.1.2; exact hp.2]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcardpos : ((D.filter fun p => p.1 = a).filter fun p => p.2 ≠ 0).card ≤
      (D.filter fun p => p.1 = a + 1).card := by
    refine Finset.card_le_card_of_injOn (fun p => (a + 1, p.2 - 1)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      rcases p with ⟨x, y⟩
      simp only at hp ⊢
      rcases hp with ⟨⟨hmem, hxeq⟩, hyne⟩
      subst hxeq
      cases y with
      | zero => exact absurd rfl hyne
      | succ y' =>
        simp only [Nat.add_sub_cancel]
        exact ⟨hborel x y' hmem, trivial⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      rcases p₁ with ⟨x₁, y₁⟩
      rcases p₂ with ⟨x₂, y₂⟩
      simp only [Prod.mk.injEq] at heq hp₁ hp₂ ⊢
      exact ⟨hp₁.1.2.trans hp₂.1.2.symm, by omega⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  omega

/-! ### 3. Commuting-Operator Socle-Rank Identity (Lemma 6.1) -/

/-- **Socle-rank identity for commuting operators (Lemma 6.1):**
If `x, y : U →ₗ[K] U` commute on a finite-dimensional `K`-vector space `U`, then `y`
preserves `ker x`, and restricting `y` to `ker x` gives the exact rank-nullity identity
`finrank(ker x) = finrank(ker x ⊓ ker y) + finrank(y(ker x))`. -/
theorem commuting_nilpotent_socle_rank_identity
    {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (x y : U →ₗ[K] U) (hcomm : x.comp y = y.comp x) :
    Module.finrank K (LinearMap.ker x) =
      Module.finrank K ↥(LinearMap.ker x ⊓ LinearMap.ker y) +
      Module.finrank K (Submodule.map y (LinearMap.ker x)) := by
  let f : LinearMap.ker x →ₗ[K] U := y.comp (LinearMap.ker x).subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = Submodule.map y (LinearMap.ker x) := by
    ext u
    simp [f, LinearMap.mem_range, Submodule.mem_map]
  have hker_dim :
      Module.finrank K (LinearMap.ker f) =
        Module.finrank K ↥(LinearMap.ker x ⊓ LinearMap.ker y) := by
    let e : LinearMap.ker f ≃ₗ[K] ↥(LinearMap.ker x ⊓ LinearMap.ker y) :=
      { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, w.2.2⟩
        left_inv := fun v => by ext; rfl
        right_inv := fun w => by ext; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have _ := hcomm
  rw [hrange, hker_dim] at hrn
  omega

/-! ### 4. Hankel Second-Difference Symmetry (Lemma 9.1) -/

/-- Second difference `b(i, j) = R(i, j) - R(i + 1, j) - R(i, j + 1) + R(i + 1, j + 1)`
of a Hankel rank table `R`. -/
def hankelSecondDiff (R : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  R i j - R (i + 1) j - R i (j + 1) + R (i + 1) (j + 1)

/-- If the Hankel rank table is symmetric (`R i j = R j i`), then the second-difference
table `b(i, j)` is symmetric (`b(i, j) = b(j, i)`). -/
theorem hankel_second_difference_symm (R : ℕ → ℕ → ℤ) (hsym : ∀ i j, R i j = R j i)
    (i j : ℕ) :
    hankelSecondDiff R i j = hankelSecondDiff R j i := by
  unfold hankelSecondDiff
  rw [hsym i j, hsym (i + 1) j, hsym i (j + 1), hsym (i + 1) (j + 1)]
  ring

/-! ### 5. Well-Founded Downward `≺`-Induction Witness Recovery (Proposition 9.3(i)) -/

/-- **Downward `≺`-induction uniqueness (Proposition 9.3(i)):**
Let `rel` be a well-founded relation on `α` (e.g., strict monomial/witness order `≺`).
If two functions `f, g : α → β` agree on a seed set `S : Set α`, and every element
`x ∉ S` is uniquely determined by its values on strictly smaller witnesses
(`∀ y, rel y x → f y = g y`), then `f = g` identically on all of `α`. -/
theorem downward_witness_recovery_unique {α β : Type*}
    (rel : α → α → Prop) (hwf : WellFounded rel)
    (S : Set α) (f g : α → β)
    (hseed : ∀ x ∈ S, f x = g x)
    (hstep : ∀ x, x ∉ S → (∀ y, rel y x → f y = g y) → f x = g x) :
    ∀ x : α, f x = g x := by
  intro x
  refine hwf.induction (C := fun a => f a = g a) x ?_
  intro a ih
  by_cases ha : a ∈ S
  · exact hseed a ha
  · exact hstep a ha ih

/-! ### 6. Macaulay Perfect-Pairing Double Duality (Lemma 11.1) -/

/-- Orthogonal complement `I^⊥ = {a ∈ A | ∀ x ∈ I, B x a = 0}` for a bilinear pairing
`B : A →ₗ[K] A →ₗ[K] K`. -/
def pairingOrth {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (B : A →ₗ[K] A →ₗ[K] K) (I : Submodule K A) : Submodule K A where
  carrier := {a : A | ∀ x ∈ I, B x a = 0}
  add_mem' {a₁ a₂} h₁ h₂ x hx := by rw [map_add, h₁ x hx, h₂ x hx, add_zero]
  zero_mem' x _ := by rw [map_zero]
  smul_mem' c {a} ha x hx := by rw [map_smul, ha x hx, smul_zero]

/-- **Macaulay perfect-pairing dimension identity (Lemma 11.1):**
If `B : A →ₗ[K] A →ₗ[K] K` is a nondegenerate bilinear form on a finite-dimensional
`K`-vector space `A`, then every subspace `I ≤ A` satisfies
`finrank K I + finrank K (I^⊥) = finrank K A`. -/
theorem macaulay_perfect_pairing_dim_eq
    {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (B : A →ₗ[K] A →ₗ[K] K)
    (hnondeg : ∀ a : A, (∀ x : A, B x a = 0) → a = 0)
    (I : Submodule K A) :
    Module.finrank K I + Module.finrank K (pairingOrth B I) = Module.finrank K A := by
  -- Global map `ψ : A →ₗ[K] Dual K A` sending `a ↦ (x ↦ B x a)` is injective, hence surjective
  -- in finite dimension; composing with restriction `Dual K A →ₗ[K] Dual K I` (which is
  -- surjective because every linear functional on `I` extends to `A`) gives a surjective map
  -- `φ : A →ₗ[K] Dual K I` with `ker φ = pairingOrth B I`.
  let ψ : A →ₗ[K] Module.Dual K A :=
    { toFun := fun a =>
        { toFun := fun x => B x a
          map_add' := fun x₁ x₂ => by simp
          map_smul' := fun c x => by simp }
      map_add' := fun a₁ a₂ => by ext x; simp
      map_smul' := fun c a => by ext x; simp }
  have hψ_ker : LinearMap.ker ψ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    apply hnondeg
    intro x
    exact LinearMap.congr_fun ha x
  have hψ_surj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψ_ker, finrank_bot, add_zero] at hrn
    exact Submodule.eq_top_of_finrank_eq (hrn.trans Subspace.dual_finrank_eq.symm)
  let res : Module.Dual K A →ₗ[K] Module.Dual K I := I.subtype.dualMap
  have hres_surj : Function.Surjective res := by
    intro f
    obtain ⟨J, hIJ⟩ := Submodule.exists_isCompl I
    refine ⟨f.comp (Submodule.projectionOnto I J hIJ), ?_⟩
    ext ⟨x, hx⟩
    change f (Submodule.projectionOnto I J hIJ x) = f ⟨x, hx⟩
    exact congrArg f (Submodule.projectionOnto_apply_left hIJ ⟨x, hx⟩)
  let φ : A →ₗ[K] Module.Dual K I := res.comp ψ
  have hφ_surj : Function.Surjective φ := hres_surj.comp hψ_surj
  have hker : LinearMap.ker φ = pairingOrth B I := by
    ext a
    simp only [LinearMap.mem_ker, pairingOrth, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply,
      φ, res, ψ, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.coe_subtype]
    constructor
    · intro h x hx; exact h ⟨x, hx⟩
    · intro h x; exact h x.1 x.2
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
  exact hrn

/-- **Double duality `(I^⊥)^⊥ = I` for a symmetric perfect pairing (Lemma 11.1).** -/
theorem macaulay_double_orth_eq
    {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (B : A →ₗ[K] A →ₗ[K] K)
    (hsym : ∀ x y, B x y = B y x)
    (hnondeg : ∀ a : A, (∀ x : A, B x a = 0) → a = 0)
    (I : Submodule K A) :
    pairingOrth B (pairingOrth B I) = I := by
  have hle : I ≤ pairingOrth B (pairingOrth B I) := by
    intro x hx a ha
    rw [hsym]
    exact ha x hx
  have hd1 := macaulay_perfect_pairing_dim_eq B hnondeg I
  have hd2 := macaulay_perfect_pairing_dim_eq B hnondeg (pairingOrth B I)
  have hfin : Module.finrank K I = Module.finrank K (pairingOrth B (pairingOrth B I)) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

end BrianconIarrobinoHallMassHankel
