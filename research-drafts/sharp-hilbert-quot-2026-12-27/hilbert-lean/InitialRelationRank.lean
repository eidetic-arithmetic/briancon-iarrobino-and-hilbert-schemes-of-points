import Mathlib.Algebra.Order.Floor.Div
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! # Rank of the coefficient span of first-layer relations -/

noncomputable section
open scoped BigOperators Classical
namespace HilbertQuarter.Box

open Module

variable {F D J : Type} [Field F] [Fintype D] [Fintype J]

/-- The coefficient vectors occurring at any one of the monomials in the
first relation layer span this subspace of the residue generator space. -/
def initialCoefficientSpan (W : Submodule F (D → J → F)) : Submodule F (J → F) :=
  ⨆ a : D, W.map (LinearMap.proj a)

omit [Fintype D] [Fintype J] in
theorem initialCoefficientSpan_le_ker {a : ℕ}
    (W : Submodule F (D → J → F)) (T : (J → F) →ₗ[F] (Fin a → F)) :
    initialCoefficientSpan W ≤ LinearMap.ker T ↔ ∀ w ∈ W, ∀ u : D, T (w u) = 0 := by
  rw [initialCoefficientSpan, iSup_le_iff]
  constructor
  · intro h w hw' u
    exact h u (Submodule.mem_map_of_mem hw')
  · intro h u _ hw
    obtain ⟨w, hw', rfl⟩ := Submodule.mem_map.mp hw
    exact h w hw' u

/-- One basis vector of the initial relation space contributes at most
one generator of the residue constraint space per monomial. -/
theorem initialCoefficientSpan_finrank (W : Submodule F (D → J → F)) :
    finrank F (initialCoefficientSpan W) ≤ Fintype.card D * finrank F W := by
  let b := Module.finBasis F W
  let v : D × Fin (finrank F W) → J → F := fun (u, i) => (b i).val u
  have h : initialCoefficientSpan W ≤ Submodule.span F (Set.range v) := by
    rw [initialCoefficientSpan, iSup_le_iff]
    intro u _ hw
    obtain ⟨w, hw', rfl⟩ := Submodule.mem_map.mp hw
    let c : W →ₗ[F] (J → F) := (LinearMap.proj u).comp W.subtype
    change c ⟨w, hw'⟩ ∈ Submodule.span F (Set.range v)
    have hsum : c ⟨w, hw'⟩ = ∑ i, c (b.equivFun ⟨w, hw'⟩ i • b i) := by
      rw [← map_sum, b.sum_equivFun]
    rw [hsum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u, i), rfl⟩)
  exact (Submodule.finrank_mono h).trans (by simpa [Set.finrank] using finrank_range_le_card (R := F) v)

omit [Fintype D] in
/-- Among residue maps annihilating the first relation layer, the largest
surjective target rank is the codimension of its coefficient span. -/
theorem firstRelation_residue_rank (W : Submodule F (D → J → F)) :
    let u := finrank F (initialCoefficientSpan W)
    (∃ T : (J → F) →ₗ[F] (Fin (Fintype.card J - u) → F),
      Function.Surjective T ∧ ∀ w ∈ W, ∀ l : D, T (w l) = 0) ∧
    ∀ a (T : (J → F) →ₗ[F] (Fin a → F)),
      Function.Surjective T → (∀ w ∈ W, ∀ l : D, T (w l) = 0) →
      a ≤ Fintype.card J - u := by
  let V := initialCoefficientSpan W
  have hdim := V.finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hdim' : finrank F ((J → F) ⧸ V) = Fintype.card J - finrank F V := by omega
  refine ⟨?_, ?_⟩
  · let E : ((J → F) ⧸ V) ≃ₗ[F] (Fin (Fintype.card J - finrank F V) → F) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hdim', Module.finrank_fin_fun])
    refine ⟨E.toLinearMap.comp V.mkQ, E.surjective.comp (Submodule.mkQ_surjective V), ?_⟩
    apply (initialCoefficientSpan_le_ker _ _).mp
    intro z hz
    change E (V.mkQ z) = 0
    simp [(Submodule.Quotient.mk_eq_zero V).mpr hz]
  · intro a T hT hkill
    let S := V.liftQ T ((initialCoefficientSpan_le_ker _ _).mpr hkill)
    have hs : Function.Surjective S := by
      intro z
      obtain ⟨w, hw'⟩ := hT z
      exact ⟨V.mkQ w, hw'⟩
    simpa [hdim', Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective hs

/-- Fill blocks of size the number of monomials, putting the chosen
monomial first and using each monomial at most once per block. -/
theorem minimumBlockPacking (a₀ : D) (e : ℕ) (he : 0 < e) :
    ∃ block : Fin e → Fin (e ⌈/⌉ Fintype.card D), ∃ exponent : Fin e → D,
      Function.Surjective block ∧
      (∀ j k, block j = block k → exponent j = exponent k → j = k) ∧
      exponent ⟨0, he⟩ = a₀ := by
  let B := Fintype.card D
  have hB : 0 < B := Fintype.card_pos_iff.mpr ⟨a₀⟩
  let E : Fin B ≃ D := (Fintype.equivFin D).symm
  let E₀ : Fin B ≃ D := (Equiv.swap ⟨0, hB⟩ (E.symm a₀)).trans E
  let block (j : Fin e) : Fin (e ⌈/⌉ B) :=
    ⟨j.val / B, (Nat.div_lt_iff_lt_mul hB).mpr
      (j.isLt.trans_le (by rw [Nat.mul_comm]; exact (ceilDiv_le_iff_le_mul hB).mp le_rfl))⟩
  let exponent (j : Fin e) : D := E₀ ⟨j.val % B, Nat.mod_lt _ hB⟩
  refine ⟨block, exponent, ?_, ?_, ?_⟩
  · intro c
    have hc : B * c.val < e := by
      by_contra! hn
      exact (Nat.not_lt_of_ge ((ceilDiv_le_iff_le_mul hB).mpr hn)) c.isLt
    exact ⟨⟨B * c.val, hc⟩, Fin.ext (Nat.mul_div_cancel_left _ hB)⟩
  · intro j k hbl hexp
    have hdiv : j.val / B = k.val / B := congrArg Fin.val hbl
    have hmod : j.val % B = k.val % B := congrArg Fin.val (E₀.injective hexp)
    exact Fin.ext ((Nat.mod_add_div _ _).symm.trans (by rw [hdiv, hmod, Nat.mod_add_div]))
  · change E₀ _ = a₀
    simp [E₀]

/-- The block rows span an initial relation space of the least possible
dimension, and their coefficient rows span the entire residue space. -/
theorem minimumBlockInitialSpace (a₀ : D) (e : ℕ) (he : 0 < e) :
    ∃ W : Submodule F (D → Fin e → F),
      finrank F W = e ⌈/⌉ Fintype.card D ∧ initialCoefficientSpan W = ⊤ := by
  obtain ⟨block, exp, _, huni, _⟩ := minimumBlockPacking a₀ e he
  let B := Fintype.card D
  let q := e ⌈/⌉ B
  let row (b : Fin q) (u : D) (j : Fin e) : F :=
    if block j = b ∧ exp j = u then 1 else 0
  let W := Submodule.span F (Set.range row)
  have htop : initialCoefficientSpan W = ⊤ := by
    have hsingle (j : Fin e) : (Pi.single j (1:F) : Fin e → F) ∈ initialCoefficientSpan W := by
      have hr : row (block j) ∈ W := Submodule.subset_span ⟨block j, rfl⟩
      have hm := le_iSup (fun u : D => W.map (LinearMap.proj u)) (exp j)
        (Submodule.mem_map_of_mem (f := LinearMap.proj (exp j)) hr)
      have heq : row (block j) (exp j) = Pi.single j (1:F) := by
        funext k
        by_cases hk : k = j
        · subst k
          simp [row]
        · have hn : ¬ (block k = block j ∧ exp k = exp j) := fun h => hk (huni k j h.1 h.2)
          simp [row, hk, hn]
      exact heq ▸ hm
    apply top_unique
    intro v _
    have hv : ∑ j, v j • (Pi.single j (1:F) : Fin e → F) = v := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hv]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hsingle j))
  have hup : finrank F W ≤ q := by
    simpa [W, Set.finrank] using (finrank_range_le_card (R := F) row)
  have hlo := initialCoefficientSpan_finrank W
  rw [htop, finrank_top, finrank_fin_fun] at hlo
  have hB : 0 < B := Fintype.card_pos_iff.mpr ⟨a₀⟩
  exact ⟨W, le_antisymm hup ((ceilDiv_le_iff_le_mul hB).mpr hlo), htop⟩

end HilbertQuarter.Box
