import HilbertMax.ShearFrame

/-!
# Simultaneous stability by maximizing one integer

All stairs in the optimization are inside a fixed degree bound. An
elementary shear followed by monomial specialization preserves membership
in the comparison class. At a maximizer every pair of variables must
already satisfy the stability condition. The passage to characteristic
zero is only for coefficient counting in an arrow space.
-/

noncomputable section
namespace HilbertMax
open Module Finset

variable {r M : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)}

theorem stable_specialization (hI : Vanish I M) :
    ∃ D : Finset (Exp r), IsLowerSet (↑D : Set (Exp r)) ∧ Stable D ∧
      D.card = lengthK I ∧ tang I ≤ finrank ℚ (arrows ℚ D) ∧
      ∀ k, (∀ a ∈ D, deg a < k) → Vanish I k := by
  classical
  obtain ⟨w,hw⟩ := orderedWeight_exists r M
  let P := fun D : Finset (Exp r) => IsLowerSet (↑D : Set (Exp r)) ∧
    D.card = lengthK I ∧ tang I ≤ finrank ℚ (arrows ℚ D) ∧
    ∀ k, (∀ a ∈ D, deg a < k) → Vanish I k
  let S := (simplex r M).powerset.filter P
  have he (D : Finset (Exp r)) : D ∈ S ↔ D ⊆ simplex r M ∧ P D := by
    unfold S; rw [mem_filter,mem_powerset]
  have hs : S.Nonempty := by
    obtain ⟨D,hl,hsub,hc,ht,hv,_⟩ := monomial_max hI hw
    rw [arrows_field_independent K ℚ] at ht
    exact ⟨D,(he D).mpr ⟨hsub,hl,hc,ht,hv⟩⟩
  obtain ⟨D,hD,hmax⟩ := S.exists_max_image (fun E => ∑ a ∈ E,w a) hs
  obtain ⟨hM,hl,hc,ht,hv⟩ := (he D).mp hD
  refine ⟨D,hl,?_,hc,ht,hv⟩
  intro a i j hij ha
  refine shear_step_stable (K := ℚ) hl hij hw hM ?_ a ha
  have hJ : Vanish (sheared hl hij ℚ) M := sheared_vanish hl hij (hw.index _ _ hij) hM
  obtain ⟨E,hlE,hME,hcE,htE,hvE,ho⟩ := monomial_max hJ hw
  have hE : E ∈ S := by
    rw [sheared_length,hc] at hcE
    rw [sheared_tang] at htE
    refine (he E).mpr ⟨hME,hlE,hcE,ht.trans htE,?_⟩
    intro k hk
    obtain ⟨B⟩ := sheared_frame (K := ℚ) hl hij (hw.index _ _ hij)
    exact hv k (fun b hb => mem_simplex.mp (B.subset_simplex (hvE k hk) hb))
  exact fun F hF => (ho F hF).trans (hmax E hE)

end HilbertMax
