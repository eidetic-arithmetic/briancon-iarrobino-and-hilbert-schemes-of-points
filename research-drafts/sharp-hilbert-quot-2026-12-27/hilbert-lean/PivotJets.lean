import BoxTail
import Records

/-!
# Exact jet ranks from degree-compatible pivots
-/
noncomputable section
namespace HilbertQuarter.Box
open Plucker Echelon Matrix Module
variable {U F J : Type} [Fintype U] [DecidableEq U] [Field F] [Fintype J] [DecidableEq J]
  {n e : ℕ} {a : Idx U e n → ℕ} {p : J → Idx U e n} {X : Matrix (Idx U e n) J F}

def early (O : Finset (Idx U e n)) (d : ℕ) := O.filter fun b => degree b < d

def truncate (p : J → Idx U e n) (X : Matrix (Idx U e n) J F) (d : ℕ) :
    (Idx U e n → F) →ₗ[F] (early (standard p) d → F) where
  toFun v b := v b - X.mulVecLin (v ∘ p) b
  map_add' v w := by
    have h : (v + w) ∘ p = v ∘ p + w ∘ p := rfl
    ext
    rw [h,map_add]
    simp [sub_add_sub_comm]
  map_smul' t v := by
    have h : (t • v) ∘ p = t • (v ∘ p) := rfl
    ext
    rw [h,map_smul]
    simp [mul_sub]

omit [DecidableEq J] in
theorem onto (p : J → Idx U e n) (X : Matrix (Idx U e n) J F) (d : ℕ) :
    Function.Surjective (truncate p X d) := by
  intro y
  let R := early (standard p) d
  let v := fun b => if h : b ∈ R then y ⟨b,h⟩ else 0
  have hv : v ∘ p = 0 := by
    ext j
    have hn : p j ∉ R := fun he => (mem_standard _).mp (Finset.mem_filter.mp he).1 ⟨j,rfl⟩
    simp [v,hn]
  refine ⟨v,funext fun b => ?_⟩
  change v b - X.mulVecLin (v ∘ p) b = y b
  rw [hv,map_zero,Pi.zero_apply,sub_zero]
  exact dite_eq_left b.property

theorem truncate_ker (h : Ordered a p X)
    (ha : ∀ b c, degree b < degree c → a b < a c) (d : ℕ) :
    LinearMap.ker (truncate p X d) = space X ⊔ tailSpace F U e n d := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    let w := X.mulVecLin (v ∘ p)
    refine Submodule.mem_sup.mpr ⟨w,⟨_,rfl⟩,v-w,?_,add_sub_cancel _ _⟩
    intro b hb
    by_contra! hl
    by_cases hs : b ∈ standard p
    · exact hb (congrFun hv ⟨b,Finset.mem_filter.mpr ⟨hs,hl⟩⟩)
    · rw [mem_standard,not_not] at hs
      obtain ⟨j,rfl⟩ := hs
      exact hb (sub_eq_zero.mpr (congrFun (project h.pivot (v ∘ p)) j).symm)
  · apply sup_le
    · intro v hv
      apply LinearMap.mem_ker.mpr
      ext b
      exact sub_eq_zero.mpr (congrFun (expand h.pivot hv).symm b)
    · intro v hv
      apply LinearMap.mem_ker.mpr
      ext b
      have hl := (Finset.mem_filter.mp b.property).2
      have hz : v b = 0 := by
        by_contra he
        exact hl.not_ge (hv _ he)
      change v b - (X *ᵥ (v ∘ p)) b = 0
      rw [hz,mulVec,dotProduct,Finset.sum_eq_zero,sub_zero]
      intro j _
      by_contra ne
      obtain ⟨hx,hv'⟩ := mul_ne_zero_iff.mp ne
      exact (ha b (p j) (hl.trans_le (hv _ hv'))).not_ge (h.later _ _ hx)

theorem jet_eq (h : Ordered a p X)
    (ha : ∀ b c, degree b < degree c → a b < a c) (d : ℕ) :
    jetRank (space X) d = (early (standard p) d).card := by
  unfold jetRank
  rw [← truncate_ker h ha d,(LinearMap.quotKerEquivOfSurjective (truncate p X d)
    (onto p X d)).finrank_eq,finrank_pi,Fintype.card_coe]

end HilbertQuarter.Box
