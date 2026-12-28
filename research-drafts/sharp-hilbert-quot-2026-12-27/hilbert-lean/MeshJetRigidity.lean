import MeshRankStability
import InfiniteBox

/-!
# Punctual jet defect from finite mesh saturation

A failed generator position can account for at most one position's
worth of missing monomials. The exact jet-rank identity transfers this
count to the original punctual kernel, even when Borel selection
required a field extension.
-/
noncomputable section
namespace HilbertQuarter.Box
open Finset
open scoped Classical BigOperators

variable {U F : Type} [Fintype U] [DecidableEq U] [Field F] {e n : ℕ}

def jetExponents (U : Type) [Fintype U] [DecidableEq U] (n d : ℕ) : Finset (U → Fin n) :=
  univ.filter fun x => (∑ i, (x i).val) < d

def failedPositions (O : Finset (Idx U e n)) (d : ℕ) : Finset (Fin e) :=
  univ.filter fun j => ∃ x ∈ jetExponents U n d, (j,x) ∉ O

def jetDefect (W : Submodule F (Idx U e n → F)) (d : ℕ) : ℕ :=
  e*(jetExponents U n d).card - jetRank W d

theorem early_at_least_complete (O : Finset (Idx U e n)) (d : ℕ) :
    (e-(failedPositions O d).card) * (jetExponents U n d).card ≤ (early O d).card := by
  let good := (univ : Finset (Fin e)) \ failedPositions O d
  let f (v : good × ↥(jetExponents U n d)) : ↥(early O d) :=
    ⟨(v.1.val,v.2.val),by
      refine mem_filter.mpr ⟨?_,(mem_filter.mp v.2.property).2⟩
      by_contra hn
      exact (mem_sdiff.mp v.1.property).2
        (mem_filter.mpr ⟨mem_univ _,v.2.val,v.2.property,hn⟩)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact Prod.ext (Subtype.ext (congrArg (fun b => b.val.1) hxy))
      (Subtype.ext (congrArg (fun b => b.val.2) hxy))
  simpa only [Fintype.card_prod,Fintype.card_coe,good,card_sdiff,inter_univ,card_univ,Fintype.card_fin]
    using Fintype.card_le_of_injective f hf

theorem jet_defect_le (O : Finset (Idx U e n)) (W : Submodule F (Idx U e n → F)) (d : ℕ)
    (hjet : jetRank W d = (early O d).card) :
    jetDefect W d ≤ (failedPositions O d).card*(jetExponents U n d).card := by
  have hbad : (failedPositions O d).card ≤ e := by
    simpa using card_le_card (subset_univ (failedPositions O d))
  have hlow := early_at_least_complete O d
  have he : e*(jetExponents U n d).card =
      (e-(failedPositions O d).card)*(jetExponents U n d).card +
        (failedPositions O d).card*(jetExponents U n d).card := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hbad]
  rw [jetDefect,hjet,he]
  omega

/-- The near-equality certificate bounds the defect of the original
jet, using the exact rank furnished by the staircase reduction. -/
theorem jet_defect_of_dimension {m : ℕ} (hm : 0 < m) (he : 0 < e) (hn : 0 < n)
    (O : Finset (Idx U e n)) (hO : O.card = n) (W : Submodule F (Idx U e n → F)) (d : ℕ)
    (hjet : jetRank W d = (early O d).card) (cost err : Fin e → ℝ)
    {η δ τ overhead dim : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hδ : 0 < δ) (hτ : τ ≤ 1)
    (hcost : ∀ i, 0 ≤ cost i)
    (hbnd : ∀ i, cost i ≤ Mesh.baseArea m (size O i)/2 + err i)
    (hbad : ∀ i ∈ failedPositions O d, 1-η ≤ (size O i : ℝ)/((n : ℝ)/e) →
      (size O i : ℝ)/((n : ℝ)/e) ≤ 1+η →
      cost i ≤ (1-δ)*(Mesh.baseArea m (size O i)/2) + err i)
    (hdim : dim ≤ overhead + (∑ i, cost i)^2)
    (hnear : overhead + (1-τ)^2 * Mesh.rankDimension m e n ≤ dim) :
    let C := Mesh.baseArea m ((n : ℝ)/e)/2
    Mesh.positionGap m η δ * C * (jetDefect W d : ℝ) ≤
      (τ*(e : ℝ)*C + ∑ i, err i) * ((jetExponents U n d).card : ℝ) := by
  let C := Mesh.baseArea m ((n : ℝ)/e)/2
  let g := Mesh.positionGap m η δ
  let J := (jetExponents U n d).card
  let b := (failedPositions O d).card
  have hb := Mesh.position_charge_of_dimension hm he hn (size O) ((size_sum O).trans hO)
    cost err (failedPositions O d) hη hη₁ hδ hτ hcost hbnd hbad hdim hnear
  have hdef : (jetDefect W d : ℝ) ≤ (b : ℝ)*J := by exact_mod_cast jet_defect_le O W d hjet
  have hc : 0 ≤ g*C := by
    exact mul_nonneg (Mesh.positionGap_pos hm hη hη₁ hδ).le
      (div_nonneg (Mesh.area_nonneg _ (by positivity)) (by norm_num))
  change g*C*(jetDefect W d : ℝ) ≤ _
  calc
    _ ≤ (g*C)*((b : ℝ)*J) := mul_le_mul_of_nonneg_left hdef hc
    _ = (g*C*(b : ℝ))*J := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)

end HilbertQuarter.Box
