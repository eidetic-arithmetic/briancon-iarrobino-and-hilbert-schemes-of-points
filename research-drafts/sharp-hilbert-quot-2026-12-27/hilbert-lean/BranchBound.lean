import PlaneRead

/-!
# The branch estimate for strings of arbitrary finite lengths

There is no lower bound on any truncation and no dependence on the
choice of lengths in the conclusion. All subspaces are included.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join Plucker Invariant Matrix
variable {K F I : Type} [Field K] [Field F] [Algebra K F] [Fintype I] [DecidableEq I]
  {σ : I → Slope} {c : I → K} {side : I → Bool} {H : I → ℕ}

def total (σ : I → Slope) (side : I → Bool) :=
  score σ (group side true) + score σ (group side false)

theorem strings (hf : Generic.Ample K F) (hc : Separate σ c)
    {A : Dir → Matrix (Keys H) (Keys H) F}
    (ha : ∀ j v i, slice i (A j *ᵥ v) =
      atString F (H i) (σ i) (c i) (side i) j (slice i v))
    {W : Submodule F (Keys H → F)} (hw : Kept A W) :
    2 * price K W ≤ total σ side := by
  let h := ∑ i, H i
  have hh (i) : H i ≤ h :=
    Finset.single_le_sum (f := H) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨P,hp⟩ := padding hc h (group side true)
  obtain ⟨Q,hq⟩ := padding hc h (group side false)
  obtain ⟨g,hg,hw',hz⟩ := simultaneous F hc hp hq hh
  let T := LinearMap.funLeft F F g
  let V := W.comap T
  have hV (j) : Fixed (action F P Q j) V := by
    intro v hv
    have he : T (action F P Q j v) = A j *ᵥ T v := by
      funext ⟨i,k⟩
      exact congrFun ((hw' j v i).trans (ha j (T v) i).symm) k
    exact (show T (action F P Q j v) ∈ W by rw [he]; exact hw j (T v) hv)
  have ht : ∀ v, (block (primaryAction F P) (primaryAction F Q) ^ h) v ∈ V := by
    intro v
    change (block (primaryAction F P) (primaryAction F Q) ^ h) v ∘ g ∈ W
    rw [hz]
    exact W.zero_mem
  have hd : price K W ≤ price K V := by
    apply (Nat.cast_le (α := Cardinal)).mp
    rw [price_cast,price_cast]
    apply rational_cost
    have hm := (over K V).map T (fun _ _ => rfl)
    rwa [show V.map T = W from Submodule.map_comap_eq_of_surjective
      (LinearMap.funLeft_surjective_of_injective F F g hg) W] at hm
  exact (Nat.mul_le_mul_left 2 hd).trans ((two_planes hf hp.ready hq.ready ht
    (hV .u) (hV .x) (hV .y)).trans (Nat.add_le_add hp.cost hq.cost))

theorem bound (hc : Separate σ c)
    {A : Dir → Matrix (Keys H) (Keys H) K}
    (ha : ∀ (F : Type) [Field F] [Algebra K F] j v i, slice i (Invariant.extend A F j *ᵥ v) =
      atString F (H i) (σ i) (c i) (side i) j (slice i v)) :
    Bound A ↑(total σ side / 2) :=
  of_ample fun F _ _ h _ hw => strings h hc (ha F) hw

end HilbertQuarter.Branch
