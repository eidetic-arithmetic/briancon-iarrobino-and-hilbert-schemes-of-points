import InvariantBound

/-!
# Discarding forced coordinates

Outside the band, each coordinate axis belongs to the subspace or its
coordinate vanishes identically on it. Restriction to the band then
retains all the parameters, including mixed terms between positions.
-/
noncomputable section
namespace HilbertQuarter.Band
open Plucker Parameters Matrix

variable {I U F K : Type} [Field K] [Field F] [Algebra K F]
    [Fintype I] [DecidableEq I]

def includeVec (s : Finset I) : (s → F) →ₗ[F] (I → F) where
  toFun x i := if h : i ∈ s then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases hi : i ∈ s <;> simp [hi]
  map_smul' c x := by ext i; by_cases hi : i ∈ s <;> simp [hi]

def cut (s : Finset I) (A : U → Matrix I I F) (u : U) :=
  (A u).submatrix (Subtype.val : s → I) (Subtype.val : s → I)

def Forced (s : Finset I) (W : Submodule F (I → F)) : Prop :=
  ∀ i, i ∉ s → Pi.single i 1 ∈ W ∨ ∀ x ∈ W, x i = 0

theorem supported {W : Submodule F (I → F)} (x : I → F)
    (h : ∀ i, x i ≠ 0 → Pi.single i 1 ∈ W) : x ∈ W := by
  have he : (∑ i, x i • (Pi.single i 1 : I → F)) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he]
  apply W.sum_mem
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  · exact W.smul_mem _ (h i hi)

variable {s : Finset I} {W : Submodule F (I → F)}

theorem Forced.remove (h : Forced s W) {x : I → F} (hx : x ∈ W) :
    includeVec s (x ∘ Subtype.val) ∈ W := by
  have hm : x - includeVec s (x ∘ Subtype.val) ∈ W := by
    apply supported
    intro i hi
    by_cases hs : i ∈ s
    · simp [includeVec,hs] at hi
    exact (h i hs).resolve_right fun hz => hi (by simp [includeVec,hs,hz x hx])
  exact (W.sub_mem_iff_right hx).mp hm

theorem restrict_action (s : Finset I) (A : U → Matrix I I F) (u : U) (x : s → F) :
    (A u *ᵥ includeVec s x) ∘ (Subtype.val : s → I) = cut s A u *ᵥ x := by
  funext i
  change ∑ j, A u i j * includeVec s x j = ∑ j : s, A u i j * x j
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [includeVec,hj]),
    Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl fun j _ => by simp [includeVec,j.property]

theorem Forced.kept (h : Forced s W) {A : U → Matrix I I F} (ha : Kept A W) :
    Kept (cut s A) (W.comap (includeVec s)) := by
  intro u x hx
  rw [← restrict_action]
  exact h.remove (ha u _ hx)

theorem Forced.defined (h : Forced s W) (E : IntermediateField K F)
    (he : Defined E (W.comap (includeVec s))) : Defined E W := by
  intro f x hx
  have hm : includeVec s (f ∘ (x ∘ Subtype.val)) ∈ W := he f _ (h.remove hx)
  suffices hs : f ∘ x - includeVec s (f ∘ (x ∘ Subtype.val)) ∈ W from
    (W.sub_mem_iff_left hm).mp hs
  apply supported
  intro i hi
  by_cases hs : i ∈ s
  · simp [includeVec,hs] at hi
  exact (h i hs).resolve_right fun hz => hi (by simp [includeVec,hs,hz x hx])

theorem Forced.cost_le (K : Type) [Field K] [Algebra K F] (h : Forced s W) :
    cost K W ≤ cost K (W.comap (includeVec s)) :=
  rational_cost (h.defined _ (over K _))

end HilbertQuarter.Band
