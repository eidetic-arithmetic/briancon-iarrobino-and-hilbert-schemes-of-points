import MeshOptimize
import MeshBranchCost
import MeshPositiveCapacity
import MeshCells

/-!
# Encoding the core copies of positive cubes in the price grid
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset MeshCharge MeshOptimize MeshAssignment Branch
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Lattice (p q : ℕ) (L : J → ℕ) := Σ j, (Fin p ⊕ Fin q → Fin (L j))
abbrev Core (m : ℕ) (L : J → ℕ) (d : ℕ) := Σ j, Fin (positiveCore m (L j) d)

omit [DecidableEq J] in
theorem sum_cube_charge {p q N d : ℕ} {L : J → ℕ}
    (φ : Lattice p q L ↪ Grid p q N) (A B : J → ℕ)
    (hd : ∀ j, d ∣ L j) (hm : 0 < p+q) :
    ∃ a b : Grid p q N → ℕ,
      (∀ j x, a (φ ⟨j,x⟩) = A j ∧ b (φ ⟨j,x⟩) = B j) ∧
      ∀ f : ℕ → ℕ → ℕ, (∑ u ∈ univ.map φ, f (a u) (b u)) =
        d * ∑ i : Core (p+q) L d, f (A i.1) (B i.1) := by
  classical
  let name (u : Grid p q N) : Option J :=
    if h : ∃ v, φ v = u then some (Classical.choose h).1 else none
  let a (u) := (name u).elim 0 A
  let b (u) := (name u).elim 0 B
  have hab (k : Lattice p q L) : a (φ k) = A k.1 ∧ b (φ k) = B k.1 := by
    have h : ∃ v, φ v = φ k := ⟨k,rfl⟩
    have he := φ.injective (Classical.choose_spec h)
    have hn : name (φ k) = some k.1 := by
      unfold name
      rw [dite_eq_left h,he]
    rw [show a (φ k) = A k.1 by simp [a,hn],show b (φ k) = B k.1 by simp [b,hn]]
    exact ⟨rfl,rfl⟩
  refine ⟨a,b,fun j x => hab ⟨j,x⟩,?_⟩
  intro f
  rw [sum_map,Fintype.sum_sigma,Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro j _
  simp_rw [(hab ⟨j,_⟩).1,(hab ⟨j,_⟩).2]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,
    ← mul_assoc]
  change L j ^ (p+q) * _ = (d * positiveCore (p+q) (L j) d) * _
  rw [positiveCore_mul hm (hd j)]

end HilbertQuarter.Mesh
