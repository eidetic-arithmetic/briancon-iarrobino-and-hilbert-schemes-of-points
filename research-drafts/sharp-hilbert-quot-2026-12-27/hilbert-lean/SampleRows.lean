import GenericRank
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Simultaneous interpolation by powers of one field element

Only finitely many powers must be distinct. This also works over the
algebraic closure of a finite field, where every nonzero element has
finite order.
-/
noncomputable section
namespace HilbertQuarter.Sample
open Matrix Polynomial Finset Branch
variable {B K J : Type} [Field K]

theorem powers (K : Type) [Field K] [Infinite K] (s : Finset ℕ) :
    ∃ z : K, Set.InjOn (fun n => z ^ n) (s : Set ℕ) := by
  have hf (m n : ℕ) : {z : K | m ≠ n ∧ z ^ m = z ^ n}.Finite := by
    by_cases h : m = n
    · simp [h]
    have hn : (X : K[X]) ^ m - X ^ n ≠ 0 := by
      intro he
      have het := congrArg natDegree (sub_eq_zero.mp he)
      exact h (by simpa using het)
    apply (finite_setOfPred_isRoot hn).subset
    rintro z ⟨_,hz⟩
    simp [IsRoot,hz]
  have h := s.finite_toSet.biUnion fun m _ => s.finite_toSet.biUnion fun n _ => hf m n
  obtain ⟨z,hz⟩ := h.exists_notMem
  refine ⟨z,?_⟩
  intro m hm n hn e
  exact by_contra fun ne => hz (Set.mem_biUnion hm (Set.mem_biUnion hn ⟨ne,e⟩))

theorem invert (s : Finset B) (v x : B → K) (hv : Set.InjOn v (s : Set B))
    (h : ∀ i < s.card, ∑ b ∈ s, x b * v b ^ i = 0) :
    ∀ b ∈ s, x b = 0 := by
  let f := s.equivFin.symm
  have hi : Function.Injective (fun i => v (f i)) := fun i j e =>
    f.injective (Subtype.ext (hv (f i).property (f j).property e))
  have h0 : (fun i => x (f i)) = 0 := by
    apply eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro i
    exact (f.sum_comp fun b => x b * v b ^ i.val).trans
      ((sum_finset_coe _ s).trans (h _ i.isLt))
  intro b hb
  obtain ⟨j,hj⟩ := f.surjective ⟨b,hb⟩
  simpa [hj] using congrFun h0 j

variable [Fintype B] [DecidableEq J]

def bin (owner : B → J) (deg : B → ℕ) (j : J) (k : ℕ) :=
  univ.filter fun b => owner b = j ∧ deg b = k

abbrev lengths (H m : J → ℕ) (i : Keys m) := H i.1

theorem injective {H m : J → ℕ} {owner : B → J} {deg : B → ℕ} {v : B → K}
    {M : Matrix (Keys (lengths H m)) B K}
    (hh : ∀ b, deg b < H (owner b))
    (hm : ∀ j k, (bin owner deg j k).card ≤ m j)
    (hv : ∀ a b, owner a = owner b → v a = v b → a = b)
    (he : ∀ (j : J) (i : Fin (m j)) (k : Fin (H j)) (b : B),
      M ⟨⟨j,i⟩,k⟩ b = if owner b = j ∧ deg b = k.val then v b ^ i.val else 0) :
    Function.Injective M.mulVec := by
  suffices h : ∀ x, M *ᵥ x = 0 → x = 0 by
    exact fun x y e => sub_eq_zero.mp (h (x-y) (by rw [mulVec_sub,e,sub_self]))
  intro x hx
  funext b
  let j := owner b
  let k : Fin (H j) := ⟨deg b,hh b⟩
  apply invert (bin owner deg j k.val) v x _ _ b (by simp [bin,j,k])
  · intro a ha a' ha' e
    have h1 := (mem_filter.mp ha).2.1
    have h2 := (mem_filter.mp ha').2.1
    exact hv _ _ (h1.trans h2.symm) e
  · intro l hl
    let i : Fin (m j) := ⟨l,hl.trans_le (hm _ _)⟩
    have h := congrFun hx ⟨⟨j,i⟩,k⟩
    simpa [bin,sum_filter,mulVec,dotProduct,he,ite_mul,mul_comm,i] using h

end HilbertQuarter.Sample
