import TwoPlanes

/-!
# The numerical branch data and simultaneous separation
-/
noncomputable section
namespace HilbertQuarter
open Plucker Parameters

theorem Invariant.of_ample {I U K : Type} [Fintype I] [DecidableEq I] [Field K]
    {A : U → Matrix I I K} {b : ℕ}
    (h : ∀ (F : Type) [Field F] [Algebra K F], Generic.Ample K F →
      ∀ (W : Submodule F (I → F)), Kept (Invariant.extend A F) W → 2 * price K W ≤ b) :
    Invariant.Bound A ↑(b/2) := by
  intro L _ _ W hw
  obtain ⟨v,hv⟩ := Generic.tuple (Generic.ample L L) Unit
  obtain ⟨V,hV,_,hc⟩ := Invariant.fresh_lift (hv.transcendental ()) W hw
  rw [hc]
  apply (restrict (K := K) _ (code V)).trans
  change cost K V ≤ _
  rw [← price_cast,Nat.cast_le]
  have := h _ (Generic.ample K L) V hV
  omega

namespace Branch
open Finset Polynomial

structure Slope where
  a : ℕ
  d : ℕ
  ha : 0 < a
  hd : 0 < d
  cop : Nat.Coprime a d

def Slope.hit (i j : Slope) := min (i.a*j.d) (i.d*j.a)
def Slope.fee (i : Slope) := error i.a i.d

theorem Slope.symm (i j : Slope) : i.hit j = j.hit i := by
  rw [hit,hit,min_comm,Nat.mul_comm i.a,Nat.mul_comm i.d]

variable {K I : Type} [Field K] {σ : I → Slope} {c : I → K}

def score (σ : I → Slope) (s : Finset I) :=
  ∑ i ∈ s, (2*(σ i).fee + ∑ j ∈ s, (σ i).hit (σ j))

theorem score_add [DecidableEq I] (s : Finset I) (i : I) (hi : i ∉ s) :
    score σ (insert i s) = score σ s + 2 * (σ i).fee + (σ i).a*(σ i).d +
      2 * ∑ j ∈ s, (σ i).hit (σ j) := by
  have he : (σ i).hit (σ i) = (σ i).a * (σ i).d := by simp [Slope.hit,Nat.mul_comm]
  have hh : (∑ j ∈ s, (σ j).hit (σ i)) = ∑ j ∈ s, (σ i).hit (σ j) :=
    sum_congr rfl (fun j _ => Slope.symm _ _)
  simp only [score,sum_insert hi,he,sum_add_distrib,hh]
  omega

structure Separate (σ : I → Slope) (c : I → K) : Prop where
  nz : ∀ i, c i ≠ 0
  powers : ∀ k i j, i ≠ j → c i ^ (σ k).d ≠ c j ^ (σ k).d

theorem Separate.inj (hc : Separate σ c) : Function.Injective c := by
  intro i j he
  by_contra hn
  exact hc.powers i i j hn (by rw [he])

theorem separate (K : Type) [Field K] [Infinite K] [Fintype I] (σ : I → Slope) :
    ∃ c : I → K, Separate σ c := by
  classical
  suffices h : ∀ s : Finset I, ∃ c : I → K, (∀ i ∈ s, c i ≠ 0) ∧
      ∀ k, Set.InjOn (fun i => c i ^ (σ k).d) (s : Set I) by
    obtain ⟨c,hc,hj⟩ := h univ
    exact ⟨c,fun i => hc i (mem_univ _),fun k i j h he =>
      h (hj k (mem_univ _) (mem_univ _) he)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,hj⟩ := ih
    have hf (k i : I) : {z : K | z ^ (σ k).d = c i ^ (σ k).d}.Finite := by
      apply (finite_setOfPred_isRoot (X_pow_sub_C_ne_zero (σ k).hd (c i ^ (σ k).d))).subset
      intro z hz
      simpa [IsRoot,sub_eq_zero] using (show z ^ (σ k).d = c i ^ (σ k).d from hz)
    have ht := (Set.finite_univ (α := I)).biUnion
      fun k _ => s.finite_toSet.biUnion fun i _ => hf k i
    obtain ⟨z,hz⟩ := (ht.insert 0).exists_notMem
    have hn (k i : I) (hi : i ∈ s) : z ^ (σ k).d ≠ c i ^ (σ k).d := fun e =>
      hz (Set.mem_insert_of_mem _ (Set.mem_biUnion (Set.mem_univ k)
        (Set.mem_biUnion (show i ∈ (s : Set I) from hi) e)))
    have ne (i : I) (hi : i ∈ s) : i ≠ a := fun he => ha (he ▸ hi)
    refine ⟨Function.update c a z,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · rw [Function.update_self]
        exact fun e => hz (Set.mem_insert_iff.mpr (.inl e))
      rw [Function.update_of_ne (ne i h)]
      exact hc i h
    · intro k i hi j hj' he
      dsimp only at he
      rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj' with rfl | hj'
      · rfl
      · rw [Function.update_self,Function.update_of_ne (ne j hj')] at he
        exact (hn _ j hj' he).elim
      · rw [Function.update_self,Function.update_of_ne (ne i hi')] at he
        exact (hn _ i hi' he.symm).elim
      · rw [Function.update_of_ne (ne i hi'),Function.update_of_ne (ne j hj')] at he
        exact hj k hi' hj' he

end Branch
end HilbertQuarter
