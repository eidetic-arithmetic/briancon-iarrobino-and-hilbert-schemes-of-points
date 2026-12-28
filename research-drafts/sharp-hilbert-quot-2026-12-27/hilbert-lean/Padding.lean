import BranchOrders

/-!
# Choosing padding for an arbitrary finite plane

The original orders, multiplicities and branch constants are preserved.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Finset
variable {K I : Type} [Field K] {σ : I → Slope} {c : I → K}

def Ray.slope (r : Ray K) : Slope := ⟨r.a,r.d,r.ha,r.hd,r.cop⟩

structure Packed (h : ℕ) (σ : I → Slope) (c : I → K) (s : Finset I)
    (P : List (Ray K)) : Prop where
  ready : Ready h P
  locate : ∀ i ∈ s, ∃ r ∈ P, r.slope = σ i ∧ r.c = c i
  cost : energy P ≤ score σ s

theorem padding [Fintype I] (hc : Separate σ c) (h : ℕ) (s : Finset I) :
    ∃ P, Packed h σ c s P := by
  classical
  let B := ∑ i, ∑ j, (σ i).hit (σ j)
  have hb (i j) : (σ i).hit (σ j) ≤ B :=
    (single_le_sum (f := fun k => (σ i).hit (σ k)) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (f := fun l => ∑ k, (σ l).hit (σ k))
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  suffices hs : ∃ P, Packed h σ c s P ∧
      (∀ r ∈ P, h + B ≤ r.m ∧ ∃ i ∈ s, r.slope = σ i ∧ r.c = c i) ∧
      ∀ τ, (P.map fun r => Slope.hit τ r.slope).sum = ∑ i ∈ s, τ.hit (σ i) from
    hs.imp fun _ e => e.1
  induction s using Finset.induction_on with
  | empty => exact ⟨[],⟨by simp [Ready],by simp,by simp [energy,planeFee,widthSum,score]⟩,
      by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,hp,hP,hs⟩ := ih
    let M := h + (P.map Ray.m).sum + 1 + B
    let r : Ray K := ⟨(σ i).a,(σ i).d,M,c i,(σ i).ha,(σ i).hd,(σ i).cop,hc.nz i⟩
    have he : r.slope = σ i := rfl
    have hi' : h + 1 ≤ r.m := by change h+1 ≤ M; unfold M; omega
    refine ⟨r :: P,⟨ready_cons.mpr ⟨hi',?_,hp.ready⟩,?_,?_⟩,?_,?_⟩
    · intro r' hr
      obtain ⟨hm,j,hj,hj',hg⟩ := hP _ hr
      refine ⟨?_,?_,?_⟩
      · have hjm : r'.m ≤ (P.map Ray.m).sum :=
          List.single_le_sum (fun k _ => Nat.zero_le k) _ (List.mem_map_of_mem hr)
        change h + r'.m + 1 ≤ M
        unfold M
        omega
      · change h + r.slope.hit r'.slope ≤ _
        rw [he,hj']
        exact (Nat.add_le_add_left (hb _ _) _).trans hm
      · intro _
        rw [hg]
        exact hc.powers i i j (fun e => hi (e.symm ▸ hj))
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · exact ⟨r,List.mem_cons_self,he,rfl⟩
      obtain ⟨t,ht,ht'⟩ := hp.locate j hj'
      exact ⟨t,List.mem_cons_of_mem _ ht,ht'⟩
    · rw [score_add s i hi]
      have ht : energy (r :: P) = energy P + 2 * (σ i).fee + (σ i).a +
          2 * ∑ j ∈ s, (σ i).hit (σ j) := by
        rw [← hs]
        change 2 * ((σ i).fee + planeFee P + (P.map fun t => (σ i).hit t.slope).sum) +
          (r.a + widthSum P) = 2 * planeFee P + widthSum P + 2 * (σ i).fee + r.a + _
        ring
      rw [ht]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hp.cost _)
        (Nat.le_mul_of_pos_right _ (σ i).hd)) _
    · intro r' hr
      rcases List.mem_cons.mp hr with rfl | hm
      · refine ⟨?_,i,mem_insert_self _ _,he,rfl⟩
        change h + B ≤ M
        unfold M
        omega
      obtain ⟨hk,j,hj,hj'⟩ := hP _ hm
      exact ⟨hk,j,mem_insert_of_mem hj,hj'⟩
    · intro τ
      rw [List.map_cons,List.sum_cons,hs,sum_insert hi,he]

end HilbertQuarter.Branch
