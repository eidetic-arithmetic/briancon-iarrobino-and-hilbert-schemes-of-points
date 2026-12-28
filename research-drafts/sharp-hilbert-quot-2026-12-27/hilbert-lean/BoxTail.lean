import BoxPunctual
import BoxOrder

/-!
# The total-degree filtration in the finite box

All kernels of colength n contain the n-th tail. The dimensions after
adding lower tails record the cumulative Hilbert function.
-/
noncomputable section
namespace HilbertQuarter.Box
open Plucker Monomial Module ChartPoints ChartRing
open scoped Classical
variable {U F : Type} [Field F] [Fintype U] [DecidableEq U] {n e m d : ℕ}

def tailSpace (F U : Type) [Field F] [Fintype U] (e n d : ℕ) :
    Submodule F (Idx U e n → F) where
  carrier := {v | ∀ b, v b ≠ 0 → d ≤ degree b}
  add_mem' := by
    intro v w hv hw b h
    by_cases he : v b = 0
    · exact hw b (by simpa [he] using h)
    · exact hv b he
  zero_mem' := fun _ ne => False.elim (ne rfl)
  smul_mem' := fun _ v hv b ne => hv b fun h => ne (by simp [h])

def jetRank (W : Submodule F (Idx U e n → F)) (d : ℕ) :=
  finrank F ((Idx U e n → F) ⧸ (W ⊔ tailSpace F U e n d))

omit [DecidableEq U] in
theorem axis_tail {b : Idx U e n} (hb : d ≤ degree b) :
    Pi.single b 1 ∈ tailSpace F U e n d := by
  intro i hi
  by_cases he : i = b
  · exact he.symm ▸ hb
  · simp [he] at hi

theorem tail_le {W : Submodule F (Idx U e n → F)}
    (h : ∀ b, d ≤ degree b → Pi.single b 1 ∈ W) : tailSpace F U e n d ≤ W := by
  intro v hv
  rw [← (Pi.basisFun F (Idx U e n)).sum_repr v]
  apply W.sum_mem
  intro b _
  rw [Pi.basisFun_repr,Pi.basisFun_apply]
  by_cases he : v b = 0
  · simp [he]
  exact W.smul_mem _ (h b (hv b he))

theorem raise (i : U) {v : Idx U e n → F} (hv : v ∈ tailSpace F U e n d) :
    action F U e n i v ∈ tailSpace F U e n (d+1) := by
  have he : tailSpace F U e n d ≤ (tailSpace F U e n (d+1)).comap (action F U e n i) := by
    apply tail_le
    intro b hb
    rw [Submodule.mem_comap,move]
    split
    · apply axis_tail
      rw [degree_step]
      omega
    · exact Submodule.zero_mem _
  exact he hv

attribute [local instance] varType
variable [NeZero n]

theorem reaches (W : Submodule F (Idx (Var m) e n → F))
    (hw : Kept (nil F (Var m) e n) W) (b : Idx (Var m) e n) :
    ∃ (j : Fin e) (w : List (Var m)), w.length = degree b ∧
      applyWord (induced W hw) (qgen W j) w = W.mkQ (Pi.single b 1) := by
  induction b using reach with
  | base j => exact ⟨j,[],by simp [degree],rfl⟩
  | hs b i h ih =>
    obtain ⟨j,w,he,hy⟩ := ih
    refine ⟨j,i::w,by rw [List.length_cons,he,degree_step],?_⟩
    rw [applyWord,hy,induced_apply,move,dite_eq_left h]

theorem contains_tail (W : Submodule F (Idx (Var m) e n → F))
    (hw : Kept (nil F (Var m) e n) W) (hd : n + finrank F W = Fintype.card (Idx (Var m) e n)) :
    tailSpace F (Var m) e n n ≤ W := by
  have hq : finrank F (Q W) = n := by
    apply Nat.add_right_cancel (m := finrank F W)
    rw [hd]
    exact W.finrank_quotient_add_finrank.trans (finrank_pi F)
  apply tail_le
  intro b hb
  obtain ⟨j,w,he,hw'⟩ := reaches W hw b
  have hh := WordFiltration.cutoff (induced W hw)
    (fun j w => applyWord (induced W hw) (qgen W j) w)
    (fun _ _ _ => rfl) (induced_ends W hw) j w (by rw [hq,he]; exact hb)
  exact (Submodule.Quotient.mk_eq_zero W).mp (hw'.symm.trans hh)

end HilbertQuarter.Box
