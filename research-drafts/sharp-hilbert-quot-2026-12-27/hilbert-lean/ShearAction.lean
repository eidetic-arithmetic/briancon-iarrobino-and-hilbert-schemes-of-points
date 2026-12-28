import BoxTail
import Shear

/-!
# Change of linear coordinates on actual kernels

The rectangular box itself has no general linear group action. Shears
intertwine the shifts modulo the n-th tail, which every kernel of
colength n contains. They preserve all jet ranks as well as cost.
-/
noncomputable section
namespace HilbertQuarter.Box
open Matrix Module Plucker
variable {U K F : Type} [Fintype U] [DecidableEq U] [Field K] [Field F] [Algebra K F]
  {n e : ℕ} [NeZero n] {i j : U} {w : U → ℕ} {c : Fin e → ℕ}

theorem shear_rat (h : i ≠ j) (t : K) :
    Invariant.Rational K (shear e n i j (algebraMap K F t)).mulVecLin := by
  intro E
  apply commute_matrix
  intro a b
  by_cases hz : shear e n i j (algebraMap K F t) a b = 0
  · rw [hz]
    exact E.zero_mem
  obtain ⟨k,hj,hi,rfl⟩ := shear_support h hz
  rw [shear_at h]
  exact E.mul_mem (E.natCast_mem _) (pow_mem (E.algebraMap_mem t) _)

theorem shear_tail (ha : Function.Injective (weight (n := n) w c)) (h : w i < w j)
    (t : F) (d : ℕ) :
    (tailSpace F U e n d).map (shear e n i j t).mulVecLin = tailSpace F U e n d := by
  have hi := shear_injective ha h t
  apply Submodule.eq_of_le_of_finrank_eq _ (Submodule.equivMapOfInjective _ hi _).finrank_eq.symm
  apply Submodule.map_le_iff_le_comap.mpr
  apply tail_le
  intro b hb
  rw [Submodule.mem_comap,mulVecLin_apply,mulVec_single_one]
  intro a hn
  exact hb.trans_eq (shear_degree (fun he => h.ne (congrArg w he)) hn).symm

theorem shear_jet (ha : Function.Injective (weight (n := n) w c)) (h : w i < w j)
    (t : F) (W : Submodule F (Idx U e n → F)) (d : ℕ) :
    jetRank (W.map (shear e n i j t).mulVecLin) d = jetRank W d := by
  have he := (Submodule.equivMapOfInjective _ (shear_injective ha h t)
    (W ⊔ tailSpace F U e n d)).finrank_eq
  rw [Submodule.map_sup,shear_tail ha h] at he
  unfold jetRank
  apply Nat.add_right_cancel (m := finrank F ↥(W ⊔ tailSpace F U e n d))
  rw [Submodule.finrank_quotient_add_finrank,he,Submodule.finrank_quotient_add_finrank]

def changed (i j : U) (t : F) (l : U) : Module.End F (Idx U e n → F) :=
  if l = j then mixed i j t else action F U e n l

theorem shear_step (i j : U) (t : F) (b : Idx U e n) (l : U)
    (h : (b.2 l).val + 1 < n) :
    (shear e n i j t).mulVecLin (action F U e n l (Pi.single b 1)) =
      changed i j t l ((shear e n i j t).mulVecLin (Pi.single b 1)) := by
  rw [move,dite_eq_left h,shear_axis,shear_axis,changed]
  by_cases hl : l = j
  · subst l
    simp [set,pow_succ',mul_apply_eq_comp]
  · rw [ite_eq_right hl]
    have he : (set b l ⟨_,h⟩).2 j = b.2 j := by simp [set,Ne.symm hl]
    have hv : Pi.single (set (set b l ⟨_,h⟩) j 0) 1 =
        action F U e n l (Pi.single (set b j 0) 1) := by
      rw [move]
      simp [set,hl,h,Function.update_comm hl]
    rw [he,hv]
    have hc : Commute (mixed i j t) (action F U e n l) :=
      ((commute i l).smul_left t).add_left (commute j l)
    exact LinearMap.congr_fun (hc.pow_left _).eq _

omit [NeZero n] in
theorem changed_raise (i j l : U) (t : F) {v : Idx U e n → F} {d : ℕ}
    (hv : v ∈ tailSpace F U e n d) : changed i j t l v ∈ tailSpace F U e n (d+1) := by
  rw [changed]
  split
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (raise i hv)) (raise j hv)
  · exact raise l hv

variable {W : Submodule F (Idx U e n → F)}

theorem shear_kept (ha : Function.Injective (weight (n := n) w c)) (h : w i < w j)
    (t : F) (hw : Kept (nil F U e n) W) (ht : tailSpace F U e n n ≤ W) :
    Kept (nil F U e n) (W.map (shear e n i j t).mulVecLin) := by
  let S := (shear e n i j t).mulVecLin
  let Y := W.map S
  have ht' : tailSpace F U e n n ≤ Y := by
    rw [← shear_tail ha h t n]
    exact Submodule.map_mono ht
  have he (l : U) : Y.mkQ.comp (S.comp (action F U e n l)) =
      Y.mkQ.comp ((changed i j t l).comp S) := by
    apply (Pi.basisFun F (Idx U e n)).ext
    intro b
    simp only [Pi.basisFun_apply,LinearMap.comp_apply]
    by_cases hx : (b.2 l).val + 1 < n
    · rw [show S = _ from rfl,shear_step _ _ _ _ _ hx]
    rw [move,dite_eq_right hx,map_zero,map_zero]
    symm
    apply (Submodule.Quotient.mk_eq_zero Y).mpr
    have hd : n - 1 ≤ degree b := by
      have hg : (b.2 l).val ≤ degree b :=
        Finset.single_le_sum (f := fun k => (b.2 k).val) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)
      omega
    have hs : S (Pi.single b 1) ∈ tailSpace F U e n (n-1) := by
      rw [← shear_tail ha h t (n-1)]
      exact ⟨_,axis_tail hd,rfl⟩
    have hr := changed_raise i j l t hs
    rw [Nat.sub_add_cancel (NeZero.one_le : 1 ≤ n)] at hr
    exact ht' hr
  have hc (l : U) (v) (hv : v ∈ Y) : changed i j t l v ∈ Y := by
    obtain ⟨x,hx,rfl⟩ := hv
    apply (Submodule.Quotient.mk_eq_zero Y).mp
    exact (LinearMap.congr_fun (he l) x).symm.trans
      ((Submodule.Quotient.mk_eq_zero Y).mpr ⟨_,hw l x hx,rfl⟩)
  intro l v hv
  change action F U e n l v ∈ Y
  have hn : i ≠ j := fun e => h.ne (congrArg w e)
  have hi : action F U e n i v ∈ Y := by simpa [changed,hn] using hc i v hv
  by_cases hl : l = j
  · subst l
    have hu := Y.sub_mem (hc j v hv) (Y.smul_mem t hi)
    simpa [changed,mixed,action] using hu
  · simpa [changed,hl,action] using hc l v hv

end HilbertQuarter.Box
