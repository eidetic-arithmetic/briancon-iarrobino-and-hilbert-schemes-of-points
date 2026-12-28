import GenericPoint
import ProfileCost

/-!
# Growing a full stable flag with enough independent parameters

At each step, choose a generic line in the kernel on the remaining
quotient. Even if a line lies in a deeper image, the calculated loss
in the correction is bounded by twice the cost of this line.
-/
noncomputable section
namespace HilbertQuarter.Generic
open Module Plucker ChainCost PowerProfile Join
variable {K F I : Type} [Field K] [Field F] [Algebra K F] [Fintype I] [DecidableEq I]
  {W B : Submodule F (I → F)} {U X : End F (I → F)}
  {C : ℕ → Submodule F (I → F)} {m : ℕ}

structure Between (U : End F (I → F)) (W B : Submodule F (I → F))
    (C : ℕ → Submodule F (I → F)) : Prop where
  start : C 0 = B
  mono : Monotone C
  last : ∃ s, C s = W
  le : ∀ t, C t ≤ W
  step : ∀ t, finrank F (C (t+1)) ≤ finrank F (C t) + 1
  fixed : ∀ t, Fixed U (C t)

def prepend (B : Submodule F (I → F)) (C : ℕ → Submodule F (I → F)) :
    ℕ → Submodule F (I → F)
  | 0 => B
  | k+1 => C k

omit [Fintype I] [DecidableEq I] in
theorem Between.first {D : Submodule F (I → F)} (h : Between U W D C) (hb : Fixed U B)
    (hl : B ≤ D) (hd : finrank F D = finrank F B + 1) : Between U W B (prepend B C) := by
  obtain ⟨s,hs⟩ := h.last
  refine ⟨rfl,monotone_nat_of_le_succ ?_,⟨s+1,hs⟩,?_,?_,?_⟩
  · rintro (_|k)
    · exact hl.trans h.start.ge
    · exact h.mono (Nat.le_succ k)
  · rintro (_|k)
    · exact (hl.trans h.start.ge).trans (h.le 0)
    · exact h.le k
  · rintro (_|k)
    · exact (congrArg (fun V : Submodule F (I → F) => finrank F V) h.start).trans hd |>.le
    · exact h.step k
  · rintro (_|k)
    · exact hb
    · exact h.fixed k

theorem collected (K : Type) [Field K] [Algebra K F]
    {C' : ℕ → Submodule F (I → F)} (hB : ∃ s, C' s = B)
    (hC : ∀ t, ∃ s, C' s = C t) {z : ℕ} (hz : ↑z ≤ book (fieldOf K B) C) :
    ↑(price K B + z) ≤ book K C' := by
  rw [Nat.cast_add,price_cast]
  apply (add_le_add le_rfl hz).trans
  unfold cost book fieldOf
  rw [← Parameters.merge]
  apply Parameters.rational
  rintro (i | ⟨t,i⟩)
  · obtain ⟨s,hs⟩ := hB
    exact (Plucker.over_iff _ _).mp (hs ▸ ChainCost.over K C' s) i
  · obtain ⟨s,hs⟩ := hC t
    exact (Plucker.over_iff _ _).mp (hs ▸ ChainCost.over K C' s) i

theorem grow (h : Stable U W B) (hm : U^m = 0) (r : ℕ)
    (hr : finrank F W - finrank F B = r) (K : Type) [Field K] [Algebra K F]
    (hK : Ample K F) (hb : Defined (⊥ : IntermediateField K F) B) :
    ∃ C, Between U W B C ∧ ∃ z : ℕ, ↑z ≤ book K C ∧ extra U W B m ≤ 2*z := by
  induction r generalizing B K with
  | zero =>
    have he : B = W := Submodule.eq_of_le_of_finrank_eq h.le (by
      have := Submodule.finrank_mono h.le
      omega)
    subst B
    refine ⟨fun _ => W,⟨rfl,monotone_const,⟨0,rfl⟩,fun _ => le_rfl,fun _ => by simp,
      fun _ => h.big⟩,0,by simp,?_⟩
    rw [no_steps U W h.big]
  | succ r ih =>
    have hl : B < W := lt_of_le_of_ne h.le (fun e => by rw [e,Nat.sub_self] at hr; omega)
    obtain ⟨D,hB,hD,hd,hp⟩ := line hK hb (open_room h hl hm)
    have hs : Stable U W D := ⟨hD.trans inf_le_left,h.big,fun _ ha => hB (hD ha).2⟩
    have hp' := PowerProfile.step h hm hB hD hd hp
    obtain ⟨C,hC,z,hz,he⟩ := ih hs (by omega) (fieldOf K D)
      (hK.more (code D)) (known (Plucker.over K D))
    refine ⟨prepend B C,hC.first h.small hB hd,price K D + z,
      collected K ⟨1,hC.start⟩ (fun t => ⟨t+1,rfl⟩) hz,by omega⟩

theorem full (h : Stable U W (W.map X)) (hm : U^m = 0)
    (hK : Ample K F) (rx : Invariant.Rational K X) :
    ∃ C, Full W X U C ∧ ∃ z : ℕ, ↑(price K W + z) ≤ book K C ∧
      extra U W (W.map X) m ≤ 2*z := by
  have hd := (Plucker.over K W).map X (rx _)
  obtain ⟨C,hC,z,hz,he⟩ := grow h hm _ rfl (fieldOf K W) (hK.more (code W)) (known hd)
  exact ⟨C,⟨hC.start,hC.mono,hC.last,hC.le,hC.step,hC.fixed⟩,z,
    collected K hC.last (fun t => ⟨t,rfl⟩) hz,he⟩

end HilbertQuarter.Generic
