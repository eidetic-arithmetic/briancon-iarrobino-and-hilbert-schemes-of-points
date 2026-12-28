import HomProfile

/-!
# Change in the flag correction under a one-dimensional quotient
-/
noncomputable section
namespace HilbertQuarter.PowerProfile
open Module Join
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  {A B C : Submodule F V} {U : End F V} {m : ℕ}

def extra (U : End F V) (A B : Submodule F V) (m : ℕ) :=
  ∑ j ∈ Finset.range m, drop U A B j * (drop U A B j - 1)

theorem total (h : Stable U A B) (hm : U^m = 0) :
    (∑ j ∈ Finset.range m, drop U A B j) = finrank F A - finrank F B := by
  have he := telescope h m
  rw [last hm] at he
  omega

theorem open_room (h : Stable U A B) (hl : B < A) (hm : U^m = 0) : B < room U A B := by
  apply lt_of_le_of_ne h.inside
  intro he
  have hz : drop U A B 0 = 0 := by
    rw [width h,level_zero h.le,← he,Nat.sub_self]
  have ht := total h hm
  rw [Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero ((max_drop h i).trans_eq hz))] at ht
  have := Submodule.finrank_lt_finrank_of_lt hl
  omega

private theorem pred_prod (a : ℕ) : a * (a-1) + a = a^2 := by
  cases a with
  | zero => rfl
  | succ a => rw [Nat.succ_sub_one]; ring

private theorem increment {a b z : ℕ} (ha : a ≤ z+1) (hb : b ≤ a) :
    a*(a-1) ≤ b*(b-1) + 2*z*(a-b) := by
  rcases hb.eq_or_lt with h | h
  · simp [h]
  have hp := Nat.mul_le_mul_right (a-b) (show a+b ≤ 2*z+1 by omega)
  have hq := Nat.sub_add_cancel hb
  nlinarith only [pred_prod a,pred_prod b,hp,hq,congrArg (· * (a+b)) hq]

theorem step (h : Stable U A B) (hm : U^m = 0)
    (hb : B ≤ C) (hc : C ≤ room U A B) (hd : finrank F C = finrank F B + 1)
    {z : ℕ} (hz : finrank F (room U A B) - finrank F B ≤ z+1) :
    extra U A B m ≤ extra U A C m + 2*z := by
  have h' : Stable U A C := ⟨hc.trans inf_le_left,h.big,fun a ha => hb (hc ha).2⟩
  have hs := total h hm
  have hs' := total h' hm
  have he : (∑ j ∈ Finset.range m, (drop U A B j - drop U A C j)) = 1 := by
    rw [Finset.sum_tsub_distrib (Finset.range m) (fun j _ => decrease_base h.big hb j),hs,hs']
    have := Submodule.finrank_mono h'.le
    omega
  have hh (j) : drop U A B j ≤ z+1 := by
    apply (max_drop h j).trans
    rw [width h,level_zero h.le]
    exact hz
  apply (Finset.sum_le_sum (s := Finset.range m) fun j _ =>
    increment (hh j) (decrease_base h.big hb j)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,he,mul_one]
  exact le_rfl

omit [FiniteDimensional F V] in
theorem no_steps (U : End F V) (A : Submodule F V) (hu : Fixed U A) (m : ℕ) :
    extra U A A m = 0 := by
  have hz (i) : level U A A i = A := sup_eq_right.mpr (by
    rintro _ ⟨v,hv,rfl⟩
    exact hu.power i v hv)
  apply Finset.sum_eq_zero
  intro j _
  rw [drop,hz,hz,Nat.sub_self,zero_mul]

theorem correction {D E : Submodule F W} {S : End F W}
    (h : Stable U A B) (g : Stable S D E) (hm : U^m = 0) (hs : S^m = 0) :
    2 * pairing U A B S D E m ≤ extra U A B m + extra S D E m +
      ((finrank F A - finrank F B) + (finrank F D - finrank F E)) := by
  rw [← total h hm,← total g hs,extra,extra,pairing,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hh (a b : ℕ) : 2 * (a*b) ≤ a*(a-1) + b*(b-1) + (a+b) := by
    nlinarith [pred_prod a,pred_prod b,sq_nonneg ((a : ℤ)-b)]
  exact hh _ _

end HilbertQuarter.PowerProfile
