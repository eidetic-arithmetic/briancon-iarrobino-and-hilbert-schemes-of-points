import NilBox
import Echelon

/-!
# Term weights, divisibility and multiplication in the box
-/
noncomputable section
namespace HilbertQuarter.Box
open Matrix Echelon

variable {U F I : Type} [Fintype U] [DecidableEq U] [Field F] {n e : ℕ}

def Below (x y : Idx U e n) := x.1 = y.1 ∧ ∀ i, x.2 i ≤ y.2 i

omit [Fintype U] [DecidableEq U] in
theorem Below.refl (x : Idx U e n) : Below x x := ⟨rfl,fun _ => le_rfl⟩

omit [Fintype U] [DecidableEq U] in
theorem Below.trans {x y z : Idx U e n} (h : Below x y) (g : Below y z) : Below x z :=
  ⟨h.1.trans g.1,fun i => (h.2 i).trans (g.2 i)⟩

def up (x : Idx U e n) (i : U) (h : (x.2 i).val + 1 < n) := set x i ⟨_,h⟩

theorem climb {P : Idx U e n → Prop} {x y : Idx U e n}
    (h : Below x y) (hx : P x)
    (step : ∀ b i (h : (b.2 i).val + 1 < n), P b → P (up b i h)) : P y := by
  induction hd : degree y using Nat.strongRecOn generalizing y with
  | ind k ih =>
    by_cases he : ∀ i, y.2 i ≤ x.2 i
    · exact (show x = y from Prod.ext h.1 (funext fun i => (h.2 i).antisymm (he i))) ▸ hx
    push Not at he
    obtain ⟨i,hi⟩ := he
    let z := set y i ⟨(y.2 i).val - 1,by omega⟩
    have hzi : (z.2 i).val = (y.2 i).val - 1 := by simp [z,set]
    have hp : (z.2 i).val + 1 < n := by omega
    have eq : up z i hp = y := by
      have hv : (⟨_,hp⟩ : Fin n) = y.2 i := Fin.ext (by change (z.2 i).val + 1 = _; omega)
      rw [up,hv]
      simp [z,set]
    have hz : Below x z := by
      refine ⟨h.1,fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        omega
      · simpa [z,set,hj] using h.2 j
    have hl : degree (up z i hp) = degree z + 1 := degree_step _ _ _
    rw [eq] at hl
    exact eq ▸ step z i hp (ih _ (by omega) hz rfl)

def weight (w : U → ℕ) (c : Fin e → ℕ) (a : Idx U e n) :=
  c a.1 + ∑ i, w i * (a.2 i).val

variable {w : U → ℕ} {c : Fin e → ℕ}

theorem weight_set (b : Idx U e n) (i : U) (k : Fin n) :
    weight w c (set b i k) + w i * (b.2 i).val = weight w c b + w i * k.val := by
  unfold weight
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => w j * (b.2 j).val) (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, w j * ((set b i k).2 j).val =
      ∑ j ∈ Finset.univ.erase i, w j * (b.2 j).val :=
    Finset.sum_congr rfl fun j hj => by simp [set,(Finset.mem_erase.mp hj).1]
  rw [he]
  simp only [set,Function.update_self]
  omega

theorem weight_up (b : Idx U e n) (i : U) (h : (b.2 i).val + 1 < n) :
    weight w c (up b i h) = weight w c b + w i := by
  have he := weight_set (w := w) (c := c) b i ⟨_,h⟩
  change weight w c (up b i h) + _ = weight w c b + w i * ((b.2 i).val + 1) at he
  rw [Nat.mul_add,Nat.mul_one] at he
  omega

theorem homogeneous (w : U → ℕ) (c : Fin e → ℕ) (i : U) (a b : Idx U e n)
    (ha : nil F U e n i a b ≠ 0) : weight w c a = weight w c b + w i := by
  by_cases h : (b.2 i).val + 1 < n
  · have he : a = up b i h := by
      by_contra hn
      unfold up at hn
      simp [nil,shift,column,h,hn] at ha
    rw [he,weight_up]
  · simp [nil,shift,column,h] at ha

theorem up_move (b : Idx U e n) (i : U) (h : (b.2 i).val + 1 < n) :
    action F U e n i (Pi.single b 1) = Pi.single (up b i h) 1 := by
  rw [move,dite_eq_left h]
  rfl

theorem up_read (ha : Function.Injective (weight (n := n) w c)) (b : Idx U e n) (i : U)
    (h : (b.2 i).val + 1 < n) (v : Idx U e n → F) :
    action F U e n i v (up b i h) = v b := by
  rw [action,mulVecLin_apply,mulVec,dotProduct,Finset.sum_eq_single b]
  · simp [nil,shift,column,h,up]
  · intro k _ hk
    suffices he : nil F U e n i (up b i h) k = 0 by rw [he,zero_mul]
    by_contra hn
    exact hk (ha (Nat.add_right_cancel ((homogeneous w c i _ _ hn).symm.trans
      (weight_up b i h))))
  · simp

theorem up_first (ha : Function.Injective (weight (n := n) w c))
    {b : Idx U e n} (i : U) (h : (b.2 i).val + 1 < n) {v : Idx U e n → F}
    (hv : First (weight w c) b v) :
    First (weight w c) (up b i h) (action F U e n i v) := by
  refine ⟨by rw [up_read ha]; exact hv.1,fun j hj => ?_⟩
  rw [action,mulVecLin_apply,mulVec,dotProduct] at hj
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  obtain ⟨hn,hk⟩ := mul_ne_zero_iff.mp hk
  rw [weight_up,homogeneous w c i j k hn]
  exact Nat.add_le_add_right (hv.2 k hk) _

end HilbertQuarter.Box
