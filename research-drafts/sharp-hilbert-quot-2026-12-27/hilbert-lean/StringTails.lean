import FlagBudget
import StringExtend
import BandCut

/-!
# Shift kernels, high powers and short coordinate windows
-/
noncomputable section
namespace HilbertQuarter.Branch
open Join Module Plucker
variable {F : Type} [Field F] {N k m l : ℕ} {c : F}

theorem tail_mono (hk : k ≤ l) : tail F N l ≤ tail F N k :=
  fun _ hx i hi => hx i (hi.trans_le hk)

theorem shifted (x : Str F N) (k : ℕ) : shift N k x ∈ tail F N k := by
  intro i hi
  rw [shift_apply,ite_eq_right hi.not_ge]

theorem ker_scaled (hc : c ≠ 0) :
    LinearMap.ker (scaled N k c) = tail F N (N-k) := by
  ext x
  rw [LinearMap.mem_ker,scaled,LinearMap.smul_apply,smul_eq_zero,or_iff_right hc]
  constructor
  · intro he i hi
    exact (shift_back i k (by omega) x).symm.trans (congrFun he _)
  · intro h
    ext i
    rw [shift_apply]
    split
    · exact h _ (by dsimp; omega)
    · rfl

theorem scaled_tail (hc : c ≠ 0) (l : ℕ) :
    (tail F N l).map (scaled N k c) = tail F N (l+k) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩ i hi
    rw [scaled,LinearMap.smul_apply,Pi.smul_apply,shift_apply]
    split
    · rw [hx _ (by dsimp; omega),smul_zero]
    · rw [smul_zero]
  · apply tail_le
    intro i hi _
    refine ⟨c⁻¹ • axis N (i-k),Submodule.smul_mem _ _ (axis_mem (by omega)),?_⟩
    rw [map_smul,scaled_axis,Nat.sub_add_cancel (by omega),inv_smul_smul₀ hc]

theorem power_tail (hc : c ≠ 0) (m l : ℕ) :
    (tail F N l).map (scaled N k c ^ m) = tail F N (l+m*k) := by
  rw [scaled_pow]
  exact scaled_tail (pow_ne_zero m hc) l

theorem tail_zero : tail F N 0 = ⊤ :=
  top_unique fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)

theorem power_range (hc : c ≠ 0) (m : ℕ) :
    LinearMap.range (scaled N k c ^ m) = tail F N (m*k) := by
  have he := power_tail (N := N) (k := k) hc m 0
  rw [tail_zero,Submodule.map_top,zero_add] at he
  exact he

def window (N l k : ℕ) := Finset.univ.filter fun i : Fin N => l ≤ i.val ∧ i.val < l+k

theorem count_window (N l k : ℕ) : Fintype.card ↥(window N l k) ≤ k := by
  have hw (i : window N l k) := (Finset.mem_filter.mp i.property).2
  let f : window N l k → Fin k := fun i => ⟨i.val.val-l,by have := hw i; omega⟩
  have hf : Function.Injective f := by
    intro i j he
    have hi := (hw i).1
    have hj := (hw j).1
    have ee : i.val.val-l = j.val.val-l := congrArg Fin.val he
    exact Subtype.ext (Fin.ext (by omega))
  exact (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_fin _)

theorem window_cost (K : Type) [Field K] [Algebra K F] {W : Submodule F (Str F N)}
    (hl : W ≤ tail F N l) (hk : tail F N (l+k) ≤ W) : cost K W ≤ ↑(k^2) := by
  let s := window N l k
  have he : Band.Forced s W := by
    intro i hi
    by_cases h : i.val < l
    · exact Or.inr fun v hv => hl hv i h
    have ht : l+k ≤ i.val := le_of_not_gt fun ht =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt h,ht⟩)
    exact Or.inl (hk (by rw [← one_axis]; exact axis_mem ht))
  apply (Band.Forced.cost_le K he).trans
  apply (grassmann K _).trans
  apply Nat.cast_le.mpr
  rw [sq]
  apply Nat.mul_le_mul
  · exact (Nat.sub_le _ _).trans (count_window _ _ _)
  · exact (Submodule.finrank_le _).trans ((finrank_pi F).le.trans (count_window _ _ _))

theorem tail_rank (h : k ≤ N) : finrank F (tail F N (N-k)) = k := by
  let v : Fin k → Fin N := fun i => ⟨N-k+i.val,by omega⟩
  have hi : Function.Injective v := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he :
      N-k+i.val = N-k+j.val))
  let T := (LinearMap.funLeft F F v).comp (tail F N (N-k)).subtype
  have ht : Function.Injective T := by
    intro x y he
    ext i
    rcases lt_or_ge i.val (N-k) with hl | hl
    · exact (x.property i hl).trans (y.property i hl).symm
    let j : Fin k := ⟨i.val-(N-k),by omega⟩
    have hj : v j = i := Fin.ext (Nat.add_sub_of_le hl)
    exact hj ▸ (show x.val (v j) = y.val (v j) from congrFun he j)
  have hs : Function.Surjective T := by
    intro y
    let x : Str F N := Function.extend v y 0
    have hx : x ∈ tail F N (N-k) := by
      intro i hl
      have he : ¬∃ j, v j = i := by
        rintro ⟨j,rfl⟩
        dsimp [v] at hl
        omega
      exact dite_eq_right he
    exact ⟨⟨x,hx⟩,Function.extend_comp hi y 0⟩
  exact (LinearEquiv.ofBijective T ⟨ht,hs⟩).finrank_eq.trans
    ((finrank_pi F).trans (Fintype.card_fin k))

end HilbertQuarter.Branch
