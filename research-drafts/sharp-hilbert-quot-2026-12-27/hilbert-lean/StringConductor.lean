import StringTails

/-!
# Single-branch conductor, including the smooth case

A shift-stable space with leading order v contains all coordinates from
v plus the conductor onward. For coprime a,d we use ad. A space stable
under shift by one is exactly a tail.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Join Module
variable {F : Type} [Field F] {N a d k : ℕ} {c : F} {W : Submodule F (Str F N)}

theorem semigroup (ha : 0 < a) (hg : Nat.Coprime a d) (hk : a*d ≤ k) :
    ∃ x y : ℕ, k = x*a + y*d := by
  let f : Fin a → Fin a := fun i => ⟨(i.val*d)%a,Nat.mod_lt _ ha⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh : Nat.ModEq a (i.val*d) (j.val*d) := congrArg Fin.val he
    have ht := Nat.ModEq.cancel_right_of_coprime hg hh
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
      using ht)
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi (⟨k%a,Nat.mod_lt _ ha⟩ : Fin a)
  have he : (y.val*d)%a = k%a := congrArg Fin.val hy
  have hle := (Nat.mul_le_mul_right d y.isLt.le).trans hk
  have hd : a ∣ k - y.val*d := (Nat.modEq_iff_dvd' hle).mp he
  obtain ⟨x,hx⟩ := hd
  exact ⟨x,y,by rw [Nat.mul_comm x,← hx,Nat.sub_add_cancel hle]⟩

theorem unscale (h : Fixed (scaled N a c) W) (hc : c ≠ 0) : Fixed (shift N a) W := by
  intro x hx
  exact (W.smul_mem_iff hc).mp (h x hx)

theorem all_shifts (ha : 0 < a) (hg : Nat.Coprime a d)
    (hx : Fixed (shift N a) W) (hu : Fixed (shift N d) W) (hk : a*d ≤ k) :
    Fixed (shift N k) W := by
  obtain ⟨x,y,he⟩ := semigroup ha hg hk
  intro v hv
  rw [he,shift_add,← shift_pow,← shift_pow,mul_apply_eq_comp]
  exact hx.power x _ (hu.power y _ hv)

theorem lowest {W : Submodule F (Str F N)} (h : W ≠ ⊥) :
    ∃ (v : Fin N), W ≤ tail F N v.val ∧ ∃ x ∈ W, x v ≠ 0 := by
  classical
  let S := Finset.univ.filter fun i => ∃ x ∈ W, x i ≠ 0
  have hs : S.Nonempty := by
    by_contra he
    apply h
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    exact (funext fun i => by
      by_contra hn
      exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hn⟩⟩)
  obtain ⟨v,hv,he⟩ := S.exists_min_image Fin.val hs
  refine ⟨v,?_,(Finset.mem_filter.mp hv).2⟩
  intro x hx i hi
  by_contra hn
  exact hi.not_ge (he i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hn⟩))

theorem eliminate {v : Fin N} {x : Str F N} (hw : W ≤ tail F N v.val)
    (hx : x ∈ W) (hne : x v ≠ 0) (h : ∀ m, k ≤ m → Fixed (shift N m) W) :
    tail F N (v.val+k) ≤ W := by
  apply tail_le
  intro i hl hi
  induction hn : N-i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    have ht : tail F N (i+1) ≤ W := tail_le (by
      intro j hj hN
      exact ih (N-j) (by omega) j (by omega) hN rfl)
    let w : Fin N := ⟨i,hi⟩
    let m := i-v.val
    have he : v.val + m = i := Nat.add_sub_of_le (by omega)
    let y := shift N m x
    have hy : y ∈ W := h m (by omega) x hx
    have hyl : y ∈ tail F N i := by
      rw [← he,← scaled_tail (one_ne_zero : (1:F) ≠ 0)]
      exact ⟨x,hw hx,by simp [scaled,y]⟩
    have hyv : y w = x v := by
      have h' : v.val + m < N := by omega
      rw [show w = ⟨_,h'⟩ from Fin.ext he.symm]
      exact shift_back _ _ _ _
    have hd : y - x v • axis N i ∈ tail F N (i+1) := by
      intro j hj
      by_cases hj' : j.val = i
      · have eq : j = w := Fin.ext hj'
        subst j
        simp only [Pi.sub_apply,Pi.smul_apply,hyv,smul_eq_mul,axis]
        simp [w]
      · simp [axis,hj',hyl j (by omega)]
    exact (W.smul_mem_iff hne).mp ((W.sub_mem_iff_right hy).mp (ht hd))

theorem covers (h : ∀ m, k ≤ m → Fixed (shift N m) W) :
    ∃ v, W ≤ tail F N v ∧ tail F N (v+k) ≤ W := by
  by_cases hw : W = ⊥
  · refine ⟨N,by rw [hw]; exact bot_le,tail_le (fun i hi hn => False.elim (by omega))⟩
  obtain ⟨v,hv,x,hx,hne⟩ := lowest hw
  exact ⟨v.val,hv,eliminate hv hx hne h⟩

theorem exact_tail (h : Fixed (shift N 1) W) : ∃ k, W = tail F N k := by
  obtain ⟨v,hl,hr⟩ := covers (W := W) (k := 0) fun m _ => by simpa [shift_pow] using h.power m
  exact ⟨v,hl.antisymm hr⟩

end HilbertQuarter.Branch
