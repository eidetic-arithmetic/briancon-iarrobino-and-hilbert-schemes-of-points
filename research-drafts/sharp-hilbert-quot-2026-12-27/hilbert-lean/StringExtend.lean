import CrossBound

/-!
# Extending an intertwiner in the primary direction

The target is a sum of b strings of equal length m. To extend a map
from an invariant subspace, take its last b coordinate forms on the
whole source and fill earlier coordinates by the shift recursion.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {X : End F V} {A : Submodule F V} {M b m : ℕ} {f : F}

theorem powers {Y : End F (Str F M)} {Z : V →ₗ[F] Str F M}
    (hx : Fixed X A) (hz : Z ∈ intertwine A X Y) (k : ℕ) {x : V} (h : x ∈ A) :
    (Y^k) (Z x) = Z ((X^k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' X,mul_apply_eq_comp,mul_apply_eq_comp,ih,
      intertwines.mp hz _ (hx.power k _ h)]

private def jumps (b : ℕ) (i : Fin M) := (M-1-i.val)/b

private theorem reach_last (hb : 0 < b) (i : Fin M) :
    i.val + jumps b i * b < M ∧ M ≤ i.val + (jumps b i + 1)*b := by
  have lo := Nat.div_mul_le_self (M-1-i.val) b
  have hi := Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((M-1-i.val)/b)) hb
  rw [Nat.succ_eq_add_one] at hi
  unfold jumps
  omega

private theorem jump_step (hb : 0 < b) {i j : Fin M} (he : i.val = j.val + b) :
    jumps b j = jumps b i + 1 := by
  obtain ⟨lo,hi⟩ := reach_last hb i
  have he' : M-1-j.val = M-1-i.val+b := by omega
  unfold jumps
  rw [he',Nat.add_div_right _ hb]

private theorem first_jump (hb : 0 < b) (hm : M = m*b)
    {i : Fin M} (hi : i.val < b) : jumps b i + 1 = m := by
  obtain ⟨lo,up⟩ := reach_last hb i
  have h₁ : jumps b i * b < m*b := by omega
  have h₂ : m*b < (jumps b i + 2)*b := by
    rw [show jumps b i + 2 = jumps b i + 1 + 1 by omega,Nat.succ_mul]
    omega
  have := Nat.lt_of_mul_lt_mul_right h₁
  have := Nat.lt_of_mul_lt_mul_right h₂
  omega

theorem shift_back (i : Fin M) (k : ℕ) (hi : i.val+k < M) (x : Str F M) :
    shift M k x ⟨_,hi⟩ = x i := by
  rw [shift_apply,ite_eq_left (by dsimp; omega)]
  simp

theorem extend (hb : 0 < b) (hf : f ≠ 0) (hm : M = m*b) (hx : Fixed X A)
    {Z : V →ₗ[F] Str F M} (hz : Z ∈ intertwine A X (scaled M b f))
    (hdeep : ∀ x, Z ((X^m) x) = 0) :
    ∃ T ∈ intertwine ⊤ X (scaled M b f), ∀ x ∈ A, T x = Z x := by
  let top (i : Fin M) : Fin M := ⟨_,(reach_last hb i).1⟩
  let T : V →ₗ[F] Str F M :=
    { toFun := fun x i => f⁻¹ ^ jumps b i * Z ((X^jumps b i) x) (top i)
      map_add' := by intro x y; ext i; simp [mul_add]
      map_smul' := by intro t x; ext i; simp [mul_left_comm] }
  refine ⟨T,intertwines.mpr (fun x _ => ?_),fun x h => ?_⟩
  · ext i
    change f * shift M b (T x) i = f⁻¹ ^ jumps b i * Z ((X^jumps b i) (X x)) (top i)
    rw [shift_apply,← mul_apply_eq_comp,← pow_succ]
    by_cases hi : b ≤ i.val
    · rw [ite_eq_left hi]
      let j : Fin M := ⟨i.val-b,by omega⟩
      have he : i.val = j.val+b := (Nat.sub_add_cancel hi).symm
      have hj := jump_step hb he
      have ht : top j = top i := Fin.ext (by dsimp [top]; rw [hj,Nat.succ_mul]; omega)
      change f * (f⁻¹ ^ jumps b j * Z ((X^jumps b j) x) (top j)) = _
      rw [ht,hj,pow_succ',← mul_assoc,← mul_assoc,mul_inv_cancel₀ hf,one_mul]
    · rw [ite_eq_right hi,first_jump hb hm (lt_of_not_ge hi),hdeep]
      simp
  · ext i
    change f⁻¹ ^ jumps b i * Z ((X^jumps b i) x) (top i) = Z x i
    rw [← powers hx hz _ h,scaled_pow,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      show shift M (jumps b i * b) (Z x) (top i) = Z x i from shift_back i _ _ _,
      ← mul_assoc,← mul_pow,inv_mul_cancel₀ hf,one_pow,one_mul]

end HilbertQuarter.Branch
