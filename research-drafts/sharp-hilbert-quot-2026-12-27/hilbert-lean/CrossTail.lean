import StringExtend

/-!
# The image of a two-action map lies in a short terminal segment

The binomial cutting out the source branch acts on the target with
order exactly the smaller crossing product. The coefficient separation
is needed precisely at equal products.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join
variable {F : Type} [Field F] {N M a b d e m h : ℕ} {c f u v : F}
  {A : Submodule F (Str F N)} {Z : Str F N →ₗ[F] Str F M}

theorem kill_shift {x : Str F M} {α β : F} {k : ℕ} (hα : α ≠ 0) (hk : 0 < k)
    (he : α • x = β • shift M k x) : x = 0 := by
  have aux (n : ℕ) (hn : n < M) : x ⟨_,hn⟩ = 0 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hu := congrFun he ⟨n,hn⟩
      rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,shift_apply] at hu
      have hz : α * x ⟨_,hn⟩ = 0 := by
        rw [hu]
        split
        · rename_i h
          change k ≤ n at h
          rw [ih (n-k) (by omega),mul_zero]
        · rw [mul_zero]
      exact (mul_eq_zero.mp hz).resolve_left hα
  exact funext fun i => aux i i.isLt

theorem kill_first {x : Str F M} {α β : F} {i j : ℕ}
    (ha : α ≠ 0) (hs : i = j → α ≠ β) (hl : i ≤ j)
    (he : α • shift M i x = β • shift M j x) : shift M i x = 0 := by
  rcases hl.eq_or_lt with h | h
  · subst j
    exact (smul_eq_zero.mp ((sub_smul α β _).trans (sub_eq_zero.mpr he))).resolve_left
      (sub_ne_zero.mpr (hs rfl))
  · apply kill_shift ha (Nat.sub_pos_of_lt h) (β := β)
    rw [← mul_apply_eq_comp,← shift_add,Nat.sub_add_cancel h.le]
    exact he

theorem primary {x : Str F M} {α β : F} {i j : ℕ}
    (ha : α ≠ 0) (hb : β ≠ 0) (hs : i = j → α ≠ β)
    (he : α • shift M i x = β • shift M j x) : shift M (min i j) x = 0 := by
  rcases le_total i j with hl | hl
  · rw [min_eq_left hl]
    exact kill_first ha hs hl he
  · rw [min_eq_right hl]
    exact kill_first hb (fun h => (hs h.symm).symm) hl he.symm

theorem terminal (hc : c ≠ 0) (hf : f ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (sep : a*e = d*b → c^d*v^a ≠ u^a*f^d)
    (hx : Fixed (scaled N a c) A) (hs : Fixed (scaled N d u) A)
    (hz : Z ∈ intertwine A (scaled N a c) (scaled M b f))
    (ht : Z ∈ intertwine A (scaled N d u) (scaled M e v))
    (x : Str F N) (hm : x ∈ A) : shift M (min (a*e) (d*b)) (Z x) = 0 := by
  have eq : c^d • ((scaled M e v ^ a) (Z x)) = u^a • ((scaled M b f ^ d) (Z x)) := by
    rw [powers hs ht _ hm,powers hx hz _ hm,scaled_pow,scaled_pow,
      LinearMap.smul_apply,LinearMap.smul_apply,Nat.mul_comm a d,map_smul,map_smul,smul_comm]
  rw [scaled_pow,scaled_pow,LinearMap.smul_apply,LinearMap.smul_apply,
    ← mul_smul,← mul_smul] at eq
  exact primary (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hv))
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hf)) sep eq

theorem deep_zero (hb : 0 < b) (hc : c ≠ 0) (hf : f ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (sep : a*e = d*b → c^d*v^a ≠ u^a*f^d)
    (hx : Fixed (scaled N a c) A) (hs : Fixed (scaled N d u) A)
    (hz : Z ∈ intertwine A (scaled N a c) (scaled M b f))
    (ht : Z ∈ intertwine A (scaled N d u) (scaled M e v))
    (hh : ∀ x, (scaled N a c ^ h) x ∈ A) (hl : h + min (a*e) (d*b) ≤ m)
    (x : Str F N) : Z ((scaled N a c ^ m) x) = 0 := by
  let k := min (a*e) (d*b)
  have hk : k ≤ (m-h)*b := (show k ≤ m-h by omega).trans (Nat.le_mul_of_pos_right _ hb)
  have he := terminal hc hf hu hv sep hx hs hz ht _ (hh x)
  rw [← Nat.sub_add_cancel (by omega : h ≤ m),pow_add,mul_apply_eq_comp,← powers hx hz _ (hh x),
    scaled_pow,LinearMap.smul_apply]
  conv_lhs =>
    arg 2
    lhs
    rw [← Nat.sub_add_cancel hk,shift_add]
  rw [mul_apply_eq_comp,show shift M k _ = 0 from he,map_zero,smul_zero]

end HilbertQuarter.Branch
