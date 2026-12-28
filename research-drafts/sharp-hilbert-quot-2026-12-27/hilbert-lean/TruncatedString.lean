import PlaneFlag

/-!
# Truncated strings and scaled shifts

An exponent outside the string denotes the zero vector.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join
variable {F K : Type} [Field F] [Field K] [Algebra K F] {N : ℕ}

abbrev Str (F : Type) (N : ℕ) := Fin N → F

def axis (N i : ℕ) : Str F N := fun j => if j.val = i then 1 else 0

def shift (N k : ℕ) : End F (Str F N) where
  toFun x i := if k ≤ i.val then x ⟨i.val-k,by omega⟩ else 0
  map_add' x y := by ext i; by_cases h : k ≤ i.val <;> simp [h]
  map_smul' c x := by ext i; by_cases h : k ≤ i.val <;> simp [h]

theorem shift_apply (k : ℕ) (x : Str F N) (i : Fin N) :
    shift N k x i = if k ≤ i.val then x ⟨i.val-k,by omega⟩ else 0 := rfl

theorem one_axis (i : Fin N) : (axis N i.val : Str F N) = Pi.single i 1 := by
  ext j
  simp [axis,Pi.single_apply,Fin.ext_iff]

theorem axis_out {k : ℕ} (h : N ≤ k) : (axis N k : Str F N) = 0 := by
  ext i
  simp [axis,show i.val ≠ k by omega]

theorem shift_axis (k i : ℕ) :
    shift N k (axis N i : Str F N) = axis N (i+k) := by
  ext j
  rw [shift_apply]
  simp only [axis]
  split_ifs <;> first | rfl | omega

theorem test_axes {Z : Type} [AddCommGroup Z] [Module F Z]
    {f g : Str F N →ₗ[F] Z} (h : ∀ i < N, f (axis N i) = g (axis N i)) :
    f = g := by
  apply (Pi.basisFun F (Fin N)).ext
  intro i
  rw [Pi.basisFun_apply,← one_axis]
  exact h _ i.isLt

@[simp] theorem shift_zero : shift N 0 = (1 : End F (Str F N)) := by
  apply test_axes
  intro i _
  rw [shift_axis,Nat.add_zero,one_apply_eq_self]

theorem shift_end {k : ℕ} (h : N ≤ k) : shift N k = (0 : End F (Str F N)) := by
  apply test_axes
  intro i _
  rw [shift_axis,axis_out (by omega)]
  rfl

theorem shift_add (a b : ℕ) :
    shift N (a+b) = (shift N a * shift N b : End F (Str F N)) := by
  apply test_axes
  intro i _
  rw [shift_axis,mul_apply_eq_comp,shift_axis,shift_axis]
  congr 1
  omega

theorem shift_pow (a k : ℕ) :
    (shift N a : End F (Str F N))^k = shift N (k*a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,Nat.succ_mul,shift_add]

def scaled (N k : ℕ) (c : F) : End F (Str F N) := c • shift N k

theorem scaled_pow (a k : ℕ) (c : F) :
    (scaled N a c)^k = c^k • shift N (k*a) := by rw [scaled,smul_pow,shift_pow]

theorem scaled_axis (a k : ℕ) (c : F) :
    scaled N a c (axis N k) = c • axis N (k+a) := by
  rw [scaled,LinearMap.smul_apply,shift_axis]

theorem scaled_comm (N a b : ℕ) (c f : F) : Commute (scaled N a c) (scaled N b f) :=
  ((show Commute (shift N a : End F (Str F N)) (shift N b) from
    (shift_add a b).symm.trans (by rw [Nat.add_comm,shift_add])).smul_left c).smul_right f

theorem scaled_rat (K : Type) [Field K] [Algebra K F] (N a : ℕ) (c : K) :
    Invariant.Rational K (scaled N a (algebraMap K F c)) := by
  intro E g x
  ext i
  simp only [scaled,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,shift_apply,
    Function.comp_apply,Plucker.commute_scalar g (E.algebraMap_mem c)]
  split <;> simp

theorem nil {m a : ℕ} (h : N ≤ m*a) (c : F) : (scaled N a c)^m = 0 := by
  rw [scaled_pow,shift_end h,smul_zero]

def tail (F : Type) [Field F] (N k : ℕ) : Submodule F (Str F N) where
  carrier := {x | ∀ i : Fin N, i.val < k → x i = 0}
  add_mem' := fun hx hy i hi => by simp [hx i hi,hy i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun _ _ hx i hi => by simp [hx i hi]

theorem axis_mem {i k : ℕ} (h : k ≤ i) : axis N i ∈ tail F N k := by
  intro j hj
  simp [axis,show j.val ≠ i by omega]

theorem tail_le {k : ℕ} {W : Submodule F (Str F N)}
    (h : ∀ i, k ≤ i → i < N → axis N i ∈ W) : tail F N k ≤ W := by
  intro x hx
  rw [← (Pi.basisFun F (Fin N)).sum_repr x]
  apply W.sum_mem
  intro i _
  rw [Pi.basisFun_repr,Pi.basisFun_apply,← one_axis]
  rcases lt_or_ge i.val k with he | he
  · simp [hx i he]
  · exact W.smul_mem _ (h _ he i.isLt)

end HilbertQuarter.Branch
