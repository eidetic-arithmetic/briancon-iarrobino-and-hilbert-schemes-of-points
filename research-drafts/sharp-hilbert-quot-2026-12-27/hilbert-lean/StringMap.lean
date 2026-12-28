import TruncatedString

/-!
# Intertwiners between two strings

After recording the last e coefficients of the first a columns, any
unrecorded nonzero entry propagates along the two shift relations.
This calculation also handles powers of the characteristic.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join
variable {F : Type} [Field F] {N M a b d e : ℕ} {c f u v : F}
  {Z : Str F N →ₗ[F] Str F M}

abbrev Links (Z : Str F N →ₗ[F] Str F M) (a b : ℕ) (c f : F) :=
  ∀ x, scaled M b f (Z x) = Z (scaled N a c x)

theorem links_power (h : Links Z a b c f) (k : ℕ) (x : Str F N) :
    (scaled M b f ^ k) (Z x) = Z ((scaled N a c ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ' (scaled N a c),mul_apply_eq_comp,mul_apply_eq_comp,ih,h]

theorem links_column (h : Links Z a b c f) (k i : ℕ) :
    f^k • shift M (k*b) (Z (axis N i)) = c^k • Z (axis N (i+k*a)) := by
  have he := links_power h k (axis N i)
  rw [scaled_pow,scaled_pow,LinearMap.smul_apply,LinearMap.smul_apply,shift_axis,map_smul] at he
  exact he

theorem generated (ha : 0 < a) (hc : c ≠ 0) (h : Links Z a b c f)
    (hz : ∀ i < a, Z (axis N i) = 0) : Z = 0 := by
  apply test_axes
  intro i _
  have he := links_column h (i/a) (i%a)
  rw [hz _ (Nat.mod_lt _ ha),map_zero,smul_zero,Nat.mul_comm (i/a),Nat.mod_add_div] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hc)

theorem recurrence (h : Links Z a b c f) (g : Links Z d e u v)
    {i k r : ℕ} (he : i+d = r+k*a) :
    (c^k * v) • shift M e (Z (axis N i)) = (u * f^k) • shift M (k*b) (Z (axis N r)) := by
  have eq := links_column g 1 i
  rw [pow_one,pow_one,one_mul,one_mul,he] at eq
  rw [mul_smul,eq,mul_smul,links_column h,smul_comm]

theorem propagate (ha : 0 < a) (hc : c ≠ 0) (hv : v ≠ 0)
    (h : Links Z a b c f) (g : Links Z d e u v) {i : ℕ} {z : Fin M}
    (hx : Z (axis N i) z ≠ 0) (hy : z.val + e < M) :
    ∃ (r k : ℕ) (w : Fin M), r < a ∧ i+d = r+k*a ∧ z.val+e = w.val+k*b ∧
      Z (axis N r) w ≠ 0 ∧ (c^k*v) * Z (axis N i) z = (u*f^k) * Z (axis N r) w := by
  let r := (i+d)%a
  let k := (i+d)/a
  have he : i+d = r+k*a := by rw [Nat.mul_comm k]; exact (Nat.mod_add_div _ _).symm
  have hh := congrFun (recurrence h g he) (⟨_,hy⟩ : Fin M)
  simp only [Pi.smul_apply,smul_eq_mul,shift_apply,le_add_iff_nonneg_left,Nat.zero_le,
    ite_true,Nat.add_sub_cancel] at hh
  have hn := mul_ne_zero (mul_ne_zero (pow_ne_zero k hc) hv) hx
  split at hh
  · rename_i hk
    let w : Fin M := ⟨z.val + e - k*b,by omega⟩
    refine ⟨r,k,w,Nat.mod_lt _ ha,he,(Nat.sub_add_cancel hk).symm,?_,hh⟩
    intro hz
    apply hn
    rw [hh]
    exact mul_eq_zero_of_right _ hz
  · rw [mul_zero] at hh
    exact False.elim (hn hh)


theorem iterated (ha : 0 < a) (hc : c ≠ 0) (hv : v ≠ 0)
    (h : Links Z a b c f) (g : Links Z d e u v)
    (top : ∀ i < a, ∀ z : Fin M, M ≤ z.val+e → Z (axis N i) z = 0)
    {i : ℕ} (hi : i < a) {z : Fin M} (hx : Z (axis N i) z ≠ 0) (l : ℕ) :
    ∃ (r k : ℕ) (w : Fin M), r < a ∧ i+l*d = r+k*a ∧ z.val+l*e = w.val+k*b ∧
      Z (axis N r) w ≠ 0 ∧ (c^k*v^l) * Z (axis N i) z = (u^l*f^k) * Z (axis N r) w := by
  induction l with
  | zero => exact ⟨i,0,z,hi,by simp,by simp,hx,by simp⟩
  | succ l ih =>
    obtain ⟨r,k,w,hr,he,hh,hn,eq⟩ := ih
    have ht : w.val+e < M := lt_of_not_ge (fun h => hn (top _ hr w h))
    obtain ⟨r',k',w',hr',he',hh',hn',eq'⟩ := propagate ha hc hv h g hn ht
    refine ⟨r',k+k',w',hr',?_,?_,hn',?_⟩
    · rw [Nat.succ_mul,Nat.add_mul]
      omega
    · rw [Nat.succ_mul,Nat.add_mul]
      omega
    · rw [pow_add,pow_succ,pow_succ,pow_add]
      calc
        _ = (c^k'*v) * ((c^k*v^l) * Z (axis N i) z) := by ring
        _ = (u^l*f^k) * ((c^k'*v) * Z (axis N r) w) := by rw [eq]; ring
        _ = _ := by rw [eq']; ring

private theorem quotient_unique {i r k : ℕ} (hi : i < a) (hr : r < a)
    (he : i+a*d = r+k*a) : k = d ∧ r = i := by
  have hb (x y : ℕ) (h : x < a) : (x+y*a)/a = y := by
    rw [Nat.mul_comm y,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]
  have he' := congrArg (· / a) he
  rw [Nat.mul_comm a d,hb _ _ hi,hb _ _ hr] at he'
  rw [← he',Nat.mul_comm d a] at he
  exact ⟨he'.symm,by omega⟩

theorem determined (ha : 0 < a) (hc : c ≠ 0) (hv : v ≠ 0)
    (h : Links Z a b c f) (g : Links Z d e u v)
    (sl : a*e ≤ d*b) (sep : a*e = d*b → c^d*v^a ≠ u^a*f^d)
    (top : ∀ i < a, ∀ z : Fin M, M ≤ z.val+e → Z (axis N i) z = 0) : Z = 0 := by
  classical
  apply generated ha hc h
  intro i hi
  ext z
  by_contra hz
  let S := Finset.univ.filter fun w => Z (axis N i) w ≠ 0
  obtain ⟨w,hw,hmin⟩ := S.exists_min_image Fin.val
    ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  have hne := (Finset.mem_filter.mp hw).2
  obtain ⟨r,k,t,hr,he,hh,hn,eq⟩ := iterated ha hc hv h g top hi hne a
  obtain ⟨rfl,rfl⟩ := quotient_unique hi hr he
  have ht := hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have ht' : t = w := Fin.ext (by omega)
  subst t
  exact sep (by omega) (mul_right_cancel₀ hne eq)

end HilbertQuarter.Branch
