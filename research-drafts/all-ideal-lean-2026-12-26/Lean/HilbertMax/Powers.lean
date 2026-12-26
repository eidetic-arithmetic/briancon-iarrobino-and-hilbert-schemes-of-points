import HilbertMax.Stable

/-!
# Point powers as actual ideals

The staircase cut off at total degree `k` is precisely the quotient
by the `k`th power of the ideal of variables. Translation gives the
same statement at every rational point.
-/

noncomputable section
namespace HilbertMax
open Module Finset MvPolynomial

variable {r k : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)}

abbrev origin (K : Type*) [Field K] (r : ℕ) : Ideal (Poly K r) :=
  idealOfVars (Fin r) K

def pointIdeal (p : Fin r → K) : Ideal (Poly K r) :=
  Ideal.span (Set.range (fun i => X i - C (p i)))

theorem finsupp_degree (a : Exp r) :
    (Finsupp.equivFunOnFinite.symm a).degree = deg a := by
  rw [Finsupp.degree_eq_sum]
  rfl

theorem origin_stair (K : Type*) [Field K] (r k : ℕ) :
    origin K r ^ k = stairIdeal K (simplex r k) (simplex_lower r k) := by
  ext p
  rw [origin,mem_pow_idealOfVars_iff',mem_stairIdeal]
  constructor
  · intro h a ha
    exact h _ ((finsupp_degree a).trans_lt (mem_simplex.mp ha))
  intro h x hx
  have hd : deg (Finsupp.equivFunOnFinite x) < k := by
    rw [← finsupp_degree,Equiv.symm_apply_apply]
    exact hx
  have he := h _ (mem_simplex.mpr hd)
  unfold coef at he
  rwa [Equiv.symm_apply_apply] at he

theorem vanish_iff_power : Vanish I k ↔ origin K r ^ k ≤ I := by
  constructor
  · intro h
    rw [origin,pow_idealOfVars_eq_span,Ideal.span_le]
    rintro _ ⟨a,ha,rfl⟩
    change a.degree = k at ha
    have hd : k ≤ deg (Finsupp.equivFunOnFinite a) := by
      rw [← finsupp_degree,Equiv.symm_apply_apply,ha]
    have he := h _ hd
    rw [label,quo_eq_zero,mon,Equiv.symm_apply_apply] at he
    exact he
  intro h a ha
  rw [label,quo_eq_zero]
  apply h
  rw [origin_stair,mon_mem_stairIdeal,mem_simplex]
  exact not_lt.mpr ha

theorem origin_finite (K : Type*) [Field K] (r k : ℕ) :
    FiniteDimensional K (Poly K r ⧸ origin K r ^ k) := by
  rw [origin_stair]
  exact (stairFrame K _ _).finite

theorem origin_length (K : Type*) [Field K] (r : ℕ) (hk : 1 ≤ k) :
    lengthK (origin K r ^ k) = (k+r-1).choose r := by
  rw [origin_stair,stair_length,simplex_card _ hk]

theorem origin_lower (K : Type*) [Field K] (r : ℕ) (hk : 1 ≤ k) :
    (k+r-1).choose r * (k+r).choose r ≤ tang (origin K (r+1) ^ k) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [origin_stair,stair_tangent,show l.succ+r-1 = l+r by omega]
  exact simplex_arrows_lower K r l

def translate (p : Fin r → K) : Change K r :=
  changeVars (fun i => X i + C (p i)) (fun i => X i - C (p i))
    (by intro i; simp only [map_add,aeval_X,aeval_C,← C_eq_algebraMap,sub_add_cancel])
    (by intro i; simp only [map_sub,aeval_X,aeval_C,← C_eq_algebraMap,add_sub_cancel_right])

theorem translate_X (p : Fin r → K) (i : Fin r) :
    translate p (X i) = X i + C (p i) :=
  changeVars_apply ..

theorem translate_symm_X (p : Fin r → K) (i : Fin r) :
    (translate p).symm (X i) = X i - C (p i) := by
  apply (translate p).injective
  rw [AlgEquiv.apply_symm_apply,map_sub,translate_X,C_eq_algebraMap,AlgEquiv.commutes,
    add_sub_cancel_right]

theorem pull_power (e : Change K r) (I : Ideal (Poly K r)) (k : ℕ) :
    pull e (I ^ k) = pull e I ^ k := by
  change Ideal.comap e.toRingEquiv (I ^ k) = Ideal.comap e.toRingEquiv I ^ k
  rw [← Ideal.map_symm,← Ideal.map_symm,Ideal.map_pow]

theorem point_as_pull (p : Fin r → K) : pointIdeal p = pull (translate p) (origin K r) := by
  change pointIdeal p = Ideal.comap (translate p).toRingEquiv (origin K r)
  rw [← Ideal.map_symm,origin,idealOfVars,Ideal.map_span,← Set.range_comp]
  unfold pointIdeal
  apply congrArg Ideal.span
  exact congrArg Set.range (funext (fun i => (translate_symm_X p i).symm))

theorem point_power (p : Fin r → K) (k : ℕ) :
    pointIdeal p ^ k = pull (translate p) (origin K r ^ k) := by
  rw [pull_power,point_as_pull]

theorem point_finite (p : Fin r → K) (k : ℕ) :
    FiniteDimensional K (Poly K r ⧸ pointIdeal p ^ k) := by
  have := origin_finite K r k
  rw [point_power]
  exact pull_finite _ _

theorem point_length (p : Fin r → K) (hk : 1 ≤ k) :
    lengthK (pointIdeal p ^ k) = (k+r-1).choose r := by
  rw [point_power,pull_length,origin_length K r hk]

theorem point_lower (p : Fin (r+1) → K) (hk : 1 ≤ k) :
    (k+r-1).choose r * (k+r).choose r ≤ tang (pointIdeal p ^ k) := by
  have := origin_finite K (r+1) k
  rw [point_power,pull_tang]
  exact origin_lower K r hk

theorem point_ker (p : Fin r → K) : pointIdeal p = RingHom.ker (MvPolynomial.eval p) := by
  apply le_antisymm
  · rw [pointIdeal,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    simp
  have hh (q : Poly K r) : q - C (MvPolynomial.eval p q) ∈ pointIdeal p := by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add x y hx hy =>
      rw [map_add,map_add,add_sub_add_comm]
      exact (pointIdeal p).add_mem hx hy
    | mul_X q i h =>
      rw [map_mul,eval_X,map_mul]
      have hi : X i - C (p i) ∈ pointIdeal p := Ideal.subset_span (Set.mem_range_self i)
      have ht := (pointIdeal p).add_mem ((pointIdeal p).mul_mem_right (X i) h)
        ((pointIdeal p).mul_mem_left (C (MvPolynomial.eval p q)) hi)
      rwa [sub_mul,mul_sub,sub_add_sub_cancel] at ht
  intro q hq
  simpa [RingHom.mem_ker.mp hq] using hh q

end HilbertMax
