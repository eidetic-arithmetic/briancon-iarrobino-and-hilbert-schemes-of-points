import HilbertMax.Simplex

/-!
# Exponent vectors and colength

We work with the polynomial ring itself, using ordinary tuples of
exponents to index its monomial basis. We also record the quotient map
and the ideal of a finite staircase.
-/

noncomputable section
namespace HilbertMax

open Module Finset MvPolynomial

abbrev Poly (K : Type*) [Field K] (r : ℕ) := MvPolynomial (Fin r) K

variable {r : ℕ} {K : Type*} [Field K]

def mon (K : Type*) [Field K] (a : Exp r) : Poly K r :=
  monomial (Finsupp.equivFunOnFinite.symm a) 1

def coef (a : Exp r) : Poly K r →ₗ[K] K := lcoeff K (Finsupp.equivFunOnFinite.symm a)

@[simp] theorem mon_zero : mon K (0 : Exp r) = 1 := by
  have h : Finsupp.equivFunOnFinite.symm (0 : Exp r) = 0 := by ext; simp
  simp [mon,h]

theorem mon_add (a b : Exp r) : mon K (a+b) = mon K a * mon K b := by
  have h : Finsupp.equivFunOnFinite.symm (a+b) =
      Finsupp.equivFunOnFinite.symm a + Finsupp.equivFunOnFinite.symm b := by ext; simp
  rw [mon,mon,mon,h,monomial_mul_monomial,one_mul]

@[simp] theorem mon_single (i : Fin r) (n : ℕ) :
    mon K (Pi.single i n) = X i ^ n := by
  simp [mon,X_pow_eq_monomial]

@[simp] theorem coef_mon (a b : Exp r) :
    coef b (mon K a) = if a = b then 1 else 0 := by
  change (mon K a).coeff _ = _
  simp [mon,coeff_monomial]

theorem coef_mul (d b : Exp r) (p : Poly K r) :
    coef b (mon K d * p) = if d ≤ b then coef (b-d) p else 0 := by
  change (mon K d * p).coeff _ = _
  have h : Finsupp.equivFunOnFinite.symm (b-d) =
      Finsupp.equivFunOnFinite.symm b - Finsupp.equivFunOnFinite.symm d := by ext; simp
  have h' : Finsupp.equivFunOnFinite.symm d ≤ Finsupp.equivFunOnFinite.symm b ↔ d ≤ b := Iff.rfl
  simp only [mon,coeff_monomial_mul',h',one_mul,← h]
  rfl

theorem poly_ext {p q : Poly K r} (h : ∀ b, coef b p = coef b q) : p = q := by
  apply MvPolynomial.ext
  intro b
  have he := h (Finsupp.equivFunOnFinite b)
  unfold coef at he
  rwa [Equiv.symm_apply_apply] at he

theorem mon_expansion (p : Poly K r) :
    ∃ s : Finset (Exp r), p = ∑ a ∈ s, coef a p • mon K a := by
  refine ⟨p.support.map Finsupp.equivFunOnFinite.toEmbedding, ?_⟩
  rw [Finset.sum_map]
  conv_lhs => rw [p.as_sum]
  apply sum_congr rfl
  intro a _
  simp [coef,mon,lcoeff,smul_monomial]

theorem poly_induction {P : Poly K r → Prop} (p : Poly K r)
    (z : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (sm : ∀ (c : K) x, P x → P (c • x))
    (m : ∀ a, coef a p ≠ 0 → P (mon K a)) : P p := by
  obtain ⟨s,hs⟩ := mon_expansion p
  conv => arg 1; rw [hs]
  apply Finset.sum_induction _ _ add z
  intro a _
  by_cases h : coef a p = 0
  · simpa [h] using z
  exact sm _ _ (m a h)

abbrev Tangent (I : Ideal (Poly K r)) := (I →ₗ[Poly K r] (Poly K r ⧸ I))

def tang (I : Ideal (Poly K r)) : ℕ := finrank K (Tangent I)

def lengthK (I : Ideal (Poly K r)) : ℕ := finrank K (Poly K r ⧸ I)

abbrev quo (I : Ideal (Poly K r)) : Poly K r →ₗ[K] (Poly K r ⧸ I) :=
  (Ideal.Quotient.mkₐ K I).toLinearMap

theorem quo_surjective (I : Ideal (Poly K r)) : Function.Surjective (quo I) :=
  Ideal.Quotient.mk_surjective

@[simp] theorem quo_eq_zero (I : Ideal (Poly K r)) (p : Poly K r) :
    quo I p = 0 ↔ p ∈ I := Ideal.Quotient.eq_zero_iff_mem

theorem quo_mul (I : Ideal (Poly K r)) (p q : Poly K r) :
    quo I (p*q) = p • quo I q := rfl

theorem quo_smul (I : Ideal (Poly K r)) (p : Poly K r) (z : Poly K r ⧸ I) :
    p • z = quo I p * z := by
  obtain ⟨q,rfl⟩ := quo_surjective I z
  rfl

theorem quo_annihilate {I : Ideal (Poly K r)} (p : I) (z : Poly K r ⧸ I) :
    p.val • z = 0 := by rw [quo_smul, (quo_eq_zero I _).mpr p.property,zero_mul]

def stairIdeal (K : Type*) [Field K] (D : Finset (Exp r))
    (hD : IsLowerSet (↑D : Set (Exp r))) : Ideal (Poly K r) where
  carrier := {p | ∀ b ∈ D, coef b p = 0}
  add_mem' := by
    intro p q hp hq b hb
    rw [map_add,hp b hb,hq b hb,zero_add]
  zero_mem' := by intro b _; rw [map_zero]
  smul_mem' := by
    intro p q hq b hb
    change coef b (p * q) = 0
    induction p using poly_induction with
    | z => simp
    | add x y hx hy => rw [add_mul,map_add,hx,hy,zero_add]
    | sm c x hx => rw [smul_mul_assoc,map_smul,hx,smul_zero]
    | m a _ =>
      rw [coef_mul]
      split
      · exact hq _ (hD (tsub_le_self) hb)
      rfl

theorem mem_stairIdeal {D : Finset (Exp r)} {hD : IsLowerSet (↑D : Set (Exp r))} {p : Poly K r} :
    p ∈ stairIdeal K D hD ↔ ∀ b ∈ D, coef b p = 0 := Iff.rfl

@[simp] theorem mon_mem_stairIdeal {D : Finset (Exp r)} {hD : IsLowerSet (↑D : Set (Exp r))}
    {a : Exp r} : mon K a ∈ stairIdeal K D hD ↔ a ∉ D := by
  rw [mem_stairIdeal]
  simp [coef_mon]

theorem tangent_finite (I : Ideal (Poly K r)) [FiniteDimensional K (Poly K r ⧸ I)] :
    FiniteDimensional K (Tangent I) := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := Poly K r) (M := I))
  let E : Tangent I →ₗ[K] (s → Poly K r ⧸ I) :=
    { toFun := fun f i => f i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective E
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hs]
  rw [Submodule.span_le]
  exact fun i hi => congrFun hf ⟨i,hi⟩

variable {V : Type*} [AddCommGroup V] [Module K V]

def extend (g : Exp r → V) : Poly K r →ₗ[K] V :=
  (MvPolynomial.basisMonomials (Fin r) K).constr K (fun a => g (Finsupp.equivFunOnFinite a))

@[simp] theorem extend_mon (g : Exp r → V) (a : Exp r) : extend g (mon K a) = g a := by
  have ht : mon K a = (MvPolynomial.basisMonomials (Fin r) K) (Finsupp.equivFunOnFinite.symm a) := by
    rw [MvPolynomial.coe_basisMonomials]
    rfl
  rw [ht,extend,Basis.constr_basis,Equiv.apply_symm_apply]

end HilbertMax
