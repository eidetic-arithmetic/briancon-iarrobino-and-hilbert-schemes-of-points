import HilbertMax.Monomials

/-!
# The first-order polynomial algebra

We use polynomials over the dual-number ring itself. The two coefficient
projections give a canonical expansion as an ordinary polynomial plus
epsilon times another ordinary polynomial.
-/

noncomputable section
namespace HilbertMax.FirstOrder
open Module MvPolynomial TrivSqZeroExt
open scoped DualNumber

abbrev Thick (K : Type*) [Field K] (r : ℕ) := MvPolynomial (Fin r) K[ε]

variable {r : ℕ} {K : Type*} [Field K]

def liftPoly : Poly K r →+* Thick K r := MvPolynomial.map (inlHom K K)

def base : Thick K r →+* Poly K r := MvPolynomial.map (fstHom K K K).toRingHom

def part (p : Thick K r) : Poly K r :=
  .ofCoeff (Finsupp.mapRange TrivSqZeroExt.snd (by rfl) (AddMonoidAlgebra.coeff p))

theorem coeff_lift (p : Poly K r) (d) : (liftPoly p).coeff d = inl (p.coeff d) := by
  rw [liftPoly,coeff_map]
  rfl

theorem coeff_base (p : Thick K r) (d) : (base p).coeff d = (p.coeff d).fst := by
  rw [base,coeff_map]
  rfl

theorem coeff_part (p : Thick K r) (d) : (part p).coeff d = (p.coeff d).snd := rfl

@[simp] theorem part_zero : part (0 : Thick K r) = 0 := by
  apply MvPolynomial.ext
  intro d
  simp [coeff_part]

@[simp] theorem base_lift (p : Poly K r) : base (liftPoly p) = p := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_base,coeff_lift,fst_inl]

@[simp] theorem part_lift (p : Poly K r) : part (liftPoly p) = 0 := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_part,coeff_lift,snd_inl]
  rfl

theorem base_surjective : Function.Surjective (base : Thick K r →+* Poly K r) :=
  fun p => ⟨liftPoly p,base_lift p⟩

theorem part_add (p q : Thick K r) : part (p+q) = part p + part q := by
  apply MvPolynomial.ext
  intro d
  simp [coeff_part]

theorem part_mul (p q : Thick K r) : part (p*q) = base p * part q + part p * base q := by
  apply MvPolynomial.ext
  intro d
  simp [coeff_part,coeff_mul,coeff_base,snd_sum,
    Finset.sum_add_distrib]

theorem base_smul (t : K[ε]) (p : Thick K r) : base (t • p) = t.fst • base p := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_base,coeff_smul,smul_eq_mul,fst_mul]

theorem part_smul (t : K[ε]) (p : Thick K r) :
    part (t • p) = t.fst • part p + t.snd • base p := by
  apply MvPolynomial.ext
  intro d
  simp [coeff_base,coeff_part,smul_eq_mul]

@[simp] theorem base_eps (p : Thick K r) : base ((ε : K[ε]) • p) = 0 := by simp [base_smul]
@[simp] theorem part_eps (p : Thick K r) : part ((ε : K[ε]) • p) = base p := by simp [part_smul]

theorem expansion (p : Thick K r) :
    liftPoly (base p) + (ε : K[ε]) • liftPoly (part p) = p := by
  apply MvPolynomial.ext
  intro d
  apply TrivSqZeroExt.ext <;>
    simp [coeff_lift,coeff_base,coeff_part]

theorem ext {p q : Thick K r} (h : base p = base q) (h' : part p = part q) : p = q := by
  exact (expansion p).symm.trans (by rw [h,h',expansion])

end HilbertMax.FirstOrder
