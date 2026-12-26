import HilbertMax.Coordinates

/-!
# Remainders and tangent coefficients

The quotient coordinates define a linear projection onto the ideal.
Projecting a product gives the relation between the tangent rows for
`a` and `a+d`. Both correction terms will be triangular.
-/

noncomputable section
namespace HilbertMax

open Module Finset
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable {r : ℕ} {K : Type*} [Field K] {D : Finset (Exp r)} {I : Ideal (Poly K r)}

def Punctual (I : Ideal (Poly K r)) : Prop :=
  ∃ N : ℕ, ∀ i : Fin r, MvPolynomial.X i ^ N ∈ I

theorem mon_mem_of_pow {a : Exp r} {i : Fin r} {N : ℕ}
    (hi : MvPolynomial.X i ^ N ∈ I) (h : N ≤ a i) : mon K a ∈ I := by
  have hd : (Pi.single i N : Exp r) ≤ a := by
    intro j
    by_cases he : j = i
    · subst j; simpa using h
    simp [Pi.single_eq_of_ne he]
  obtain ⟨d,rfl⟩ := exists_add_of_le hd
  rw [mon_add,mon_single]
  exact I.mul_mem_right _ hi

namespace Frame

variable (B : Frame I D)

def project : Poly K r →ₗ[K] I :=
  ((LinearMap.id : Poly K r →ₗ[K] Poly K r) - (synth D).comp (B.coord.toLinearMap.comp (quo I))).codRestrict (I.restrictScalars K)
    (fun x => by
      change x - synth D (B.coord (quo I x)) ∈ I
      rw [← quo_eq_zero,map_sub,B.reconstruct_quo,sub_self])

theorem project_val (x : Poly K r) :
    (B.project x).val = x - synth D (B.coord (quo I x)) := rfl

theorem project_self (x : I) : B.project x.val = x := by
  apply Subtype.ext
  rw [project_val,(quo_eq_zero I _).mpr x.property,map_zero,map_zero,sub_zero]

theorem project_synth (x : D → K) : B.project (synth D x) = 0 := by
  apply Subtype.ext
  rw [project_val,B.reconstruct,sub_self]
  rfl

theorem project_standard (a : D) : B.project (mon K a.val) = 0 := by
  have he : synth D (Pi.single a (1:K)) = mon K a.val := by
    simp [synth,Fintype.linearCombination_apply_single]
  rw [← he,B.project_synth]

def rem (a : Exp r) : I := B.project (mon K a)

theorem rem_add (a d : Exp r) :
    B.rem (a+d) = mon K d • B.rem a + ∑ u : D, B.reduction a u • B.rem (u.val+d) := by
  have he : mon K (a+d) = (mon K d • B.rem a : I).val +
      ∑ u : D, B.reduction a u • mon K (u.val+d) := by
    change mon K (a+d) = mon K d * (B.project (mon K a)).val + _
    rw [project_val,mon_add,mul_sub,mul_comm (mon K d) (mon K a),synth_apply,mul_sum]
    apply (sub_add_cancel _ _).symm.trans
    congr 1
    apply sum_congr rfl
    intro u _
    rw [mul_smul_comm,mul_comm,← mon_add]
    rfl
  unfold rem
  rw [he,map_add,B.project_self,map_sum]
  simp only [map_smul,rem]

/-- Matrix of the tangent vector, evaluated on the remainders and
expanded in standard monomials. -/
def entries : Tangent I →ₗ[K] (Exp r → Exp r → K) where
  toFun f a b := if hb : b ∈ D then B.coord (f (B.rem a)) ⟨b,hb⟩ else 0
  map_add' f g := by
    funext a b
    by_cases hb : b ∈ D <;> simp [hb]
  map_smul' t f := by
    funext a b
    by_cases hb : b ∈ D <;> simp [hb]

theorem entries_apply (f : Tangent I) (a : Exp r) (b : D) :
    B.entries f a b.val = B.coord (f (B.rem a)) b := by
  simp [entries,b.property]

theorem entries_source (f : Tangent I) (a b : Exp r) (ha : a ∈ D) : B.entries f a b = 0 := by
  have he : B.rem a = 0 := B.project_standard ⟨a,ha⟩
  simp [entries,he]

theorem entries_target (f : Tangent I) (a b : Exp r) (hb : b ∉ D) : B.entries f a b = 0 := by
  simp [entries,hb]

theorem entries_injective : Function.Injective B.entries := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hz (a : Exp r) : f (B.rem a) = 0 := by
    apply B.coord.injective
    funext b
    rw [map_zero, ← B.entries_apply, hf]
    rfl
  apply LinearMap.ext
  intro p
  change f p = 0
  rw [← B.project_self p]
  have he (q : Poly K r) : f (B.project q) = 0 := by
    induction q using poly_induction with
    | z => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
    | sm t x hx => rw [map_smul,LinearMap.map_smul_of_tower,hx,smul_zero]
    | m a _ => exact hz a
  exact he _

theorem entries_add (f : Tangent I) (a d : Exp r) (b : D) :
    B.entries f (a+d) b.val =
      (∑ u : D, B.entries f a u.val * B.reduction (u.val+d) b) +
      ∑ u : D, B.reduction a u * B.entries f (u.val+d) b.val := by
  rw [B.entries_apply,B.rem_add,map_add,map_smul,map_add,Pi.add_apply,B.mul_formula]
  simp only [map_sum, Finset.sum_apply,LinearMap.map_smul_of_tower, map_smul, Pi.smul_apply,
    smul_eq_mul,B.entries_apply]

theorem entries_vanish (f : Tangent I) (a b : Exp r) {i : Fin r} {N : ℕ}
    (hi : MvPolynomial.X i ^ N ∈ I) (ha : 2*N ≤ a i) : B.entries f a b = 0 := by
  have hd : (Pi.single i N : Exp r) ≤ a := by
    intro j
    by_cases he : j = i
    · subst j; simp; omega
    simp [Pi.single_eq_of_ne he]
  obtain ⟨d,rfl⟩ := exists_add_of_le hd
  simp only [Pi.add_apply,Pi.single_eq_same] at ha
  let q : I := ⟨mon K d,mon_mem_of_pow hi (by omega)⟩
  have he : B.rem (Pi.single i N + d) = (MvPolynomial.X i : Poly K r) ^ N • q := by
    rw [rem,mon_add,mon_single]
    exact B.project_self ((MvPolynomial.X i : Poly K r) ^ N • q)
  have hz : f (B.rem (Pi.single i N + d)) = 0 := by
    rw [he,map_smul]
    exact quo_annihilate (I := I) ⟨_,hi⟩ (f q)
  simp [entries,hz]

end Frame

end HilbertMax
