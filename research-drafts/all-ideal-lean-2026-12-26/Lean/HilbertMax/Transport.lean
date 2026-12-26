import HilbertMax.Monomials

/-!
# Change of polynomial coordinates

An algebra automorphism transports the quotient and the tangent space
at the same time. We use the result for translations and elementary
linear changes of variables.
-/

noncomputable section
namespace HilbertMax

open Module MvPolynomial

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable {r : ℕ} {K : Type*} [Field K]

abbrev Change (K : Type*) [Field K] (r : ℕ) := Poly K r ≃ₐ[K] Poly K r

def changeVars (x y : Fin r → Poly K r)
    (h : ∀ i, aeval y (x i) = X i) (h' : ∀ i, aeval x (y i) = X i) :
    Change K r :=
  AlgEquiv.ofAlgHom (aeval x) (aeval y)
    (by ext i : 1; simp only [AlgHom.comp_apply,aeval_X,h',AlgHom.id_apply])
    (by ext i : 1; simp only [AlgHom.comp_apply,aeval_X,h,AlgHom.id_apply])

theorem changeVars_apply (x y : Fin r → Poly K r)
    (h : ∀ i, aeval y (x i) = X i) (h' : ∀ i, aeval x (y i) = X i) (i) :
    changeVars x y h h' (X i) = x i := aeval_X _ _

def pull (e : Change K r) (I : Ideal (Poly K r)) : Ideal (Poly K r) :=
  Ideal.comap (e : Poly K r →+* Poly K r) I

@[simp] theorem mem_pull {e : Change K r} {I : Ideal (Poly K r)} {p : Poly K r} :
    p ∈ pull e I ↔ e p ∈ I := Iff.rfl

variable (e : Change K r) (I : Ideal (Poly K r))

@[simp] theorem pull_symm : pull e.symm (pull e I) = I := by
  ext p
  simp

def pullQuo : (Poly K r ⧸ pull e I) ≃ₐ[K] (Poly K r ⧸ I) :=
  Ideal.quotientEquivAlg _ I e (Ideal.map_comap_of_surjective
    (e : Poly K r →+* Poly K r) e.surjective I).symm

@[simp] theorem pullQuo_apply (p : Poly K r) :
    pullQuo e I (quo (pull e I) p) = quo I (e p) := rfl

theorem pull_finite [FiniteDimensional K (Poly K r ⧸ I)] :
    FiniteDimensional K (Poly K r ⧸ pull e I) :=
  FiniteDimensional.of_injective (pullQuo e I).toLinearMap (pullQuo e I).injective

@[simp] theorem pull_length : lengthK (pull e I) = lengthK I :=
  (pullQuo e I).toLinearEquiv.finrank_eq

def pullTangent : Tangent I →ₗ[K] Tangent (pull e I) where
  toFun f := {
    toFun := fun p => (pullQuo e I).symm (f ⟨e p.val,p.property⟩)
    map_add' := by
      intro x y
      have he : (⟨e (x+y).val,(x+y).property⟩ : I) =
          (⟨e x.val,x.property⟩ : I) + ⟨e y.val,y.property⟩ := by
        apply Subtype.ext
        exact map_add e x.val y.val
      rw [he,map_add,map_add]
    map_smul' := by
      intro a x
      have he : (⟨e (a • x).val,(a • x).property⟩ : I) =
          e a • (⟨e x.val,x.property⟩ : I) := by
        apply Subtype.ext
        exact map_mul e a x.val
      rw [he,map_smul,RingHom.id_apply,quo_smul,quo_smul]
      apply (pullQuo e I).injective
      rw [AlgEquiv.apply_symm_apply,map_mul,pullQuo_apply,AlgEquiv.apply_symm_apply] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro p
    exact map_add (pullQuo e I).symm _ _
  map_smul' := by
    intro t f
    apply LinearMap.ext
    intro p
    exact map_smul (pullQuo e I).symm t _

theorem pullTangent_injective : Function.Injective (pullTangent e I) := by
  intro f g h
  apply LinearMap.ext
  intro p
  let x : pull e I := ⟨e.symm p.val,mem_pull.mpr (by simp)⟩
  have hh := (pullQuo e I).symm.injective (show
      (pullQuo e I).symm (f ⟨e x.val,x.property⟩) =
        (pullQuo e I).symm (g ⟨e x.val,x.property⟩) from LinearMap.congr_fun h x)
  have he : (⟨e x.val,x.property⟩ : I) = p := Subtype.ext (e.apply_symm_apply _)
  rwa [he] at hh

theorem tang_le_pull [FiniteDimensional K (Poly K r ⧸ I)] :
    tang I ≤ tang (pull e I) := by
  have := pull_finite e I
  have := tangent_finite (pull e I)
  exact LinearMap.finrank_le_finrank_of_injective (pullTangent_injective e I)

@[simp] theorem pull_tang [FiniteDimensional K (Poly K r ⧸ I)] :
    tang (pull e I) = tang I := by
  have := pull_finite e I
  refine le_antisymm ?_ (tang_le_pull e I)
  simpa only [pull_symm] using tang_le_pull e.symm (pull e I)

end HilbertMax
