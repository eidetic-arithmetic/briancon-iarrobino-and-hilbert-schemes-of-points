import HilbertMax.FiberRules

/-!
# The embedded tangent space as a vector space

Addition and scalar multiplication on the fiber are defined by the
unique common-lift and scaling rules. The graph correspondence with
linear maps is linear for these operations.
-/

noncomputable section
namespace HilbertMax.FirstOrder
open Module

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable {r : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)}
  [FiniteDimensional K (Poly K r ⧸ I)]

instance : Add (Fiber I) := ⟨fun J L => (sum_exists_unique J L).exists.choose⟩
instance : SMul K (Fiber I) := ⟨fun c J => (scale_exists_unique c J).exists.choose⟩
instance : Zero (Fiber I) := ⟨tangentEquiv I 0⟩
instance : Neg (Fiber I) := ⟨fun J => (-1 : K) • J⟩

theorem add_rule (J L : Fiber I) : SumRule J L (J+L) :=
  (sum_exists_unique J L).exists.choose_spec

theorem smul_rule (c : K) (J : Fiber I) : ScaleRule c J (c • J) :=
  (scale_exists_unique c J).exists.choose_spec

@[simp] theorem vector_add (J L : Fiber I) : vector (J+L) = vector J + vector L := by
  rw [(sum_exists_unique J L).unique (add_rule J L) (sum_rule J L),vector_equiv]

@[simp] theorem vector_smul (c : K) (J : Fiber I) : vector (c • J) = c • vector J := by
  rw [(scale_exists_unique c J).unique (smul_rule c J) (scale_rule c J),vector_equiv]

@[simp] theorem vector_zero : vector (0 : Fiber I) = 0 := vector_equiv _

@[simp] theorem vector_neg (J : Fiber I) : vector (-J) = -vector J := by
  change vector ((-1 : K) • J) = _
  rw [vector_smul]
  exact neg_one_smul K (vector J)

instance : AddCommGroup (Fiber I) where
  add_assoc _ _ _ := vector_injective (by simp only [vector_add,add_assoc])
  add_comm _ _ := vector_injective (by simp only [vector_add,add_comm])
  zero_add _ := vector_injective (by simp only [vector_add,vector_zero,zero_add])
  add_zero _ := vector_injective (by simp only [vector_add,vector_zero,add_zero])
  neg_add_cancel _ := vector_injective (by simp only [vector_add,vector_neg,vector_zero,neg_add_cancel])
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module K (Fiber I) :=
  Function.Injective.module K ⟨⟨vector,vector_zero⟩,vector_add⟩ vector_injective vector_smul

def fiberEquiv (I : Ideal (Poly K r)) [FiniteDimensional K (Poly K r ⧸ I)] :
    Fiber I ≃ₗ[K] Tangent I :=
  { (tangentEquiv I).symm with
    map_add' := vector_add
    map_smul' := vector_smul }

theorem fiber_finite (I : Ideal (Poly K r)) [FiniteDimensional K (Poly K r ⧸ I)] :
    FiniteDimensional K (Fiber I) := by
  have := tangent_finite I
  exact FiniteDimensional.of_injective (fiberEquiv I).toLinearMap (fiberEquiv I).injective

theorem fiber_finrank (I : Ideal (Poly K r)) [FiniteDimensional K (Poly K r ⧸ I)] :
    finrank K (Fiber I) = tang I := (fiberEquiv I).finrank_eq

theorem zero_pair (p q : Poly K r) : pair p q ∈ (0 : Fiber I).val ↔ p ∈ I ∧ q ∈ I := by
  simp only [pair_mem,vector_zero,LinearMap.zero_apply,quo_eq_zero,exists_prop]

theorem add_pair (J L : Fiber I) (p q : Poly K r) :
    pair p q ∈ (J+L).val ↔
      ∃ u v, pair p u ∈ J.val ∧ pair p v ∈ L.val ∧ u+v = q :=
  add_rule J L p q

theorem smul_pair (c : K) (J : Fiber I) (p q : Poly K r) :
    pair p q ∈ (c • J).val ↔ ∃ u, pair p u ∈ J.val ∧ q-c • u ∈ I :=
  smul_rule c J p q

end HilbertMax.FirstOrder
