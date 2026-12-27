import HilbertMax.Deformation

/-!
# Intrinsic addition and scaling of embedded deformations

Add two lifts of the same base polynomial by adding just their epsilon
coefficients. For scaling by `c`, the resulting coefficient is determined
modulo `I`, including when `c = 0`. These prescriptions determine the
output ideals uniquely, before putting a module structure on the fiber.
-/

noncomputable section
namespace HilbertMax.FirstOrder
open Module
open scoped DualNumber

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable {r : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)}

def pair (p q : Poly K r) : Thick K r :=
  liftPoly p + (ε : K[ε]) • liftPoly q

@[simp] theorem base_pair (p q : Poly K r) : base (pair p q) = p := by simp [pair]
@[simp] theorem part_pair (p q : Poly K r) : part (pair p q) = q := by simp [pair,part_add]

theorem fiber_ext {J L : Fiber I}
    (h : ∀ p q, pair p q ∈ J.val ↔ pair p q ∈ L.val) : J = L := by
  apply Subtype.ext
  ext x
  have he : pair (base x) (part x) = x := expansion x
  rw [← he,h]

def SumRule (J L M : Fiber I) : Prop :=
  ∀ p q, pair p q ∈ M.val ↔
    ∃ u v, pair p u ∈ J.val ∧ pair p v ∈ L.val ∧ u+v = q

def ScaleRule (c : K) (J M : Fiber I) : Prop :=
  ∀ p q, pair p q ∈ M.val ↔ ∃ u, pair p u ∈ J.val ∧ q-c • u ∈ I

variable [FiniteDimensional K (Poly K r ⧸ I)]

def vector (J : Fiber I) : Tangent I := (tangentEquiv I).symm J

theorem vector_injective : Function.Injective (vector (I := I)) := (tangentEquiv I).symm.injective

@[simp] theorem vector_equiv (f : Tangent I) : vector (tangentEquiv I f) = f :=
  (tangentEquiv I).symm_apply_apply f

theorem pair_mem (J : Fiber I) (p q : Poly K r) :
    pair p q ∈ J.val ↔ ∃ h : p ∈ I, quo I q = vector J ⟨p,h⟩ := by
  have he := tangentEquiv_spec (vector J) (pair p q)
  rw [show tangentEquiv I (vector J) = J from (tangentEquiv I).apply_symm_apply _] at he
  simpa only [base_pair,part_pair] using he

theorem sum_rule (J L : Fiber I) :
    SumRule J L (tangentEquiv I (vector J + vector L)) := by
  intro p q
  rw [pair_mem,vector_equiv]
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨u,hu⟩ := quo_surjective I (vector J ⟨p,h⟩)
    refine ⟨u,q-u,(pair_mem J p u).mpr ⟨h,hu⟩,(pair_mem L p _).mpr ⟨h,?_⟩,add_sub_cancel _ _⟩
    rw [map_sub,he,hu,LinearMap.add_apply,add_sub_cancel_left]
  rintro ⟨u,v,hu,hv,rfl⟩
  obtain ⟨h,he⟩ := (pair_mem _ _ _).mp hu
  obtain ⟨_,he'⟩ := (pair_mem _ _ _).mp hv
  exact ⟨h, by rw [map_add,LinearMap.add_apply,he,he']⟩

theorem scale_rule (c : K) (J : Fiber I) :
    ScaleRule c J (tangentEquiv I (c • vector J)) := by
  intro p q
  rw [pair_mem,vector_equiv]
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨u,hu⟩ := quo_surjective I (vector J ⟨p,h⟩)
    refine ⟨u,(pair_mem J p u).mpr ⟨h,hu⟩,?_⟩
    rw [← quo_eq_zero,map_sub,map_smul,hu,he,LinearMap.smul_apply,sub_self]
  rintro ⟨u,hu,hq⟩
  obtain ⟨h,he⟩ := (pair_mem _ _ _).mp hu
  rw [← quo_eq_zero,map_sub,map_smul,sub_eq_zero,he] at hq
  exact ⟨h,hq⟩

theorem sum_exists_unique (J L : Fiber I) : ∃! M, SumRule J L M := by
  refine ⟨_,sum_rule J L,fun M h => fiber_ext fun p q => ?_⟩
  exact (h p q).trans ((sum_rule J L) p q).symm

theorem scale_exists_unique (c : K) (J : Fiber I) : ∃! M, ScaleRule c J M := by
  refine ⟨_,scale_rule c J,fun M h => fiber_ext fun p q => ?_⟩
  exact (h p q).trans ((scale_rule c J) p q).symm

end HilbertMax.FirstOrder
