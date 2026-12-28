import GrassmannianSocleFamily
import MeshMarkedTensorFamily
import FiniteProjectiveRankCompare
import PresentedQuotAffineEquivalence

/-! # Extending socle planes as marked polynomial quotients -/

noncomputable section
open scoped Classical BigOperators TensorProduct
open AlgebraicGeometry CategoryTheory
open MvPolynomial Module

namespace HilbertQuarter.Mesh
open ChartRing Monomial PolyModule QuotFunctor QuotScheme
attribute [local instance] varType

variable {K H M : Type} [Field K] [AddCommGroup H] [Module K H] [Module.Finite K H]
    [AddCommGroup M] [Module K M] [Module.Finite K M] {m e q : ℕ}
    [Module (Pol K m) M] [IsScalarTower K (Pol K m) M]
    (i : H →ₗ[K] M) (hi : Function.Injective i)
    (hzero : ∀ j, (moduleCoordinates K M m j).comp i = 0)
    (p : (Fin e → Pol K m) →ₗ[Pol K m] M)

variable {A : Type} [CommRing A] [Algebra K A]

include hzero in
/-- The stable kernel is the inverse image of the chosen plane under the
fixed presentation after coefficient change. -/
def grassmannianMarkedKernel (N : Grassmannian A (A ⊗[K] H) q) : Kernel A m e where
  carrier := {w | tensorMarkedRead p A w ∈ (grassmannianExtend i hi N).toSubmodule}
  zero_mem' := by
    change tensorMarkedRead p A 0 ∈ (grassmannianExtend i hi N).toSubmodule
    rw [map_zero]
    exact (grassmannianExtend i hi N).toSubmodule.zero_mem
  add_mem' hu hv := by
    change tensorMarkedRead p A (_ + _) ∈ (grassmannianExtend i hi N).toSubmodule
    rw [map_add]
    exact (grassmannianExtend i hi N).toSubmodule.add_mem hu hv
  smul_mem' r w hw := by
    let W := (grassmannianExtend i hi N).toSubmodule
    change tensorMarkedRead p A (r • w) ∈ W
    rw [tensorMarkedRead, QuotPrincipal.read_smul]
    change tensorMarkedAction A r (tensorMarkedRead p A w) ∈ W
    have hpres (z : A ⊗[K] M) (hz : z ∈ W) : tensorMarkedAction A r z ∈ W := by
      induction r using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, one_apply_eq_self]
        exact W.smul_mem c hz
      | add r s hr hs => rw [map_add, LinearMap.add_apply]; exact W.add_mem hr hs
      | mul_X r j _ =>
        rw [map_mul, mul_apply_eq_comp, tensorMarkedAction, PolyModule.rep_X]
        rw [show tensorCoordinates A j z = 0 from LinearMap.mem_ker.mp
          (grassmannianExtend_annihilated i hi N (moduleCoordinates K M m j) (hzero j) hz)]
        rw [map_zero]
        exact W.zero_mem
    exact hpres _ hw

private def grassmannianMarkedQuotientEquiv (hp : Function.Surjective p)
    (N : Grassmannian A (A ⊗[K] H) q) :
    Target (grassmannianMarkedKernel i hi hzero p N) ≃ₗ[A]
      ((A ⊗[K] M) ⧸ (grassmannianExtend i hi N).toSubmodule) := by
  let W := (grassmannianExtend i hi N).toSubmodule
  let f := W.mkQ.comp (tensorMarkedRead p A)
  have hf : Function.Surjective f := W.mkQ_surjective.comp (tensorMarkedRead_surjective p A hp)
  have he : (grassmannianMarkedKernel i hi hzero p N).restrictScalars A = f.ker := by
    ext w
    exact (Submodule.Quotient.mk_eq_zero W).symm
  exact ((Submodule.Quotient.restrictScalarsEquiv A _).symm.trans
    (Submodule.quotEquivOfEq _ _ he)).trans (f.quotKerEquivOfSurjective hf)

variable (J : Ideal (Pol K m)) (hJ : ∀ z ∈ J, ∀ x : M, z • x = 0)
variable (hp : Function.Surjective p)

local notation "n₀" => q + (finrank K M - finrank K H)

/-- The extended plane defines a marked finite projective quotient of the
original polynomial presentation, with the required fiber rank. -/
def grassmannianMarkedPointKernel (N : Grassmannian A (A ⊗[K] H) q) :
    AffinePresentedKernels (A := A) (e := e) (n := n₀) J := by
  let W := grassmannianExtend i hi N
  let E := grassmannianMarkedQuotientEquiv i hi hzero p hp N
  let _ : Module.Finite A (Target (grassmannianMarkedKernel i hi hzero p N)) :=
    Module.Finite.equiv E.symm
  let _ : Module.Projective A (Target (grassmannianMarkedKernel i hi hzero p N)) :=
    Module.Projective.of_equiv E.symm
  refine ⟨grassmannianMarkedKernel i hi hzero p N, ?_, inferInstance, inferInstance, ?_⟩
  · intro z hz j
    change tensorMarkedRead p A (MvPolynomial.map (algebraMap K A) z • gen A m e j) ∈ W.toSubmodule
    rw [tensorMarkedRead, QuotPrincipal.read_smul, ← tensorMarkedRead,
      tensorMarkedRead_generator, tensorMarkedGenerators, tensorMarkedAction_ground,
      hJ z hz, TensorProduct.tmul_zero]
    exact W.toSubmodule.zero_mem
  · intro t
    rw [← Module.rankAtStalk_eq, congrFun (Module.rankAtStalk_eq_of_equiv E) t]
    exact W.rankAtStalk_eq t

/-- The marked point of the presented Quot scheme attached to a
Grassmannian plane. -/
def grassmannianMarkedPoint (N : Grassmannian A (A ⊗[K] H) q) :
    AffinePresentedPoints (A := A) (e := e) (n := n₀) J :=
  (affinePresentedQuotientEquiv J).symm (grassmannianMarkedPointKernel i hi hzero p J hJ hp N)

/-- The marked polynomial kernel determines the original plane on every
affine test. -/
theorem grassmannianMarkedPoint_injective :
    Function.Injective (grassmannianMarkedPoint (A := A) (q := q) i hi hzero p J hJ hp) := by
  intro U V h
  have hUV := congrArg Subtype.val ((affinePresentedQuotientEquiv J).symm.injective h)
  have hW (N : Grassmannian A (A ⊗[K] H) q) :
      (grassmannianMarkedKernel i hi hzero p N).restrictScalars A =
        (grassmannianExtend i hi N).toSubmodule.comap (tensorMarkedRead p A) := rfl
  have h' := congrArg (Submodule.restrictScalars A) hUV
  change (grassmannianMarkedKernel i hi hzero p U).restrictScalars A =
    (grassmannianMarkedKernel i hi hzero p V).restrictScalars A at h'
  rw [hW, hW] at h'
  have hh := congrArg (Submodule.map (tensorMarkedRead p A)) h'
  rw [Submodule.map_comap_eq_of_surjective (tensorMarkedRead_surjective p A hp),
    Submodule.map_comap_eq_of_surjective (tensorMarkedRead_surjective p A hp)] at hh
  apply Grassmannian.ext
  rw [← grassmannianExtend_recovers i hi U, ← grassmannianExtend_recovers i hi V, hh]

variable {B : Type} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)

set_option maxHeartbeats 1200000 in
/-- The action and the prescribed marking survive arbitrary coefficient
change. -/
theorem grassmannianMarkedPoint_natural (N : Grassmannian A (A ⊗[K] H) q) :
    changeAffinePresentedPoint J φ (grassmannianMarkedPoint i hi hzero p J hJ hp N) =
      grassmannianMarkedPoint i hi hzero p J hJ hp (Grassmannian.map φ N) := by
  let D := grassmannianMarkedPoint i hi hzero p J hJ hp N
  let W := (affinePresentedQuotientEquiv J) (changeAffinePresentedPoint J φ D)
  let W' := grassmannianMarkedPointKernel i hi hzero p J hJ hp (Grassmannian.map φ N)
  have hW : W.val = Change.extend φ.toRingHom (grassmannianMarkedKernel i hi hzero p N) := by
    unfold W
    rw [affinePresentedQuotientEquiv_natural]
    have h := (affinePresentedQuotientEquiv J).apply_symm_apply
      (grassmannianMarkedPointKernel i hi hzero p J hJ hp N)
    exact congrArg (fun w => Change.extend φ.toRingHom w.val) h
  have hle : W.val ≤ W'.val := by
    rw [hW]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change tensorMarkedRead p B (Change.coeff φ.toRingHom v) ∈
      (grassmannianExtend i hi (Grassmannian.map φ N)).toSubmodule
    rw [← tensorMarkedRead_natural p φ, ← grassmannianExtend_natural i hi φ, grassmannianMap_span]
    exact Submodule.subset_span ⟨_, hv, rfl⟩
  have hEq : W.val = W'.val := by
    let f := (Submodule.factor hle).restrictScalars B
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨v, rfl⟩ := W'.val.mkQ_surjective z
      exact ⟨W.val.mkQ v, Submodule.factor_mk hle v⟩
    let _ : Module.Finite B (Target W.val) := W.property.2.1
    let _ : Module.Projective B (Target W.val) := W.property.2.2.1
    let _ : Module.Finite B (Target W'.val) := W'.property.2.1
    let _ : Module.Projective B (Target W'.val) := W'.property.2.2.1
    have hr : rankAtStalk (R := B) (Target W.val) = rankAtStalk (R := B) (Target W'.val) := by
      funext t
      rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq,
        W.property.2.2.2 t, W'.property.2.2.2 t]
    have hinj := injective_of_surjective_of_rankAtStalk_eq f hf hr
    apply le_antisymm hle
    intro v hv
    have hz : f (W.val.mkQ v) = 0 :=
      (Submodule.factor_mk hle v).trans ((Submodule.Quotient.mk_eq_zero W'.val).mpr hv)
    exact (Submodule.Quotient.mk_eq_zero W.val).mp (hinj (hz.trans (map_zero f).symm))
  apply (affinePresentedQuotientEquiv J).injective
  exact (Subtype.ext hEq).trans ((affinePresentedQuotientEquiv J).apply_symm_apply _).symm

end HilbertQuarter.Mesh
