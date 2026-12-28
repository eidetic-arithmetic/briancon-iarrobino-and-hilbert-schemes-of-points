import QuotSupportOverlap

/-! # Whole-support membership in the actual Quot overlap -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical BigOperators

namespace HilbertQuarter.QuotScheme
open AffineTest FieldPointDimension ChartRing ChartPoints MatrixChart Monomial Overlap
open PolyModule QuotFunctor SmoothJets

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {m e n : ℕ} (J : Ideal (Pol K m))

local notation "D" => presentedConditions (e := e) (n := n) J
local notation "S" => fiberRing (F := F) J

private theorem reduction_det (I : Ideal (Pol F m)) (W : Kernel F m e)
    (hW : (I • ⊤ : Kernel F m e) ≤ W) (r : Pol F m) :
    (Algebra.lsmul (A := Pol F m) F F (Target W) r).det =
      (quotientAction (K := F) (W.map (reduceSupport I)) (Ideal.Quotient.mk I r)).det := by
  let W' := W.map (reduceSupport I)
  let f := (W'.mkQ.restrictScalars F).comp (reduceSupportLinear I)
  have hker : LinearMap.ker f = W.restrictScalars F := by
    ext v
    rw [LinearMap.mem_ker]
    change W'.mkQ (reduceSupport I v) = 0 ↔ v ∈ W
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change v ∈ Submodule.comap (reduceSupport I) W' ↔ _
    rw [Submodule.comap_map_eq,ker_reduceSupport,sup_eq_left.mpr hW]
  have hsurj : Function.Surjective f := W'.mkQ_surjective.comp (by
    intro v
    choose w hw using fun j => Ideal.Quotient.mk_surjective (v j)
    exact ⟨w,funext hw⟩)
  let E : Target W ≃ₗ[F] ((Fin e → Pol F m ⧸ I) ⧸ W') := (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
  have hcomm (u : Target W) :
      E ((Algebra.lsmul (A := Pol F m) F F (Target W) r) u) =
        quotientAction (K := F) W' (Ideal.Quotient.mk I r) (E u) := by
    obtain ⟨v,rfl⟩ := W.mkQ_surjective u
    change W'.mkQ (reduceSupport I (r • v)) =
      Ideal.Quotient.mk I r • W'.mkQ (reduceSupport I v)
    rw [LinearMap.map_smulₛₗ,map_smul]
  have hE : E.toLinearMap ∘ₗ Algebra.lsmul (A := Pol F m) F F (Target W) r ∘ₗ
      E.symm.toLinearMap = quotientAction (K := F) W' (Ideal.Quotient.mk I r) := by
    apply LinearMap.ext
    intro u
    exact (hcomm (E.symm u)).trans (congrArg _ (E.apply_symm_apply u))
  rw [← hE]
  exact (LinearMap.det_conj _ E).symm

private theorem chart_det_fiber (i : Index m e n) (p : PresentedChart i J →ₐ[K] F) (g : Pol K m) :
    p (principalSupportDet i J g) =
      (quotientAction (K := F) (presentedFieldPoints J ((D).cutRealize i p)).val
        (presentedDenominator (A := F) J g)).det := by
  let a := (D).cutRealize i p
  let N := (presentedPolynomialPoints J a).val.val
  have hN : N = presentedPolynomialKernel i J p := by
    change (fieldPoint K false F ((D).forgetPoint a)).val = _
    apply fieldPoint_eq (f := presentedUnderlying i J p)
    exact (presentedRealize_forget J i p).symm
  have hI : (fiberIdeal (F := F) J • ⊤ : Kernel F m e) ≤ N :=
    (presentedPolynomialPoints J a).property
  rw [principalSupportDet_eval]
  change (presentedPolynomialAction i J p (MvPolynomial.map (algebraMap K F) g)).det =
    (quotientAction (K := F) (N.map (reduceSupport (fiberIdeal J)))
      (presentedDenominator (A := F) J g)).det
  rw [chartAction_det,← hN]
  exact reduction_det (fiberIdeal J) N hI _

/-- The map from the ambient coordinate algebra to its presentation over
the test field. -/
def ambientFiberRingMap : (Pol K m ⧸ J) →+* S :=
  Ideal.quotientMap (fiberIdeal (F := F) J) (MvPolynomial.map (algebraMap K F))
    Ideal.le_comap_map

/-- The actual topological point of the original affine scheme obtained
from a field-valued point of its coefficient extension. -/
def ambientSupportPoint (x : S →ₐ[F] F) : PrimeSpectrum (Pol K m ⧸ J) :=
  PrimeSpectrum.comap (x.toRingHom.comp (ambientFiberRingMap J)) ⊥

@[simp] theorem ambientSupportPoint_mem_basic (x : S →ₐ[F] F) (g : Pol K m) :
    ambientSupportPoint J x ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk J g) ↔
      x (presentedDenominator (A := F) J g) ≠ 0 := Iff.rfl

/-- The principal support open uses multiplication on the actual
base-changed quotient, independently of any normalized chart. -/
theorem principalSupportOpen_iff_det (a : FieldPointDimension.Points (D).cutBase F)
    (g : Pol K m) :
    a.val (default : affine F) ∈ principalSupportOpen J g ↔
      (quotientAction (K := F) (presentedFieldPoints J a).val
        (presentedDenominator (A := F) J g)).det ≠ 0 := by
  obtain ⟨i,p,rfl⟩ := (D).cut_factor a
  rw [principalSupportOpen_mem_iff,isUnit_iff_ne_zero,chart_det_fiber]

/-- For any exact split support of a field-valued Quot point, membership in
the actual overlap open is equivalent to containing its entire support. -/
theorem supportOverlapOpen_iff_support (a : FieldPointDimension.Points (D).cutBase F)
    {I : Type} [Fintype I] (x : I → S →ₐ[F] F) (len : I → ℕ)
    (N : ∀ t, Submodule (Jet (x t) (len t)) (Fin e → Jet (x t) (len t)))
    (hx : Function.Injective x)
    (hW : glueSupport (fun t => RingHom.ker (x t).toRingHom ^ len t) N =
      (presentedFieldPoints J a).val)
    (hpos : ∀ t, 0 < Module.finrank F ((Fin e → Jet (x t) (len t)) ⧸ N t))
    (U : (affine (Pol K m ⧸ J)).Opens) :
    a.val (default : affine F) ∈ supportOverlapOpen J U ↔
      ∀ t, ambientSupportPoint J (x t) ∈ U := by
  let W := (presentedFieldPoints J a).val
  let : Module.Finite F ((Fin e → S) ⧸ W) := (presentedFieldPoints J a).property.1
  have hdet (g : Pol K m) :
      a.val (default : affine F) ∈ principalSupportOpen J g ↔
      ∀ t, ambientSupportPoint J (x t) ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk J g) := by
    rw [principalSupportOpen_iff_det]
    simp only [ambientSupportPoint_mem_basic]
    exact quotientAction_det_ne_zero_iff_support W x len N hx hW hpos _
  constructor
  · intro h
    obtain ⟨⟨g,hg⟩,hq⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact fun t => hg ((hdet g).mp hq t)
  · intro h
    obtain ⟨f,hf,hx⟩ := exists_basicOpen_containing_finite U
      (fun t => ambientSupportPoint J (x t)) h
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective f
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g,hf⟩,(hdet g).mpr hx⟩

/-- Every point over an algebraically closed test field carries an actual
finite support, with exact membership in every ambient-open Quot overlap. -/
theorem exists_supportOverlapOpen_iff [IsAlgClosed F]
    (a : FieldPointDimension.Points (D).cutBase F) :
    ∃ (I : Type) (_ : Fintype I) (x : I → S →ₐ[F] F) (len : I → ℕ),
      Function.Injective x ∧ (∀ t, 0 < len t) ∧ (∑ t, len t) = n ∧
      ∃ N : ∀ t, Submodule (Jet (x t) (len t)) (Fin e → Jet (x t) (len t)),
        (∀ t, Module.Finite F ((Fin e → Jet (x t) (len t)) ⧸ N t) ∧
          Module.finrank F ((Fin e → Jet (x t) (len t)) ⧸ N t) = len t) ∧
        glueSupport (fun t => RingHom.ker (x t).toRingHom ^ len t) N =
          (presentedFieldPoints J a).val ∧
        ∀ U : (affine (Pol K m ⧸ J)).Opens,
          a.val (default : affine F) ∈ supportOverlapOpen J U ↔
            ∀ t, ambientSupportPoint J (x t) ∈ U := by
  let W := (presentedFieldPoints J a).val
  let : Module.Finite F ((Fin e → S) ⧸ W) := (presentedFieldPoints J a).property.1
  obtain ⟨I,_,x,len,hx,hpos,hs,N,hN,hW,_⟩ := affine_support_exact_open (K := F) W
  exact ⟨I,inferInstance,x,len,hx,hpos,hs.trans (presentedFieldPoints J a).property.2,
    N,hN,hW,supportOverlapOpen_iff_support J a x len N hx hW
      (fun t => (hpos t).trans_eq (hN t).2.symm)⟩

/-- Membership in the actual overlap open is invariant under every test
field extension. In particular, split support over an algebraic closure
tests membership for the original point. -/
theorem supportOverlapOpen_mem_changeField {G : Type} [Field G] [Algebra K G]
    (j : F →ₐ[K] G) (a : FieldPointDimension.Points (D).cutBase F)
    (U : (affine (Pol K m ⧸ J)).Opens) :
    (changeField j a).val (default : affine G) ∈ supportOverlapOpen J U ↔
      a.val (default : affine F) ∈ supportOverlapOpen J U := by
  change a.val (spec j.toRingHom (default : affine G)) ∈ supportOverlapOpen J U ↔ _
  rw [Subsingleton.elim (spec j.toRingHom (default : affine G)) (default : affine F)]

end HilbertQuarter.QuotScheme
