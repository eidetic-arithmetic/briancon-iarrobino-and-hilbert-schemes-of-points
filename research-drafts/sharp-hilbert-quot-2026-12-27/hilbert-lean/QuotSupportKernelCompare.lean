import QuotSupportGluing
import PresentedQuotPrincipalRepresented

/-! # Equality on concrete principal support opens over affine tests -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing ChartPoints MatrixChart Monomial Overlap PolyModule QuotFunctor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {m e n : ℕ} (J : Ideal (Pol K m))
local notation "D" => presentedConditions (e := e) (n := n) J

/-- Equality of two normalized maps to the presented Quot scheme is
exactly equality of their original polynomial kernels. -/
theorem presentedRealize_eq_iff_polyKernel {i j : Index m e n}
    (p : PresentedChart i J →ₐ[K] A) (q : PresentedChart j J →ₐ[K] A) :
    presentedRealize J i p = presentedRealize J j q ↔
      presentedPolynomialKernel i J p = presentedPolynomialKernel j J q := by
  constructor
  · intro h
    have he := congrArg (fun a => a ≫ (D).cutForget) h
    rw [presentedRealize_forget,presentedRealize_forget,realize_eq] at he
    exact he
  · intro h
    apply ((D).cut_equal_iff _ _ _ _).mpr
    apply (QuotScheme.equal_iff K false i j _ _).mp
    have hp := presentedRealize_forget J i p
    have hq := presentedRealize_forget J j q
    rw [presentedRealize,Category.assoc,(D).cutPatch_forget,← Category.assoc] at hp hq
    rw [hp,hq]
    exact (realize_eq K false i j _ _).mpr h

variable (g : Pol K m)

abbrev PrincipalSupportRing (i : Index m e n) :=
  Localization.Away (principalSupportDet i J g)

/-- Reinterpret a normalized principal point on the underlying
presented affine Quot scheme. -/
theorem principalSupportMap_spec (i : Index m e n) (p : PrincipalSupportRing J g i →ₐ[K] A) :
    spec p.toRingHom ≫ principalSupportMap J i g =
      presentedRealize J i (principalSupportPoints i J g p).val := by
  rw [principalSupportMap,← Category.assoc,presentedRealize]
  unfold principalSupportInclusion inclusion spec
  rw [← Spec.map_comp]
  rfl

/-- A principal support point over an affine test, valued in the actual
support open of the glued Quot scheme. -/
def principalSupportRealize (i : Index m e n) (p : PrincipalSupportRing J g i →ₐ[K] A) :
    affine A ⟶ (principalSupportOpen (e := e) (n := n) J g : Scheme) :=
  spec p.toRingHom ≫ toPrincipalSupportOpen J g i

@[reassoc]
theorem principalSupportRealize_ι (i : Index m e n) (p : PrincipalSupportRing J g i →ₐ[K] A) :
    principalSupportRealize J g i p ≫ (principalSupportOpen (e := e) (n := n) J g).ι =
      presentedRealize J i (principalSupportPoints i J g p).val := by
  rw [principalSupportRealize,Category.assoc,toPrincipalSupportOpen_ι,principalSupportMap_spec]

/-- On the concrete support open, equality of normalized maps is
exactly equality of their localized stable kernels over the test ring. -/
theorem principalSupportRealize_eq_iff_kernel {i j : Index m e n}
    (p : PrincipalSupportRing J g i →ₐ[K] A) (q : PrincipalSupportRing J g j →ₐ[K] A) :
    principalSupportRealize J g i p = principalSupportRealize J g j q ↔
      (principalSupportKernels i J g p).val = (principalSupportKernels j J g q).val := by
  rw [← cancel_mono (principalSupportOpen (e := e) (n := n) J g).ι]
  rw [principalSupportRealize_ι,principalSupportRealize_ι,presentedRealize_eq_iff_polyKernel]
  let p' := principalSupportPoints i J g p
  let q' := principalSupportPoints j J g q
  change presentedPolynomialKernel i J p'.val = presentedPolynomialKernel j J q'.val ↔
    supportedKernel i J g p'.val p'.property = supportedKernel j J g q'.val q'.property
  constructor
  · intro h
    rw [supportedKernel_span,supportedKernel_span,h]
  · intro h
    ext a
    rw [← supportedKernel_polynomial_mem i J g p'.val p'.property,
      ← supportedKernel_polynomial_mem j J g q'.val q'.property,h]

/-- The actual support open carries the original Quot structural map. -/
def principalSupportBase :
    (principalSupportOpen (e := e) (n := n) J g : Scheme) ⟶ affine K :=
  (principalSupportOpen J g).ι ≫ (D).cutBase

@[reassoc]
theorem toPrincipalSupportOpen_base (i : Index m e n) :
    toPrincipalSupportOpen J g i ≫ principalSupportBase J g =
      spec (algebraMap K (PrincipalSupportRing J g i)) := by
  rw [principalSupportBase,← Category.assoc,toPrincipalSupportOpen_ι,principalSupportMap,
    Category.assoc,(D).cutPatch_base]
  unfold principalSupportInclusion inclusion spec
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K
    (PresentedChart i J) (PrincipalSupportRing J g i)).symm)

end HilbertQuarter.QuotScheme
