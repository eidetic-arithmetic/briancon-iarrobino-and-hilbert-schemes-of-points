import PresentedQuotPrincipalKernel
import PresentedQuotientPoints
import SmoothSupportOpenness
import FiniteOverlapNeighborhood

/-! # Actual open overlaps of presented affine Quot schemes -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace HilbertQuarter.QuotScheme
open AffineTest FieldPointDimension ChartRing ChartPoints MatrixChart Monomial Overlap PolyModule QuotFunctor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {m e n : ℕ} (J : Ideal (Pol K m))

local notation "D" => presentedConditions (e := e) (n := n) J

/-- A normalized point viewed in the glued presented Quot scheme. -/
def presentedRealize (i : Index m e n) (p : PresentedChart i J →ₐ[K] A) :
    affine A ⟶ (D).cutScheme := spec (A := PresentedChart i J) p.toRingHom ≫ (D).cutPatch i

theorem presentedRealize_forget (i : Index m e n) (p : PresentedChart i J →ₐ[K] A) :
    presentedRealize J i p ≫ (D).cutForget =
      realize K false i (presentedUnderlying i J p) := by
  rw [presentedRealize,Category.assoc,(D).cutPatch_forget,← Category.assoc]
  unfold ClosedConditions.includeCut realize spec
  rw [← Spec.map_comp]
  rfl

theorem chartAction_det (i : Index m e n) (p : PresentedChart i J →ₐ[K] A)
    (r : Pol A m) :
    (presentedPolynomialAction i J p r).det =
      (Algebra.lsmul (A := Pol A m) A A (Target (presentedPolynomialKernel i J p)) r).det := by
  let N := presentedPolynomialKernel i J p
  let x := presentedEntries i J p
  let h := (points K A i.L i.h false (presentedUnderlying i J p)).property
  let ρ := presentedPolynomialAction i J p r
  let E := LinearEquiv.ofBijective (basisMap i.L N) (presentedBasisChart J i p).val.property.1
  have hE (u : Space i.L A) : E (ρ u) = r • E u := by
    have hm := QuotFunctor.modulo i.L _ _ h (r • sectionMap i.L A u)
    rw [PolyModule.read_smul,QuotFunctor.split i.L _ _ h,QuotFunctor.projection_smul] at hm
    exact hm
  have he : E.toLinearMap ∘ₗ ρ ∘ₗ E.symm.toLinearMap =
      Algebra.lsmul (A := Pol A m) A A (Target N) r := by
    apply LinearMap.ext
    intro a
    exact (hE (E.symm a)).trans (congrArg (r • ·) (E.apply_symm_apply a))
  rw [← he,LinearMap.det_conj]

/-- The determinant of multiplication by an ambient polynomial is
independent of the normalization of a quotient, over any coefficient ring. -/
theorem principalSupportDet_eq_of_presentedRealize_eq {i j : Index m e n}
    {p : PresentedChart i J →ₐ[K] A} {q : PresentedChart j J →ₐ[K] A}
    (h : presentedRealize J i p = presentedRealize J j q) (g : Pol K m) :
    p (principalSupportDet i J g) = q (principalSupportDet j J g) := by
  have hf := congrArg (fun a => a ≫ (D).cutForget) h
  rw [presentedRealize_forget,presentedRealize_forget,realize_eq] at hf
  have hN : presentedPolynomialKernel i J p = presentedPolynomialKernel j J q := hf
  rw [principalSupportDet_eval,principalSupportDet_eval]
  change (presentedPolynomialAction i J p (MvPolynomial.map (algebraMap K A) g)).det =
    (presentedPolynomialAction j J q (MvPolynomial.map (algebraMap K A) g)).det
  rw [chartAction_det,chartAction_det,hN]

/-- The principal-support patch maps by an open immersion to the glued
presented Quot scheme. -/
def principalSupportMap (i : Index m e n) (g : Pol K m) :
    principalSupportPatch i J g ⟶ (D).cutScheme := principalSupportInclusion i J g ≫ (D).cutPatch i

instance (i : Index m e n) (g : Pol K m) : IsOpenImmersion (principalSupportMap J i g) := by
  let : IsOpenImmersion ((D).cutPatch i) := (D).cutPatch_open i
  unfold principalSupportMap
  infer_instance

/-- The principal-support open in the whole presented Quot scheme. -/
def principalSupportOpen (g : Pol K m) : (D).cutScheme.Opens :=
  ⨆ i : Index m e n, (principalSupportMap J i g).opensRange

/-- The concrete overlap with any open of the ambient presented affine
scheme, formed from the principal support opens contained in it. -/
def supportOverlapOpen (U : (affine (Pol K m ⧸ J)).Opens) : (D).cutScheme.Opens :=
  ⨆ g : {g : Pol K m // PrimeSpectrum.basicOpen (Ideal.Quotient.mk J g) ≤ U},
    principalSupportOpen J g.val

/-- On a field-valued normalized chart, the determinant is a unit exactly
when the point lies in the primitive principal support open of that chart. -/
theorem principalSupport_chart_mem_iff {F : Type} [Field F] [Algebra K F]
    (i : Index m e n) (p : PresentedChart i J →ₐ[K] F) (g : Pol K m) :
    ((D).cutRealize i p).val (default : affine F) ∈ (principalSupportMap J i g).opensRange ↔
      IsUnit (p (principalSupportDet i J g)) := by
  let d := principalSupportDet i J g
  have hr : Set.range (principalSupportInclusion i J g) =
      (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum (PresentedChart i J))) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away d) d
  have hc : (spec (A := PresentedChart i J) p.toRingHom) (default : affine F) ∈
      (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum (PresentedChart i J))) ↔
      IsUnit (p d) := by
    rw [isUnit_iff_ne_zero]
    rfl
  change (D).cutPatch i ((spec (A := PresentedChart i J) p.toRingHom) (default : affine F)) ∈
      Set.range (principalSupportMap J i g) ↔ _
  rw [← hc,← hr]
  constructor
  · rintro ⟨a,ha⟩
    let : IsOpenImmersion ((D).cutPatch i) := (D).cutPatch_open i
    exact ⟨a,((D).cutPatch i).isOpenEmbedding.injective ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,congrArg ((D).cutPatch i) ha⟩

private theorem exists_cutRealize_of_range {F : Type} [Field F] [Algebra K F]
    (a : FieldPointDimension.Points (D).cutBase F) (i : Index m e n)
    (h : a.val (default : affine F) ∈ Set.range ((D).cutPatch i)) :
    ∃ p : PresentedChart i J →ₐ[K] F, (D).cutRealize i p = a := by
  obtain ⟨g,hg⟩ := (D).cutPresentation.factor_in i a h
  let : Algebra K ((D).cutPresentation.ring i) := (D).cutPresentation.chartAlgebra i
  let p : (D).A i →ₐ[K] F := ⟨g.toRingHom,fun r => g.commutes r⟩
  exact ⟨p,Subtype.ext (congrArg Subtype.val hg)⟩

/-- Every normalized chart tests membership in the global principal support
open by its own determinant. The result is independent of the chosen chart. -/
theorem principalSupportOpen_mem_iff {F : Type} [Field F] [Algebra K F]
    (i : Index m e n) (p : PresentedChart i J →ₐ[K] F) (g : Pol K m) :
    ((D).cutRealize i p).val (default : affine F) ∈ principalSupportOpen J g ↔
      IsUnit (p (principalSupportDet i J g)) := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (TopologicalSpace.Opens.mem_iSup.mp h)
    obtain ⟨u,hu⟩ := (show _ ∈ Set.range (principalSupportMap J j g) from hj)
    obtain ⟨q,hq⟩ := exists_cutRealize_of_range J ((D).cutRealize i p) j
      ⟨principalSupportInclusion j J g u,hu⟩
    have hqj := (principalSupport_chart_mem_iff J j q g).mp (hq.symm ▸ hj)
    have he := principalSupportDet_eq_of_presentedRealize_eq J
      (congrArg Subtype.val hq) g
    exact he ▸ hqj
  · intro h
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,(principalSupport_chart_mem_iff J i p g).mpr h⟩

end HilbertQuarter.QuotScheme
