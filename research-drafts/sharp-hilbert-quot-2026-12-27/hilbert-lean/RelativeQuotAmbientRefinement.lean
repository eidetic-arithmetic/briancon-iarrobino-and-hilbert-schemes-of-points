import RelativeQuotAmbient
import QuotPrincipalKernelRefinement

/-! # Coordinate compatibility on smaller common principal opens -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r : ℕ} (A B : AmbientModel q r) {g g' : Pol K A.a} {h h' : Pol K B.a}

private theorem spec_ringHom_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) : spec (g.comp f) = spec g ≫ spec f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- Taking a product of the denominators gives the intersection in the
ambient scheme. -/
theorem AmbientModel.principal_mul (g h : Pol K A.a) :
    A.principal (g * h) = A.principal g ⊓ A.principal h := by
  rw [A.principal_eq, A.principal_eq, A.principal_eq]
  apply TopologicalSpace.Opens.ext
  let f : PrimeSpectrum (Pol K A.a ⧸ A.J) → X := A.map
  change f '' (PrimeSpectrum.basicOpen (A.denominator (g * h)) : Set _) =
    f '' (PrimeSpectrum.basicOpen (A.denominator g) : Set _) ∩
      f '' (PrimeSpectrum.basicOpen (A.denominator h) : Set _)
  rw [show A.denominator (g * h) = A.denominator g * A.denominator h from
    map_mul (Ideal.Quotient.mk A.J) g h, PrimeSpectrum.basicOpen_mul]
  exact (show Function.Injective f from A.map.isOpenEmbedding.injective).injOn.image_inter
    (Set.subset_univ _) (Set.subset_univ _)

/-- Two choices of common principal neighborhood admit their intersection
as a principal refinement in both presentations. -/
theorem AmbientModel.common_principal_mul
    (H : A.principal g = B.principal h) (H' : A.principal g' = B.principal h') :
    A.principal (g * g') = B.principal (h * h') := by
  rw [A.principal_mul, B.principal_mul, H, H']

theorem AmbientModel.basicOpen_le_of_principal_le (H : A.principal g' ≤ A.principal g) :
    PrimeSpectrum.basicOpen (A.denominator g') ≤ PrimeSpectrum.basicOpen (A.denominator g) := by
  rw [A.principal_eq, A.principal_eq] at H
  intro x hx
  obtain ⟨y, hy, he⟩ := H (show A.map x ∈ A.map ''ᵁ PrimeSpectrum.basicOpen (A.denominator g') from
    ⟨x, hx, rfl⟩)
  exact A.map.isOpenEmbedding.injective he ▸ hy

@[reassoc]
theorem AmbientModel.refine_spec_fac
    (H : PrimeSpectrum.basicOpen (A.denominator g') ≤ PrimeSpectrum.basicOpen (A.denominator g)) :
    spec (principalAmbientRefine A.J H).toRingHom ≫ A.principalMap g = A.principalMap g' := by
  rw [principalMap, principalMap, ← Category.assoc]
  congr 1
  unfold inclusion
  rw [← spec_ringHom_comp]
  exact congrArg spec (RingHom.ext (principalAmbientRefine_algebraMap A.J H))

/-- The coordinate-ring isomorphisms of actual common opens commute
with the induced restrictions. -/
theorem AmbientModel.principalAlgEquiv_refine
    (H : A.principal g = B.principal h) (H' : A.principal g' = B.principal h')
    (HA : PrimeSpectrum.basicOpen (A.denominator g') ≤ PrimeSpectrum.basicOpen (A.denominator g))
    (HB : PrimeSpectrum.basicOpen (B.denominator h') ≤ PrimeSpectrum.basicOpen (B.denominator h))
    (x : PrincipalAmbient A.J g) :
    principalAmbientRefine B.J HB (A.principalAlgEquiv B H x) =
      A.principalAlgEquiv B H' (principalAmbientRefine A.J HA x) := by
  let f := (principalAmbientRefine B.J HB).toRingHom.comp (A.principalAlgEquiv B H).toRingHom
  let l := (A.principalAlgEquiv B H').toRingHom.comp (principalAmbientRefine A.J HA).toRingHom
  have he : spec f = spec l := by
    change spec ((principalAmbientRefine B.J HB).toRingHom.comp (A.principalAlgEquiv B H).toRingHom) =
      spec ((A.principalAlgEquiv B H').toRingHom.comp (principalAmbientRefine A.J HA).toRingHom)
    rw [spec_ringHom_comp, spec_ringHom_comp]
    rw [principalAlgEquiv_spec, principalAlgEquiv_spec]
    apply (cancel_mono (A.principalMap g)).mp
    rw [Category.assoc, Category.assoc, principalIso_inv_fac, A.refine_spec_fac,
      B.refine_spec_fac, principalIso_inv_fac]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) x

end HilbertQuarter.QuotScheme
