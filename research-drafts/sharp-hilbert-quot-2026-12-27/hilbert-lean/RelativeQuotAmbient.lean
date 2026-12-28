import FiniteOverlapNeighborhood
import PresentedQuotPrincipal
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Framed affine charts and common principal ambient overlaps -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ affine K)

/-- An actual smooth affine polynomial model over the ambient base. -/
structure AmbientModel (r : ℕ) where
  a : ℕ
  J : Ideal (Pol K a)
  map : affine (Pol K a ⧸ J) ⟶ X
  isOpen : IsOpenImmersion map
  over : map ≫ q = Spec.algebraMap K (Pol K a ⧸ J)
  smooth : SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J))

namespace AmbientModel

variable {q} {r : ℕ} (A B : AmbientModel q r)
attribute [instance] isOpen

abbrev denominator (g : Pol K A.a) : Pol K A.a ⧸ A.J := Ideal.Quotient.mk _ g

def principalMap (g : Pol K A.a) : basic (A.denominator g) ⟶ X :=
  inclusion (A.denominator g) ≫ A.map

instance principalMap_open (g : Pol K A.a) : IsOpenImmersion (A.principalMap g) :=
  inferInstanceAs (IsOpenImmersion (inclusion (A.denominator g) ≫ A.map))

abbrev principal (g : Pol K A.a) : X.Opens := (A.principalMap g).opensRange

theorem principal_eq (g : Pol K A.a) :
    A.principal g = A.map ''ᵁ PrimeSpectrum.basicOpen (A.denominator g) := by
  ext x
  let h : basic (A.denominator g) → PrimeSpectrum (Pol K A.a ⧸ A.J) := inclusion (A.denominator g)
  let j : PrimeSpectrum (Pol K A.a ⧸ A.J) → X := A.map
  change x ∈ Set.range (j ∘ h) ↔ x ∈ j ''
    (PrimeSpectrum.basicOpen (A.denominator g) : Set (PrimeSpectrum (Pol K A.a ⧸ A.J)))
  have hr : Set.range h = (PrimeSpectrum.basicOpen (A.denominator g) :
    Set (PrimeSpectrum (Pol K A.a ⧸ A.J))) := PrimeSpectrum.localization_away_comap_range _ _
  rw [Set.range_comp,hr]

theorem exists_principal_of_section (f : Γ(X,A.map.opensRange)) :
    ∃ g : Pol K A.a, A.principal g = X.basicOpen f := by
  let i := A.map.isoOpensRange.hom
  let d := (Scheme.ΓSpecIso (CommRingCat.of (Pol K A.a ⧸ A.J))).hom
    (i.appTop (A.map.opensRange.topIso.inv f))
  obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective d
  refine ⟨g,?_⟩
  rw [A.principal_eq]
  have hd : (PrimeSpectrum.basicOpen (A.denominator g) : (affine (Pol K A.a ⧸ A.J)).Opens) =
    PrimeSpectrum.basicOpen d := congrArg PrimeSpectrum.basicOpen hg
  rw [hd]
  rw [← basicOpen_eq_of_affine]
  have he : (Scheme.ΓSpecIso (CommRingCat.of (Pol K A.a ⧸ A.J))).inv d =
      i.appTop (A.map.opensRange.topIso.inv f) := by
    change (((Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv) _) = _
    rw [Iso.hom_inv_id]
    rfl
  rw [he,← Scheme.Hom.preimage_basicOpen_top]
  let W := (A.map.opensRange : Scheme).basicOpen (A.map.opensRange.topIso.inv f)
  change A.map ''ᵁ (i ⁻¹ᵁ W) = _
  calc
    _ = (i ≫ A.map.opensRange.ι) ''ᵁ (i ⁻¹ᵁ W) := by
      apply TopologicalSpace.Opens.ext
      exact congrArg (fun g : _ ⟶ X => g '' (↑(i ⁻¹ᵁ W) : Set _))
        A.map.isoOpensRange_hom_ι.symm
    _ = A.map.opensRange.ι ''ᵁ W := by
      rw [Scheme.Hom.comp_image]
      congr 1
      let : IsIso i := inferInstanceAs (IsIso A.map.isoOpensRange.hom)
      exact TopologicalSpace.Opens.ext (@Set.image_preimage_eq _ _ i W.1 i.homeomorph.surjective)
    _ = X.basicOpen f := Scheme.Opens.ι_image_basicOpen_topIso_inv _ _


/-- A finite support in any two models lies in the same principal
neighborhood when expressed in either polynomial presentation. -/
theorem common_principal {I : Type} [Fintype I] (x : I → X)
    (hx : ∀ i, x i ∈ A.map.opensRange ⊓ B.map.opensRange) :
    ∃ g h, A.principal g = B.principal h ∧ ∀ i, x i ∈ A.principal g := by
  obtain ⟨f,k,hfk,hx'⟩ := exists_common_principal_finite
    (isAffineOpen_opensRange A.map) (isAffineOpen_opensRange B.map) x hx
  obtain ⟨g,hg⟩ := A.exists_principal_of_section f
  obtain ⟨h,hh⟩ := B.exists_principal_of_section k
  exact ⟨g,h,hg.trans (hfk.trans hh.symm),fun i => hg.symm ▸ hx' i⟩

def principalIso {g : Pol K A.a} {h : Pol K B.a} (H : A.principal g = B.principal h) :
    basic (A.denominator g) ≅ basic (B.denominator h) :=
  IsOpenImmersion.isoOfRangeEq (A.principalMap g) (B.principalMap h)
    (congrArg (fun U : X.Opens => (U : Set X)) H)

@[reassoc]
theorem principalMap_over (g : Pol K A.a) :
    A.principalMap g ≫ q = Spec.algebraMap K (Localization.Away (A.denominator g)) := by
  rw [principalMap,Category.assoc,A.over]
  unfold inclusion spec
  rw [← Spec.map_comp]
  rfl

@[reassoc]
theorem principalIso_hom_fac {g : Pol K A.a} {h : Pol K B.a}
    (H : A.principal g = B.principal h) :
    (A.principalIso B H).hom ≫ B.principalMap h = A.principalMap g :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

@[reassoc]
theorem principalIso_inv_fac {g : Pol K A.a} {h : Pol K B.a}
    (H : A.principal g = B.principal h) :
    (A.principalIso B H).inv ≫ A.principalMap g = B.principalMap h :=
  IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

private theorem spec_eq_injective {S T : Type} [CommRing S] [CommRing T]
    {f g : S →+* T} (h : spec f = spec g) : f = g := by
  have h' : CommRingCat.ofHom f = CommRingCat.ofHom g := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom h'

private theorem algHom_spec_eq {S T : Type} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    (f : {f : affine T ⟶ affine S // f ≫ Spec.algebraMap K S = Spec.algebraMap K T}) :
    spec ((Spec.homEquivAlgHom (R := K) f).toRingHom) = f.val :=
  Spec.map_preimage f.val

/-- The overlap of the two actual opens gives the corresponding
isomorphism of principal ambient algebras over the original field. -/
def principalAlgEquiv {g : Pol K A.a} {h : Pol K B.a} (H : A.principal g = B.principal h) :
    Localization.Away (A.denominator g) ≃ₐ[K] Localization.Away (B.denominator h) := by
  let F := A.principalIso B H
  let a := Spec.homEquivAlgHom (R := K)
    ⟨F.inv,by rw [← A.principalMap_over, ← Category.assoc, A.principalIso_inv_fac, B.principalMap_over]⟩
  let b := Spec.homEquivAlgHom (R := K)
    ⟨F.hom,by rw [← B.principalMap_over, ← Category.assoc, A.principalIso_hom_fac, A.principalMap_over]⟩
  have ha : spec a.toRingHom = F.inv := algHom_spec_eq _
  have hb : spec b.toRingHom = F.hom := algHom_spec_eq _
  refine AlgEquiv.ofAlgHom a b ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply spec_eq_injective
    change spec (a.toRingHom.comp b.toRingHom) = spec (RingHom.id _)
    rw [show spec (a.toRingHom.comp b.toRingHom) = spec a.toRingHom ≫ spec b.toRingHom from
      Spec.map_comp _ _, ha, hb, F.inv_hom_id]
    simp [AffineTest.spec]
  · apply AlgHom.toRingHom_injective
    apply spec_eq_injective
    change spec (b.toRingHom.comp a.toRingHom) = spec (RingHom.id _)
    rw [show spec (b.toRingHom.comp a.toRingHom) = spec b.toRingHom ≫ spec a.toRingHom from
      Spec.map_comp _ _, hb, ha, F.hom_inv_id]
    simp [AffineTest.spec]
theorem principalAlgEquiv_spec {g : Pol K A.a} {h : Pol K B.a}
    (H : A.principal g = B.principal h) :
    spec (A.principalAlgEquiv B H).toRingHom = (A.principalIso B H).inv :=
  algHom_spec_eq _

theorem principalAlgEquiv_trans (C : AmbientModel q r)
    {g : Pol K A.a} {h : Pol K B.a} {k : Pol K C.a}
    (H : A.principal g = B.principal h) (H' : B.principal h = C.principal k) :
    (A.principalAlgEquiv B H).trans (B.principalAlgEquiv C H') =
      A.principalAlgEquiv C (H.trans H') := by
  apply AlgEquiv.ext
  intro z
  refine DFunLike.congr_fun (spec_eq_injective
    (f := (B.principalAlgEquiv C H').toRingHom.comp (A.principalAlgEquiv B H).toRingHom)
    (g := (A.principalAlgEquiv C (H.trans H')).toRingHom) ?_) z
  rw [show spec ((B.principalAlgEquiv C H').toRingHom.comp (A.principalAlgEquiv B H).toRingHom) =
    spec (B.principalAlgEquiv C H').toRingHom ≫ spec (A.principalAlgEquiv B H).toRingHom
      from Spec.map_comp _ _, principalAlgEquiv_spec, principalAlgEquiv_spec, principalAlgEquiv_spec]
  apply (cancel_mono (A.principalMap g)).mp
  rw [Category.assoc, principalIso_inv_fac, principalIso_inv_fac, principalIso_inv_fac]
end AmbientModel
end HilbertQuarter.QuotScheme
