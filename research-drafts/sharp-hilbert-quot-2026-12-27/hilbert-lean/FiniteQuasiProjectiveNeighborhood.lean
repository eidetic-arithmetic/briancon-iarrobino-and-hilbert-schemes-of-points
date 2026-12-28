import FiniteProjNeighborhood
import FiniteAffineNeighborhood
import AffineTest

/-! # An affine open containing the entire finite support -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter
open AffineTest

private theorem affine_open_inside_open {Y : Scheme} [IsAffine Y] {I : Type*} [Fintype I]
    (U : Y.Opens) (x : I → Y) (hU : ∀ i, x i ∈ U) :
    ∃ (T : Scheme) (_ : IsAffine T) (a : T ⟶ Y) (_ : IsOpenImmersion a),
      Set.range a ⊆ U ∧ ∀ i, x i ∈ Set.range a := by
  let E := Y.isoSpec
  let v (i : I) := E.hom (x i)
  let W := E.inv ⁻¹ᵁ U
  have hx (i : I) : E.inv (v i) = x i := by
    change (E.hom ≫ E.inv) (x i) = _
    rw [E.hom_inv_id]
    rfl
  have hv (i : I) : v i ∈ W := by
    change E.inv (v i) ∈ U
    rw [hx]
    exact hU i
  obtain ⟨g,hg,hv'⟩ := exists_basicOpen_containing_finite W v hv
  let a := inclusion g ≫ E.inv
  have hr : Set.range (inclusion g) =
      ((PrimeSpectrum.basicOpen g : TopologicalSpace.Opens (PrimeSpectrum (global Y))) : Set (PrimeSpectrum (global Y))) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  refine ⟨basic g,inferInstance,a,inferInstance,?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    change E.inv (inclusion g y) ∈ U
    change inclusion g y ∈ W
    apply hg
    exact (Set.ext_iff.mp hr (inclusion g y)).mp ⟨y,rfl⟩
  · intro i
    have h : v i ∈ Set.range (inclusion g) := hr.symm ▸ hv' i
    obtain ⟨y,hy⟩ := h
    refine ⟨y,?_⟩
    change E.inv (inclusion g y) = _
    rw [hy,hx]

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]


/-- A finite set in a locally closed subscheme immersed in a projective
spectrum lies in one affine open. The infinite coefficient field lies
in degree zero. -/
theorem immersion_proj_finite_points_affine {X : Scheme} (f : X ⟶ Proj 𝒜) [IsImmersion f]
    {I : Type} [Fintype I] (x : I → X) (hK : ∀ c : K, algebraMap K A c ∈ 𝒜 0) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  obtain ⟨U,hU,hx⟩ := proj_finite_points_affine 𝒜 (fun i => f (x i)) hK
  let : IsAffine U := hU
  let y (i : I) : U := ⟨f (x i),hx i⟩
  let V := U.ι ⁻¹ᵁ f.coborderRange
  have hy (i : I) : y i ∈ V := by
    change f (x i) ∈ f.coborderRange
    exact subset_coborder ⟨x i,rfl⟩
  obtain ⟨T,_,j,_,hj,hyj⟩ := affine_open_inside_open V y hy
  let a := j ≫ U.ι
  have h' : Set.range a ⊆ Set.range f.coborderRange.ι := by
    change Set.range a ⊆ f.coborderRange.ι.opensRange
    rw [Scheme.Opens.opensRange_ι]
    rintro _ ⟨z,rfl⟩
    exact hj ⟨z,rfl⟩
  let b := IsOpenImmersion.lift f.coborderRange.ι a h'
  have hb : b ≫ f.coborderRange.ι = a := IsOpenImmersion.lift_fac _ _ h'
  let : IsOpenImmersion (b ≫ f.coborderRange.ι) := hb ▸ inferInstanceAs (IsOpenImmersion a)
  let : IsOpenImmersion b := IsOpenImmersion.of_comp _ f.coborderRange.ι
  let g := f.liftCoborder
  let P := pullback g b
  let p : P ⟶ X := pullback.fst g b
  let : IsAffine P := isAffine_of_isAffineHom (pullback.snd g b)
  have hp (i : I) : x i ∈ Set.range p := by
    have hgb : g (x i) ∈ Set.range b := by
      obtain ⟨z,hz⟩ := hyj i
      refine ⟨z,?_⟩
      apply f.coborderRange.ι.isOpenEmbedding.injective
      change (b ≫ f.coborderRange.ι) z = (g ≫ f.coborderRange.ι) (x i)
      rw [hb]
      change U.ι (j z) = (f.liftCoborder ≫ f.coborderRange.ι) (x i)
      rw [hz,Scheme.Hom.liftCoborder_ι]
      rfl
    have hh : g (x i) ∈ Set.range (p ≫ g) := by
      rw [IsOpenImmersion.range_pullback_to_base_of_right b g]
      exact ⟨⟨x i,rfl⟩,hgb⟩
    obtain ⟨w,hw⟩ := hh
    exact ⟨w,g.isClosedEmbedding.injective hw⟩
  exact ⟨p.opensRange,isAffineOpen_opensRange p,hp⟩

end HilbertQuarter
