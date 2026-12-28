import FiniteQuasiProjectiveNeighborhood
import AffineTest
import PolyModule
import SmoothBundleTrivialization
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Localization.BaseChange

/-! # Smooth polynomial models of finite-support affine neighborhoods -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace HilbertQuarter
open AffineTest PolyModule Module

universe u

/-- The coefficient map on the sections of a scheme over an affine base. -/
@[instance_reducible] def affineBaseAlgebra {K : Type u} [CommRing K] {Y : Scheme.{u}} (f : Y ⟶ affine K) :
    Algebra K (global Y) := (hom K Y f).toAlgebra

private theorem affineBase_spectrum {K : Type u} [CommRing K] {Y : Scheme.{u}}
    (f : Y ⟶ affine K) :
    letI := affineBaseAlgebra f
    Y.toSpecΓ ≫ Spec.algebraMap K (global Y) = f := by
  let := affineBaseAlgebra f
  change Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (hom K Y f)) = f
  exact (hom K Y).symm_apply_apply f

attribute [local instance] ChartRing.varType

private theorem exists_polynomial_quotient {K S : Type u} [Field K] [CommRing S]
    [Algebra K S] [Algebra.FinitePresentation K S] :
    ∃ (a : ℕ) (J : Ideal (Pol K a)), J.FG ∧ Nonempty ((Pol K a ⧸ J) ≃ₐ[K] S) := by
  obtain ⟨a,f,hf,_⟩ := Algebra.FinitePresentation.out (R := K) (A := S)
  let σ : Monomial.Var a ≃ Fin (a+1) := Fintype.equivFinOfCardEq (ChartRing.var_card a)
  let j : Fin a → Monomial.Var a := fun v => σ.symm v.castSucc
  let w (v : Monomial.Var a) := if h : (σ v).val < a then f (MvPolynomial.X ⟨(σ v).val,h⟩) else 0
  let g : Pol K a →ₐ[K] S := MvPolynomial.aeval w
  have he : g.comp (MvPolynomial.rename j) = f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [g,w,j]
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨v,rfl⟩ := hf y
    exact ⟨MvPolynomial.rename j v, DFunLike.congr_fun he v⟩
  exact ⟨a,RingHom.ker g.toRingHom,Ideal.fg_of_isNoetherianRing _,
    ⟨Ideal.quotientKerAlgEquivOfSurjective hg⟩⟩

/-- A smooth affine scheme over a field admits a finite polynomial
presentation that identifies its actual structural map. -/
theorem smooth_affine_polynomial_model {K : Type u} [Field K] {Y : Scheme.{u}}
    [IsAffine Y] (f : Y ⟶ affine K) {r : ℕ} [SmoothOfRelativeDimension r f] :
    ∃ (a : ℕ) (J : Ideal (Pol K a)) (_ : J.FG) (E : affine (Pol K a ⧸ J) ≅ Y),
      E.hom ≫ f = Spec.algebraMap K (Pol K a ⧸ J) ∧
      SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J)) := by
  let S := global Y
  let := affineBaseAlgebra f
  let E₀ := Y.isoSpec
  have hf : E₀.hom ≫ Spec.algebraMap K S = f := affineBase_spectrum f
  have h₀ : E₀.inv ≫ f = Spec.algebraMap K S := by
    rw [← hf,← Category.assoc,E₀.inv_hom_id,Category.id_comp]
  let : SmoothOfRelativeDimension 0 E₀.inv := inferInstance
  let : SmoothOfRelativeDimension r (E₀.inv ≫ f) :=
    by simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0+r) (E₀.inv ≫ f))
  let : SmoothOfRelativeDimension r (Spec.algebraMap K S) := h₀ ▸ inferInstance
  let : Smooth (Spec.algebraMap K S) := SmoothOfRelativeDimension.smooth r _
  have hfp : RingHom.FinitePresentation (algebraMap K S) :=
    (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom (algebraMap K S))).mp inferInstance
  let : Algebra.FinitePresentation K S := RingHom.finitePresentation_algebraMap.mp hfp
  obtain ⟨a,J,hJ,⟨e⟩⟩ := exists_polynomial_quotient (K := K) (S := S)
  let E₁ : affine (Pol K a ⧸ J) ≅ affine S := Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  have he : E₁.hom ≫ Spec.algebraMap K S = Spec.algebraMap K (Pol K a ⧸ J) := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K S)) = _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext e.symm.commutes)
  let E := E₁ ≪≫ E₀.symm
  have hE : E.hom ≫ f = Spec.algebraMap K (Pol K a ⧸ J) := by
    change (E₁.hom ≫ E₀.inv) ≫ f = _
    rw [Category.assoc,h₀,he]
  let : SmoothOfRelativeDimension 0 E.hom := inferInstance
  have hs : SmoothOfRelativeDimension r (E.hom ≫ f) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0+r) (E.hom ≫ f))
  exact ⟨a,J,hJ,E,hE,hE ▸ hs⟩

/-- On a smooth scheme, any affine open is a smooth finite polynomial model
over the given base. The chart map is its actual open immersion. -/
theorem smooth_open_polynomial_model {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ affine K) {r : ℕ} [SmoothOfRelativeDimension r p]
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (a : ℕ) (J : Ideal (Pol K a)) (_ : J.FG) (E : affine (Pol K a ⧸ J) ≅ U),
      (E.hom ≫ U.ι) ≫ p = Spec.algebraMap K (Pol K a ⧸ J) ∧
      SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J)) := by
  let : IsAffine U := hU
  let : SmoothOfRelativeDimension r (U.ι ≫ p) :=
    by simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0+r) (U.ι ≫ p))
  obtain ⟨a,J,hJ,E,he,hs⟩ := smooth_affine_polynomial_model (r := r) (U.ι ≫ p)
  exact ⟨a,J,hJ,E,by rw [Category.assoc,he],hs⟩

/-- A finite support of a smooth scheme immersed in a projective spectrum
is contained in one actual smooth affine polynomial model. -/
theorem smooth_projective_finite_support_model
    {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme} (f : X ⟶ Proj 𝒜) [IsImmersion f]
    (p : X ⟶ affine K) {r : ℕ} [SmoothOfRelativeDimension r p]
    {I : Type} [Fintype I] (x : I → X) (hK : ∀ c : K, algebraMap K A c ∈ 𝒜 0) :
    ∃ (a : ℕ) (J : Ideal (Pol K a)) (_ : J.FG)
      (i : affine (Pol K a ⧸ J) ⟶ X) (_ : IsOpenImmersion i),
      (∀ t, x t ∈ Set.range i) ∧ i ≫ p = Spec.algebraMap K (Pol K a ⧸ J) ∧
      SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J)) := by
  obtain ⟨U,hU,hx⟩ := immersion_proj_finite_points_affine 𝒜 f x hK
  obtain ⟨a,J,hJ,E,he,hs⟩ := smooth_open_polynomial_model (r := r) p U hU
  refine ⟨a,J,hJ,E.hom ≫ U.ι,inferInstance,?_,he,hs⟩
  intro t
  let y : U := ⟨x t,hx t⟩
  exact ⟨E.inv y,by
    change (E.inv ≫ E.hom ≫ U.ι) y = x t
    rw [← Category.assoc,E.inv_hom_id,Category.id_comp]
    rfl⟩

/-- A finite projective rank-e bundle on an affine chart over an infinite
field is free on one principal open containing the specified finite support.
The frame is obtained by localizing sections of the original module. -/
theorem affine_principal_frame_at_support {K S M I : Type u}
    [Field K] [Infinite K] [CommRing S] [Algebra K S] [AddCommGroup M] [Module S M]
    [Module.Finite S M] [Module.Projective S M] [Fintype I] [Nonempty I]
    (x : I → PrimeSpectrum S) (e : ℕ)
    (rank : ∀ t, Module.finrank (x t).asIdeal.ResidueField
      ((x t).asIdeal.ResidueField ⊗[S] M) = e) :
    ∃ (g : S) (w : Fin e → M) (b : Basis (Fin e) (Localization.Away g)
      (Localization.Away g ⊗[S] M)),
      (∀ t, x t ∈ Set.range (inclusion g)) ∧
      ∀ t, b t = (1 : Localization.Away g) ⊗ₜ[S] w t := by
  let F (t : I) := (x t).asIdeal.ResidueField
  let : Module K M := Module.compHom M (algebraMap K S)
  let : IsScalarTower K S M := IsScalarTower.of_compHom K S M
  obtain ⟨w,g,hg,b,hb⟩ := SmoothJets.exists_principal_bundle_frame (S := S) (M := M) K F e rank
  refine ⟨g,w,b,?_,hb⟩
  intro t
  change x t ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away g)))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
  exact fun h => hg t (Ideal.algebraMap_residueField_eq_zero.mpr h)

/-- On a smooth affine chart, a finite projective bundle has an actual
smooth affine polynomial model with one free frame around the whole finite
support. Its immersion into the ambient scheme lies over the given base. -/
theorem smooth_affine_bundle_model_at_support {K S M I : Type u}
    [Field K] [Infinite K] [CommRing S] [Algebra K S] [AddCommGroup M] [Module S M]
    [Module.Finite S M] [Module.Projective S M] [Fintype I] [Nonempty I]
    {X : Scheme.{u}} (p : X ⟶ affine K) {r : ℕ} [SmoothOfRelativeDimension r p]
    (i : affine S ⟶ X) [IsOpenImmersion i]
    (x : I → PrimeSpectrum S) (e : ℕ)
    (rank : ∀ t, Module.finrank (x t).asIdeal.ResidueField
      ((x t).asIdeal.ResidueField ⊗[S] M) = e) :
    ∃ (g : S) (w : Fin e → M) (b : Basis (Fin e) (Localization.Away g)
      (Localization.Away g ⊗[S] M)),
      (∀ t, b t = (1 : Localization.Away g) ⊗ₜ[S] w t) ∧
      ∃ (a : ℕ) (J : Ideal (Pol K a)) (_ : J.FG)
        (E : affine (Pol K a ⧸ J) ≅ basic g),
        (∀ t, i (x t) ∈ Set.range ((E.hom ≫ inclusion g) ≫ i)) ∧
        ((E.hom ≫ inclusion g) ≫ i) ≫ p = Spec.algebraMap K (Pol K a ⧸ J) ∧
        SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J)) := by
  obtain ⟨g,w,b,hx,hb⟩ := affine_principal_frame_at_support (K := K) x e rank
  let j := inclusion g ≫ i
  let : SmoothOfRelativeDimension r (j ≫ p) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0+r) (j ≫ p))
  obtain ⟨a,J,hJ,E,hE,hs⟩ := smooth_affine_polynomial_model (r := r) (j ≫ p)
  refine ⟨g,w,b,hb,a,J,hJ,E,?_,?_,hs⟩
  · intro t
    obtain ⟨z,hz⟩ := hx t
    exact ⟨E.inv z,by
      change (E.inv ≫ (E.hom ≫ inclusion g) ≫ i) z = i (x t)
      rw [Category.assoc,E.inv_hom_id_assoc]
      exact congrArg i hz⟩
  · simpa only [Category.assoc,j] using hE

section SheafFrame

open TopologicalSpace

private def sectionsOnPrincipal {S : Type u} [CommRing S]
    (N : (affine S).Modules) [N.IsQuasicoherent] (g : S) :
    Localization.Away g ⊗[S] (moduleSpecΓFunctor.obj N) ≃ₗ[Localization.Away g]
      moduleSpecΓFunctor.obj (N.restrict (inclusion g)) := by
  let A := Localization.Away g
  let k := CommRingCat.ofHom (algebraMap S A)
  let i := Spec.map k
  let U : (affine S).Opens := PrimeSpectrum.basicOpen g
  let P := moduleSpecΓFunctor.obj (N.restrict i)
  let Q := (modulesSpecToSheaf.obj N).obj.obj (op U)
  let : Module S P := Module.compHom P (algebraMap S A)
  let : IsScalarTower S A P := IsScalarTower.of_compHom S A P
  have hOpen : i ''ᵁ ⊤ = U := by
    rw [i.image_top_eq_opensRange]
    apply SetLike.coe_injective
    exact PrimeSpectrum.localization_away_comap_range A g
  let iso := N.restrictAppIso i ⊤ ≪≫ N.presheaf.mapIso (eqToIso hOpen.symm).op
  let E : P ≃ₗ[S] Q := {
    toFun := iso.hom
    invFun := iso.inv
    left_inv := Iso.hom_inv_id_apply iso
    right_inv := Iso.inv_hom_id_apply iso
    map_add' := map_add iso.hom.hom
    map_smul' := fun r z => by
      change N.presheaf.map (eqToHom hOpen.symm).op
        ((N.restrictAppIso (Spec.map k) ⊤).hom (k r • z)) = _
      refine (congrArg (N.presheaf.map (eqToHom hOpen.symm).op)
        (N.restrictAppIso_smul_Spec k r z)).trans ?_
      exact N.map_smul_Spec (eqToHom hOpen.symm).op r _ }
  let f₀ := ((modulesSpecToSheaf.obj N).obj.map U.leTop.op).hom
  let f : moduleSpecΓFunctor.obj N →ₗ[S] P := E.symm.toLinearMap.comp f₀
  let : IsLocalizedModule (Submonoid.powers g) f₀ :=
    (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance g
  let : IsLocalizedModule (Submonoid.powers g) f :=
    IsLocalizedModule.of_linearEquiv (Submonoid.powers g) f₀ E.symm
  exact (IsLocalizedModule.isBaseChange (Submonoid.powers g) A f).equiv

/-- A frame of the finite projective module of global sections gives an
actual sheaf trivialization on one principal open containing the support. -/
theorem affine_principal_sheaf_frame {K S I : Type} [Field K] [Infinite K]
    [CommRing S] [Algebra K S] [Fintype I] [Nonempty I] (N : (affine S).Modules)
    [N.IsQuasicoherent] [Module.Finite S (moduleSpecΓFunctor.obj N)]
    [Module.Projective S (moduleSpecΓFunctor.obj N)]
    (x : I → PrimeSpectrum S) (e : ℕ)
    (rank : ∀ t, Module.finrank (x t).asIdeal.ResidueField
      ((x t).asIdeal.ResidueField ⊗[S] (moduleSpecΓFunctor.obj N)) = e) :
    ∃ g : S, (∀ t, x t ∈ Set.range (inclusion g)) ∧
      Nonempty (N.restrict (inclusion g) ≅ SheafOfModules.free (Fin e)) := by
  obtain ⟨g,_,b,hx,_⟩ := affine_principal_frame_at_support (K := K) x e rank
  let A := Localization.Away g
  let P := N.restrict (inclusion g)
  let B := (b.map (sectionsOnPrincipal N g)).repr
  let E : moduleSpecΓFunctor.obj P ≅ ModuleCat.of A (Fin e →₀ A) := B.toModuleIso
  exact ⟨g,hx,⟨(asIso P.fromTildeΓ).symm ≪≫ (tilde.functor _).mapIso E ≪≫ tildeFinsupp _⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent bundle with finite projective rank-e modules of
sections on affine opens admits one actual free polynomial model at any
nonempty finite support in a smooth quasi-projective scheme. -/
theorem smooth_projective_finite_support_sheaf_model
    {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme} (f : X ⟶ Proj 𝒜) [IsImmersion f]
    (p : X ⟶ affine K) {r : ℕ} [SmoothOfRelativeDimension r p]
    (N : X.Modules) [N.IsQuasicoherent] (e : ℕ)
    (hN : ∀ (a : ℕ) (J : Ideal (Pol K a)) (i : affine (Pol K a ⧸ J) ⟶ X)
      [IsOpenImmersion i], let M := moduleSpecΓFunctor.obj (N.restrict i)
      Module.Finite (Pol K a ⧸ J) M ∧ Module.Projective (Pol K a ⧸ J) M ∧
        ∀ y : PrimeSpectrum (Pol K a ⧸ J), Module.finrank y.asIdeal.ResidueField
          (y.asIdeal.ResidueField ⊗[Pol K a ⧸ J] M) = e)
    {I : Type} [Fintype I] [Nonempty I] (x : I → X)
    (hK : ∀ c : K, algebraMap K A c ∈ 𝒜 0) :
    ∃ (a : ℕ) (J : Ideal (Pol K a)) (_ : J.FG) (_ : Nontrivial (Pol K a ⧸ J))
      (i : affine (Pol K a ⧸ J) ⟶ X) (_ : IsOpenImmersion i),
      (∀ t, x t ∈ Set.range i) ∧ i ≫ p = Spec.algebraMap K (Pol K a ⧸ J) ∧
      SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J)) ∧
      Nonempty (N.restrict i ≅ SheafOfModules.free (Fin e)) := by
  obtain ⟨a,J,_,i,hi,hx,_,_⟩ := smooth_projective_finite_support_model 𝒜 f p (r := r) x hK
  let := hi
  choose y hy using hx
  let z (t : I) : PrimeSpectrum (Pol K a ⧸ J) := y t
  obtain ⟨hfin,hproj,hRank⟩ := hN a J i
  let := hfin
  let := hproj
  obtain ⟨g,hg,⟨free⟩⟩ := affine_principal_sheaf_frame (K := K) (N.restrict i) z e
    (fun t => hRank (z t))
  let j := inclusion g ≫ i
  let : SmoothOfRelativeDimension r (j ≫ p) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0+r) (j ≫ p))
  obtain ⟨b,Q,hQ,E,hE,hSq⟩ := smooth_affine_polynomial_model (r := r) (j ≫ p)
  let l := E.hom ≫ j
  let F : SheafOfModules (basic g).ringCatSheaf ⥤
      SheafOfModules (affine (Pol K b ⧸ Q)).ringCatSheaf :=
    Scheme.Modules.restrictFunctor E.hom
  let : Limits.PreservesColimitsOfShape (Discrete (Fin e)) F :=
    inferInstanceAs (Limits.PreservesColimitsOfShape (Discrete (Fin e))
      (Scheme.Modules.restrictFunctor E.hom))
  have hl : N.restrict l ≅ SheafOfModules.free (Fin e) :=
    (Scheme.Modules.restrictFunctorComp E.hom j).app N ≪≫
      F.mapIso ((Scheme.Modules.restrictFunctorComp (inclusion g) i).app N ≪≫ free) ≪≫
      (SheafOfModules.mapFreeIso F (Fin e) (Scheme.Modules.restrictUnitIso E.hom).symm).symm
  have hnontriv : Nontrivial (Pol K b ⧸ Q) := by
    obtain ⟨v,_⟩ := hg (Classical.arbitrary I)
    let u : PrimeSpectrum (Pol K b ⧸ Q) := E.inv v
    exact RingHom.domain_nontrivial (algebraMap _ u.asIdeal.ResidueField)
  refine ⟨b,Q,hQ,hnontriv,l,inferInstance,?_,?_,hSq,⟨hl⟩⟩
  · intro t
    obtain ⟨v,hv⟩ := hg t
    exact ⟨E.inv v,by
      change (E.inv ≫ E.hom ≫ inclusion g ≫ i) v = x t
      rw [E.inv_hom_id_assoc]
      exact (congrArg i hv).trans (hy t)⟩
  · simpa only [l, Category.assoc] using hE

end SheafFrame

end HilbertQuarter
