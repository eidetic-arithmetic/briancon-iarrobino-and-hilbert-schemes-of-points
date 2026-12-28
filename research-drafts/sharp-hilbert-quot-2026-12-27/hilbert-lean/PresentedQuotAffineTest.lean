import PresentedQuotBasisNeighborhood
import QuotSupportGluing
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Gluing normalized Quot charts over an affine test scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical TensorProduct

namespace HilbertQuarter.QuotScheme

open AffineTest ChartPoints Overlap PolyModule

section CoefficientExtension

variable {A B V : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup V] [Module A V] {m e : ℕ}
    (ρ : Pol A m →ₐ[A] Module.End A V) (v : Fin e → V)

private def freeBaseChange : B ⊗[A] Free A m e ≃ₗ[B] Free B m e :=
  (TensorProduct.piRight A B B (fun _ : Fin e => Pol A m)).trans
    (LinearEquiv.piCongrRight fun _ => (MvPolynomial.algebraTensorAlgEquiv A B).toLinearEquiv)

private theorem freeBaseChange_tmul (b : B) (u : Free A m e) :
    freeBaseChange (b ⊗ₜ[A] u) = b • Change.coeff (algebraMap A B) u := by
  funext j
  simp [freeBaseChange, Change.coeff, MvPolynomial.algebraTensorAlgEquiv_tmul]

/-- The marked polynomial kernel extends by its coefficient span, also
for coefficient maps that are not flat. -/
theorem quotientActionKernel_baseChange (hs : Function.Surjective (QuotPrincipal.read ρ v)) :
    QuotPrincipal.actionKernel (quotientActionBaseChange ρ B) (fun j => (1 : B) ⊗ₜ[A] v j) =
      Change.extend (algebraMap A B) (QuotPrincipal.actionKernel ρ v) := by
  let q := QuotPrincipal.read ρ v
  let qB := QuotPrincipal.read (quotientActionBaseChange ρ B) (fun j => (1 : B) ⊗ₜ[A] v j)
  let F : B ⊗[A] Free A m e ≃ₗ[B] Free B m e := freeBaseChange
  have hh : qB.comp F.toLinearMap = q.baseChange B := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b u
    change qB (freeBaseChange (b ⊗ₜ[A] u)) = _
    rw [freeBaseChange_tmul, map_smul]
    change b • QuotPrincipal.read (quotientActionBaseChange ρ B)
      (fun j => (1 : B) ⊗ₜ[A] v j) (Change.coeff (algebraMap A B) u) = _
    rw [readBaseChange_coeff, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      LinearMap.baseChange_tmul]
  have he : Function.Exact (q.ker.subtype.baseChange B) (q.baseChange B) :=
    lTensor_exact B q.exact_subtype_ker_map hs
  let W := Change.extend (algebraMap A B) (QuotPrincipal.actionKernel ρ v)
  have hspan : q.ker.baseChange B ≤ (W.restrictScalars B).comap F.toLinearMap := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    change freeBaseChange ((1 : B) ⊗ₜ[A] u) ∈ W
    rw [freeBaseChange_tmul,one_smul]
    exact Submodule.subset_span ⟨u,hu,rfl⟩
  apply le_antisymm
  · intro u hu
    change qB u = 0 at hu
    have h0 : q.baseChange B (F.symm u) = 0 := by
      rw [← hh]
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hu
    have hm : F.symm u ∈ q.ker.baseChange B := (he _).mp h0
    have hk := hspan hm
    change F (F.symm u) ∈ W at hk
    simpa only [LinearEquiv.apply_symm_apply] using hk
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change QuotPrincipal.read (quotientActionBaseChange ρ B) (fun j => (1 : B) ⊗ₜ[A] v j)
      (Change.coeff (algebraMap A B) u) = 0
    rw [readBaseChange_coeff, show QuotPrincipal.read ρ v u = 0 from hu, TensorProduct.tmul_zero]

end CoefficientExtension

section Agreement

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {m e : ℕ}

theorem changeExtend_comp (f : A →+* B) (g : B →+* C)
    (N : Kernel A m e) : Change.extend g (Change.extend f N) = Change.extend (g.comp f) N := by
  let r : N → Free A m e := Subtype.val
  have hr : Set.range r = (N : Set (Free A m e)) := Subtype.range_coe
  have h : Change.extend f N = Submodule.span (Pol B m) (Set.range (fun u : N => Change.coeff f (r u))) := by
    rw [Change.extend, ← hr, ← Set.range_comp]
    rfl
  rw [h, Change.extend_span, Change.extend, ← hr, ← Set.range_comp]
  apply congrArg (Submodule.span (Pol C m))
  apply congrArg Set.range
  funext u k
  change MvPolynomial.map g (MvPolynomial.map f (r u k)) = MvPolynomial.map (g.comp f) (r u k)
  exact MvPolynomial.map_map _ _ _

variable {K : Type} [Field K] [Algebra K A] [Algebra K B] {n : ℕ}
  (J : Ideal (Pol K m)) (i : Index m e n)

theorem presentedKernel_comp (p : PresentedChart i J →ₐ[K] A) (f : A →ₐ[K] B) :
    presentedPolynomialKernel i J (f.comp p) =
      Change.extend f.toRingHom (presentedPolynomialKernel i J p) :=
  Change.natural i.L i.h false f (presentedUnderlying i J p)

end Agreement

section AffineTest

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module A V]
    {m e n : ℕ} (J : Ideal (Pol K m))

private theorem spec_comp {A₁ A₂ A₃ : Type} [CommRing A₁] [CommRing A₂] [CommRing A₃]
    (f : A₁ →+* A₂) (g : A₂ →+* A₃) :
    spec (g.comp f) = spec g ≫ spec f := by
  unfold spec
  rw [← Spec.map_comp]
  rfl

/-- Realize a normalized chart over an arbitrary test algebra. -/
def presentedChartMap (i : Index m e n) (p : PresentedChart i J →ₐ[K] A) :
    affine A ⟶ (presentedConditions (e := e) (n := n) J).cutScheme :=
  spec p.toRingHom ≫ (presentedConditions J).cutPatch i

theorem presentedChartMap_base (i : Index m e n) (p : PresentedChart i J →ₐ[K] A) :
    presentedChartMap J i p ≫ (presentedConditions J).cutBase = spec (algebraMap K A) := by
  rw [presentedChartMap,Category.assoc,ClosedConditions.cutPatch_base,← spec_comp]
  exact congrArg spec (RingHom.ext fun x => p.commutes x)

theorem presentedChartMap_eq (i j : Index m e n) (p : PresentedChart i J →ₐ[K] A)
    (q : PresentedChart j J →ₐ[K] A) :
    presentedChartMap J i p = presentedChartMap J j q ↔
      presentedPolynomialKernel i J p = presentedPolynomialKernel j J q := by
  let D := presentedConditions (e := e) (n := n) J
  have hp : spec p.toRingHom ≫ D.includeCut i = spec (presentedUnderlying i J p).toRingHom := by
    rw [ClosedConditions.includeCut,← spec_comp]
    rfl
  have hq : spec q.toRingHom ≫ D.includeCut j = spec (presentedUnderlying j J q).toRingHom := by
    rw [ClosedConditions.includeCut,← spec_comp]
    rfl
  rw [presentedChartMap,presentedChartMap,D.cut_equal_iff i j,hp,hq]
  rw [← QuotScheme.equal_iff]
  exact realize_eq K false i j _ _

variable (ρ : Pol A m →ₐ[A] Module.End A V) (v : Fin e → V)

set_option maxHeartbeats 800000 in
/-- A marked finite projective quotient of a presented affine algebra gives
an actual map from the affine test scheme to the presented Quot scheme.
On each principal test patch the map has the prescribed polynomial kernel. -/
theorem exists_presentedAffineTestMap [Module.Finite A V] [Module.Projective A V]
    (hJ : ∀ r ∈ J, ρ (MvPolynomial.map (algebraMap K A) r) = 0)
    (h : Function.Surjective (QuotPrincipal.read ρ v))
    (hrank : ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] V) = n) :
    ∃ q : affine A ⟶ (presentedConditions (e := e) (n := n) J).cutScheme,
      q ≫ (presentedConditions J).cutBase = spec (algebraMap K A) ∧
      ∀ p : PrimeSpectrum A, ∃ a ∉ p.asIdeal, ∃ i : Index m e n, Coverage.Short i.L n ∧
        ∃ f : PresentedChart i J →ₐ[K] Localization.Away a,
          inclusion a ≫ q = presentedChartMap J i f ∧
          presentedPolynomialKernel i J f =
            Change.extend (algebraMap A (Localization.Away a)) (QuotPrincipal.actionKernel ρ v) := by
  choose a ha i hi f hf using fun p : PrimeSpectrum A =>
    exists_presentedChart_principal (n := n) ρ v J hJ h hrank p
  let D := presentedConditions (e := e) (n := n) J
  let B (p : PrimeSpectrum A) := Localization.Away (a p)
  let U : (affine A).OpenCover.{0} := {
    I₀ := PrimeSpectrum A
    X p := affine (B p)
    f p := inclusion (a p)
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_,inferInstance⟩
      intro p
      refine ⟨p,?_⟩
      change p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (a p))))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (a p)) (a p)]
      exact ha p }
  let toQ (p : U.I₀) : U.X p ⟶ D.cutScheme := presentedChartMap J (i p) (f p)
  have hk (p : PrimeSpectrum A) :
      presentedPolynomialKernel (i p) J (f p) =
        Change.extend (algebraMap A (B p)) (QuotPrincipal.actionKernel ρ v) :=
    (hf p).trans (quotientActionKernel_baseChange (B := B p) ρ v h)
  have agree (L : CommRingCat.{0}) (p p' : U.I₀) (c : Spec L ⟶ U.X p) (c' : Spec L ⟶ U.X p')
      (hcc : c ≫ U.f p = c' ≫ U.f p') : c ≫ toQ p = c' ≫ toQ p' := by
    let r : B p →+* L := Spec.homEquivRingHom c
    let s : B p' →+* L := Spec.homEquivRingHom c'
    have hc : spec r = c := Spec.map_preimage c
    have hc' : spec s = c' := Spec.map_preimage c'
    rw [← hc, ← hc'] at hcc ⊢
    change spec r ≫ spec (algebraMap A (B p)) = spec s ≫ spec (algebraMap A (B p')) at hcc
    rw [← spec_comp,← spec_comp] at hcc
    have he : r.comp (algebraMap A (B p)) = s.comp (algebraMap A (B p')) :=
      Spec.homEquivRingHom.symm.injective hcc
    let R := r.comp (algebraMap A (B p))
    let : Algebra A L := R.toAlgebra
    let : Algebra K L := (R.comp (algebraMap K A)).toAlgebra
    let : IsScalarTower K A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let rA : B p →ₐ[A] L := ⟨r,fun _ => rfl⟩
    let sA : B p' →ₐ[A] L := ⟨s,fun x => DFunLike.congr_fun he.symm x⟩
    have hor : spec r ≫ toQ p =
        presentedChartMap J (i p) ((rA.restrictScalars K).comp (f p)) := by
      change spec r ≫ presentedChartMap J (i p) (f p) = _
      rw [presentedChartMap,presentedChartMap,← Category.assoc,← spec_comp]
      rfl
    have hos : spec s ≫ toQ p' =
        presentedChartMap J (i p') ((sA.restrictScalars K).comp (f p')) := by
      change spec s ≫ presentedChartMap J (i p') (f p') = _
      rw [presentedChartMap,presentedChartMap,← Category.assoc,← spec_comp]
      rfl
    rw [hor,hos,presentedChartMap_eq,presentedKernel_comp,presentedKernel_comp,hk,hk,
      changeExtend_comp,changeExtend_comp]
    exact congrArg (fun t => Change.extend t (QuotPrincipal.actionKernel ρ v)) he
  let q := HilbertQuarter.glueOnAffineTests U toQ agree
  have hq (p : U.I₀) : U.f p ≫ q = toQ p :=
    HilbertQuarter.comp_glueOnAffineTests U toQ agree p
  refine ⟨q,?_,?_⟩
  · apply U.hom_ext
    intro p
    rw [← Category.assoc,hq]
    change presentedChartMap J (i p) (f p) ≫ D.cutBase = inclusion (a p) ≫ spec (algebraMap K A)
    rw [presentedChartMap_base,inclusion,← spec_comp]
    rfl
  · exact fun p => ⟨a p,ha p,i p,hi p,f p,hq p,hk p⟩

end AffineTest
end HilbertQuarter.QuotScheme
