import PresentedQuotAffineTest
import PresentedQuotKernelDescent

/-! # Reconstructing a marked polynomial kernel from an affine test map -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace HilbertQuarter.QuotScheme

open AffineTest Overlap PolyModule

private theorem comp_spec {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    spec g ≫ spec f = spec (g.comp f) := by
  unfold spec
  rw [← Spec.map_comp]
  rfl

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
    (J : Ideal (Pol K m))

local notation "D" => presentedConditions (e := e) (n := n) J

private theorem exists_principalChart_at
    (q : affine A ⟶ (D).cutScheme) (hq : q ≫ (D).cutBase = spec (algebraMap K A))
    (x : PrimeSpectrum A) :
    ∃ a : A, x ∈ PrimeSpectrum.basicOpen a ∧
      ∃ (i : Index m e n) (f : PresentedChart i J →ₐ[K] Localization.Away a),
        inclusion a ≫ q = presentedChartMap J i f := by
  obtain ⟨i,y,hy⟩ := (D).cutAtlas.glue.ι_jointly_surjective (q x)
  let U := q ⁻¹ᵁ ((D).cutPatch i).opensRange
  have hx : x ∈ U := ⟨y,hy⟩
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩, hxa, ha⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  have hr : Set.range (inclusion a ≫ q) ⊆ Set.range ((D).cutPatch i) := by
    rintro _ ⟨w,rfl⟩
    have hw : inclusion a w ∈ PrimeSpectrum.basicOpen a := by
      have hmem : inclusion a w ∈ Set.range
          (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) :=
        ⟨w,rfl⟩
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a] at hmem
      exact hmem
    exact ha hw
  let z := IsOpenImmersion.lift ((D).cutPatch i) (inclusion a ≫ q) hr
  have hz : z ≫ (D).cutPatch i = inclusion a ≫ q := IsOpenImmersion.lift_fac _ _ _
  have hbase : z ≫ Spec.algebraMap K (PresentedChart i J) =
      Spec.algebraMap K (Localization.Away a) := by
    change z ≫ spec (algebraMap K (PresentedChart i J)) =
      spec (algebraMap K (Localization.Away a))
    rw [← (D).cutPatch_base i, ← Category.assoc, hz, Category.assoc, hq, inclusion, comp_spec]
    rfl
  let f := Spec.homEquivAlgHom ⟨z,hbase⟩
  have hf : spec f.toRingHom = z := Spec.map_preimage z
  refine ⟨a,hxa,i,f,?_⟩
  rw [presentedChartMap,hf,hz]

private theorem principalCharts_overlap {I : Type} (s : I → A)
    (q : affine A ⟶ (D).cutScheme) (i : I → Index m e n)
    (f : ∀ x, PresentedChart (i x) J →ₐ[K] coefficientPatch s x)
    (h : ∀ x, inclusion (s x) ≫ q = presentedChartMap J (i x) (f x))
    (x y : I) :
    Change.extend (coefficientOverlapLeft s x y).toRingHom (presentedPolynomialKernel (i x) J (f x)) =
      Change.extend (algebraMap (coefficientPatch s y) (coefficientOverlap s x y))
        (presentedPolynomialKernel (i y) J (f y)) := by
  let r := coefficientOverlapLeft s x y
  let t := IsScalarTower.toAlgHom A (coefficientPatch s y) (coefficientOverlap s x y)
  have hr : spec r.toRingHom ≫ inclusion (s x) =
      spec t.toRingHom ≫ inclusion (s y) := by
    rw [inclusion,inclusion,comp_spec,comp_spec]
    apply congrArg spec
    apply RingHom.ext
    intro a
    exact (r.commutes a).trans (t.commutes a).symm
  have hchart (j : I) {C : Type} [CommRing C] [Algebra K C] (g : coefficientPatch s j →ₐ[K] C) :
      spec g.toRingHom ≫ presentedChartMap J (i j) (f j) =
        presentedChartMap J (i j) (g.comp (f j)) := by
    rw [presentedChartMap,presentedChartMap,← Category.assoc,comp_spec]
    rfl
  have he : presentedChartMap J (i x) ((r.restrictScalars K).comp (f x)) =
      presentedChartMap J (i y) ((t.restrictScalars K).comp (f y)) := by
    rw [← hchart, ← hchart, ← h x, ← h y, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ q) hr
  have hK := (presentedChartMap_eq J (i x) (i y) _ _).mp he
  exact (Change.natural (i x).L (i x).h false (r.restrictScalars K) (presentedUnderlying (i x) J (f x))).symm.trans
    (hK.trans (Change.natural (i y).L (i y).h false (t.restrictScalars K) (presentedUnderlying (i y) J (f y))))

set_option maxHeartbeats 700000 in
/-- Every map from an affine test scheme has a finite principal cover by
normalized charts. The chart kernels are localizations of a single
marked polynomial kernel over the original test algebra. -/
theorem exists_presentedAffineKernel
    (q : affine A ⟶ (D).cutScheme) (hq : q ≫ (D).cutBase = spec (algebraMap K A)) :
    ∃ (I : Type) (_ : Fintype I) (s : I → A) (i : I → Index m e n)
      (f : ∀ x, PresentedChart (i x) J →ₐ[K] coefficientPatch s x)
      (W : Kernel A m e), Ideal.span (Set.range s) = ⊤ ∧
        ∀ x, inclusion (s x) ≫ q = presentedChartMap J (i x) (f x) ∧
          Change.extend (algebraMap A (coefficientPatch s x)) W =
            presentedPolynomialKernel (i x) J (f x) := by
  choose a ha i f hf using fun x : PrimeSpectrum A => exists_principalChart_at J q hq x
  have hu : Set.univ ⊆ ⋃ x, (PrimeSpectrum.basicOpen (a x) : Set (PrimeSpectrum A)) :=
    fun x _ => Set.mem_iUnion_of_mem x (ha x)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (PrimeSpectrum.basicOpen (a x) : Set (PrimeSpectrum A)))
    (fun _ => (PrimeSpectrum.basicOpen _).isOpen) hu
  let s (x : S) := a x.val
  let j (x : S) := i x.val
  let g (x : S) : PresentedChart (j x) J →ₐ[K] coefficientPatch s x := f x.val
  have hs : Ideal.span (Set.range s) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
    apply top_unique
    intro x _
    have hx := hS (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨y,hyS,hy⟩ := hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y,hyS⟩,hy⟩
  obtain ⟨W,hW⟩ := exists_polynomialKernel_descent s (fun x => presentedPolynomialKernel (j x) J (g x))
    (principalCharts_overlap J s q j g (fun x => hf x.val))
  exact ⟨S,inferInstance,s,j,g,W,hs,fun x => ⟨hf x.val,hW x⟩⟩

end HilbertQuarter.QuotScheme
