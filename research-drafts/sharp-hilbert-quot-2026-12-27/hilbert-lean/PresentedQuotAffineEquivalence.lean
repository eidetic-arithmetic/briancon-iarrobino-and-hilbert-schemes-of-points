import PresentedQuotRankDescent

/-! # Representation of marked quotients on affine test schemes -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical TensorProduct

namespace HilbertQuarter.QuotScheme

open AffineTest Overlap PolyModule QuotFunctor

private theorem spec_comp_affine {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    spec g ≫ spec f = spec (g.comp f) := by
  unfold spec
  rw [← Spec.map_comp]
  rfl

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
    (J : Ideal (Pol K m))

local notation "D" => presentedConditions (e := e) (n := n) J

/-- A map represents a marked kernel if its normalized chart on a
principal neighborhood of every test point has that kernel after extending
coefficients. -/
def RealizesAffineKernel (q : affine A ⟶ (D).cutScheme) (W : Kernel A m e) : Prop :=
  ∀ x : PrimeSpectrum A, ∃ a : A, x ∈ PrimeSpectrum.basicOpen a ∧
    ∃ (i : Index m e n) (f : PresentedChart i J →ₐ[K] Localization.Away a),
      inclusion a ≫ q = presentedChartMap J i f ∧
        Change.extend (algebraMap A (Localization.Away a)) W = presentedPolynomialKernel i J f

private theorem compare_principal_affine_kernels
    {a b : A} {q q' : affine A ⟶ (D).cutScheme} {W W' : Kernel A m e}
    {i j : Index m e n} {f : PresentedChart i J →ₐ[K] Localization.Away a}
    {g : PresentedChart j J →ₐ[K] Localization.Away b}
    (ha : inclusion a ≫ q = presentedChartMap J i f)
    (hb : inclusion b ≫ q' = presentedChartMap J j g)
    (hW : Change.extend (algebraMap A (Localization.Away a)) W = presentedPolynomialKernel i J f)
    (hW' : Change.extend (algebraMap A (Localization.Away b)) W' = presentedPolynomialKernel j J g) :
    inclusion (a*b) ≫ q = inclusion (a*b) ≫ q' ↔
      Change.extend (algebraMap A (Localization.Away (a*b))) W =
        Change.extend (algebraMap A (Localization.Away (a*b))) W' := by
  let B := Localization.Away (a*b)
  have hu : IsUnit (algebraMap A B a * algebraMap A B b) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (a*b)
  let r : Localization.Away a →ₐ[A] B := IsLocalization.Away.liftAlgHom a
    (f := Algebra.ofId A B) (isUnit_of_mul_isUnit_left hu)
  let s : Localization.Away b →ₐ[A] B := IsLocalization.Away.liftAlgHom b
    (f := Algebra.ofId A B) (isUnit_of_mul_isUnit_right hu)
  have hr : r.toRingHom.comp (algebraMap A (Localization.Away a)) = algebraMap A B :=
    RingHom.ext fun x => r.commutes x
  have hs : s.toRingHom.comp (algebraMap A (Localization.Away b)) = algebraMap A B :=
    RingHom.ext fun x => s.commutes x
  have hi : spec r.toRingHom ≫ inclusion a = inclusion (a*b) := by
    rw [inclusion,inclusion,spec_comp_affine,hr]
  have hj : spec s.toRingHom ≫ inclusion b = inclusion (a*b) := by
    rw [inclusion,inclusion,spec_comp_affine,hs]
  have hc : inclusion (a*b) ≫ q =
      presentedChartMap J i ((r.restrictScalars K).comp f) := by
    rw [← hi,Category.assoc,ha,presentedChartMap,presentedChartMap,← Category.assoc,spec_comp_affine]
    rfl
  have hc' : inclusion (a*b) ≫ q' =
      presentedChartMap J j ((s.restrictScalars K).comp g) := by
    rw [← hj,Category.assoc,hb,presentedChartMap,presentedChartMap,← Category.assoc,spec_comp_affine]
    rfl
  rw [hc,hc',presentedChartMap_eq,presentedKernel_comp,presentedKernel_comp,← hW,← hW',
    changeExtend_comp,changeExtend_comp]
  change Change.extend (r.toRingHom.comp (algebraMap A (Localization.Away a))) W =
    Change.extend (s.toRingHom.comp (algebraMap A (Localization.Away b))) W' ↔ _
  rw [hr, hs]

/-- Two local chart descriptions of the same affine test map determine
the same global marked kernel. -/
theorem affineKernel_unique {q : affine A ⟶ (D).cutScheme} {W W' : Kernel A m e}
    (h : RealizesAffineKernel J q W) (h' : RealizesAffineKernel J q W') : W = W' := by
  unfold RealizesAffineKernel at h h'
  choose a ha i f hq hW using h
  choose b hb j g hq' hW' using h'
  let d (x : PrimeSpectrum A) := a x * b x
  have hd : Ideal.span (Set.range d) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,by
      rw [show d x = a x * b x from rfl,PrimeSpectrum.basicOpen_mul]
      exact ⟨ha x,hb x⟩⟩
  refine eq_polynomialKernel_of_principal d hd W W' fun x => ?_
  exact (compare_principal_affine_kernels J (hq x) (hq' x) (hW x) (hW' x)).mp rfl

/-- The local normalized realization of a marked kernel determines the
whole affine test map. -/
theorem affineMap_unique {q q' : affine A ⟶ (D).cutScheme} {W : Kernel A m e}
    (h : RealizesAffineKernel J q W) (h' : RealizesAffineKernel J q' W) : q = q' := by
  unfold RealizesAffineKernel at h h'
  choose a ha i f hq hW using h
  choose b hb j g hq' hW' using h'
  let d (x : PrimeSpectrum A) := a x * b x
  let U : (affine A).OpenCover.{0} := {
    I₀ := PrimeSpectrum A
    X x := basic (d x)
    f x := inclusion (d x)
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_,inferInstance⟩
      intro x
      refine ⟨x,?_⟩
      change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (d x))))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (d x)) (d x)]
      change x ∈ PrimeSpectrum.basicOpen (a x * b x)
      rw [PrimeSpectrum.basicOpen_mul]
      exact ⟨ha x,hb x⟩ }
  apply U.hom_ext
  intro x
  exact (compare_principal_affine_kernels J (hq x) (hq' x) (hW x) (hW' x)).mpr rfl

/-- Marked quotients of a presented affine algebra over an affine
coefficient ring are stable polynomial kernels containing the relations,
with a finite projective quotient of fiber rank `n`. -/
def AffinePresentedKernels :=
  {W : Kernel A m e //
    (∀ r ∈ J, ∀ j : Fin e, MvPolynomial.map (algebraMap K A) r • gen A m e j ∈ W) ∧
      Module.Finite A (Target W) ∧ Module.Projective A (Target W) ∧
      ∀ p : PrimeSpectrum A,
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] Target W) = n}

/-- The points of the actual presented Quot scheme over the affine
coefficient scheme and over the ground field. -/
def AffinePresentedPoints :=
  {q : affine A ⟶ (D).cutScheme // q ≫ (D).cutBase = spec (algebraMap K A)}

private theorem affinePoint_of_kernel (w : AffinePresentedKernels (A := A) (e := e) (n := n) J) :
    ∃ q : AffinePresentedPoints (A := A) (e := e) (n := n) J,
      RealizesAffineKernel J q.val w.val := by
  let W := w.val
  let ρ := quotientAction W
  let v := quotientGenerators W
  let : Module.Finite A (Target W) := w.property.2.1
  let : Module.Projective A (Target W) := w.property.2.2.1
  have hs : Function.Surjective (QuotPrincipal.read ρ v) := by
    intro y
    obtain ⟨x,hx⟩ := W.mkQ_surjective y
    exact ⟨x,(quotientRead W x).trans hx⟩
  have hR (r : Pol K m) (hr : r ∈ J) : ρ (MvPolynomial.map (algebraMap K A) r) = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := W.mkQ_surjective y
    change MvPolynomial.map (algebraMap K A) r • W.mkQ x = 0
    rw [← map_smul]
    change (Submodule.Quotient.mk (MvPolynomial.map (algebraMap K A) r • x) : Target W) = 0
    rw [Submodule.Quotient.mk_eq_zero,← (gen A m e).sum_repr x,Finset.smul_sum]
    apply W.sum_mem
    intro j _
    rw [← mul_smul,mul_comm,mul_smul]
    exact W.smul_mem _ (w.property.1 r hr j)
  have hW : QuotPrincipal.actionKernel ρ v = W := by
    ext x
    rw [QuotPrincipal.mem_actionKernel,quotientRead]
    exact Submodule.Quotient.mk_eq_zero _
  obtain ⟨q,hq,h⟩ := exists_presentedAffineTestMap J ρ v hR hs w.property.2.2.2
  refine ⟨⟨q,hq⟩,?_⟩
  intro x
  obtain ⟨a,ha,i,_,f,hf,hker⟩ := h x
  refine ⟨a,ha,i,f,hf,?_⟩
  rw [hW] at hker
  exact hker.symm

private theorem affineKernel_of_point (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) :
    ∃ W : AffinePresentedKernels (A := A) (e := e) (n := n) J,
      RealizesAffineKernel J q.val W.val := by
  obtain ⟨W,hR,hF,hP,hRank,T,_,s,i,f,hs,h⟩ := exists_presentedAffineQuotient J q.val q.property
  refine ⟨⟨W,hR,hF,hP,hRank⟩,?_⟩
  intro x
  have hx : x ∈ ⨆ t, PrimeSpectrum.basicOpen (s t) := by
    rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hs]
    trivial
  obtain ⟨t,ht⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨s t,ht,i t,f t,h t⟩

/-- Construct the affine test map represented by the marked kernel. -/
def affinePresentedPointOfKernel (W : AffinePresentedKernels (A := A) (e := e) (n := n) J) :
    AffinePresentedPoints (A := A) (e := e) (n := n) J :=
  (affinePoint_of_kernel J W).choose

theorem affinePresentedPointOfKernel_realizes (W : AffinePresentedKernels (A := A) (e := e) (n := n) J) :
    RealizesAffineKernel J (affinePresentedPointOfKernel J W).val W.val :=
  (affinePoint_of_kernel J W).choose_spec

/-- The presented affine Quot scheme classifies marked finite projective
quotients over every affine coefficient ring. -/
def affinePresentedQuotientEquiv :
    AffinePresentedPoints (A := A) (e := e) (n := n) J ≃
      AffinePresentedKernels (A := A) (e := e) (n := n) J :=
  (Equiv.ofBijective (affinePresentedPointOfKernel J) (by
    constructor
    · intro W V he
      apply Subtype.ext
      have hV := affinePresentedPointOfKernel_realizes J V
      rw [← he] at hV
      exact affineKernel_unique J (affinePresentedPointOfKernel_realizes J W) hV
    · intro q
      obtain ⟨W,hW⟩ := affineKernel_of_point J q
      refine ⟨W,Subtype.ext ?_⟩
      exact affineMap_unique J (affinePresentedPointOfKernel_realizes J W) hW)).symm

theorem affinePresentedQuotientEquiv_realizes (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) :
    RealizesAffineKernel J q.val ((affinePresentedQuotientEquiv J) q).val := by
  let E := affinePresentedQuotientEquiv (A := A) (e := e) (n := n) J
  have hq : affinePresentedPointOfKernel J (E q) = q := E.symm_apply_apply q
  exact (congrArg Subtype.val hq) ▸ affinePresentedPointOfKernel_realizes J (E q)

section BaseChange

variable {B : Type} [CommRing B] [Algebra K B] (j : A →ₐ[K] B)

/-- Further affine test base change is composition with the induced
morphism of spectra. -/
def changeAffinePresentedPoint (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) :
    AffinePresentedPoints (A := B) (e := e) (n := n) J :=
  ⟨spec j.toRingHom ≫ q.val, by
    rw [Category.assoc,q.property,spec_comp_affine]
    exact congrArg spec (RingHom.ext fun x => j.commutes x)⟩

private theorem realizesAffineKernel_baseChange
    {q : AffinePresentedPoints (A := A) (e := e) (n := n) J} {W : Kernel A m e}
    (h : RealizesAffineKernel J q.val W) :
    RealizesAffineKernel J (changeAffinePresentedPoint J j q).val (Change.extend j.toRingHom W) := by
  intro x
  obtain ⟨a,ha,i,f,hf,hW⟩ := h ((PrimeSpectrum.comap j.toRingHom) x)
  let L := Localization.Away (j a)
  let g := (IsScalarTower.toAlgHom K B L).comp j
  have hu : IsUnit (g a) :=
    IsLocalization.Away.algebraMap_isUnit (j a)
  let r : Localization.Away a →ₐ[K] L := IsLocalization.Away.liftAlgHom a hu
  have hr : r.toRingHom.comp (algebraMap A (Localization.Away a)) =
      (algebraMap B L).comp j.toRingHom := IsLocalization.Away.lift_comp a hu
  have hspec : spec r.toRingHom ≫ inclusion a = inclusion (j a) ≫ spec j.toRingHom := by
    rw [inclusion,inclusion,spec_comp_affine,spec_comp_affine,hr]
  refine ⟨j a,ha,i,r.comp f,?_,?_⟩
  · change inclusion (j a) ≫ (spec j.toRingHom ≫ q.val) = _
    rw [← Category.assoc, ← hspec,Category.assoc,hf,
      presentedChartMap,presentedChartMap,← Category.assoc,spec_comp_affine]
    rfl
  · rw [changeExtend_comp,presentedKernel_comp,← hW,changeExtend_comp,hr]

/-- The affine classification commutes with arbitrary coefficient maps. -/
theorem affinePresentedQuotientEquiv_natural
    (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) :
    ((affinePresentedQuotientEquiv J) (changeAffinePresentedPoint J j q)).val =
      Change.extend j.toRingHom ((affinePresentedQuotientEquiv J) q).val :=
  affineKernel_unique J
    (affinePresentedQuotientEquiv_realizes J (changeAffinePresentedPoint J j q))
    (realizesAffineKernel_baseChange J j (affinePresentedQuotientEquiv_realizes J q))

end BaseChange
end HilbertQuarter.QuotScheme
