import PresentedQuotAffineSheaf
import QuotSupportOverlap
import Mathlib.RingTheory.LocalProperties.Exactness

/-! # Principal support for affine tests of the presented Quot scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 250000

namespace HilbertQuarter.QuotScheme

open AffineTest ChartPoints Overlap PolyModule QuotFunctor

private theorem isUnit_iff_basicOpen_contains_all {R : Type} [CommRing R] (r : R) :
    IsUnit r ↔ ∀ x : PrimeSpectrum R, x ∈ PrimeSpectrum.basicOpen r := by
  constructor
  · intro h x hx
    exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hx h)
  · intro h
    by_contra h'
    obtain ⟨M,hM,hg⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_eq_top.not.mpr h')
    exact h ⟨M,hM.isPrime⟩ (hg (Ideal.subset_span (Set.mem_singleton r)))

private theorem unit_in_annihilator_quotient_iff {S V : Type} [CommRing S]
    [AddCommGroup V] [Module S V] [Module.Finite S V] (r : S) :
    IsUnit (Ideal.Quotient.mk (Module.annihilator S V) r) ↔
      Function.Surjective (fun x : V => r • x) := by
  let q := Ideal.Quotient.mk (Module.annihilator S V)
  constructor
  · intro h x
    let u := h.unit
    have hu : (↑u : S ⧸ Module.annihilator S V) = q r := h.unit_spec
    obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective (I := Module.annihilator S V)
      (↑u⁻¹ : S ⧸ Module.annihilator S V)
    have hmul : q r * q s = 1 := by
      change q s = _ at hs
      rw [hs,← hu]
      simp
    have he : q (r*s-1) = 0 := by rw [map_sub,map_mul,hmul,map_one,sub_self]
    have hz := Module.mem_annihilator.mp (Ideal.Quotient.eq_zero_iff_mem.mp he) x
    refine ⟨s • x,?_⟩
    exact sub_eq_zero.mp (by simpa only [sub_smul,mul_smul,one_smul] using hz)
  · intro h
    have hle : (⊤ : Submodule S V) ≤ Ideal.span {r} • ⊤ := by
      intro x _
      obtain ⟨y,rfl⟩ := h x
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton r)) trivial
    obtain ⟨a,ha,hz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {r}) ⊤ Module.Finite.fg_top hle
    have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Module.mem_annihilator.mpr (fun x => hz x trivial))
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ha
    have hprod : q r * q b = -1 := by
      rw [← map_mul,← hb,map_sub,hqa,map_one,zero_sub]
    exact isUnit_of_mul_isUnit_left (hprod.symm ▸ isUnit_one.neg)

private theorem surjective_conjugate {V W : Type} {f : V → V} {g : W → W}
    (E : V ≃ W) (h : ∀ x, E (f x) = g (E x)) :
    Function.Surjective f ↔ Function.Surjective g := by
  constructor
  · intro H y
    obtain ⟨x,hx⟩ := H (E.symm y)
    exact ⟨E x,(h x).symm.trans ((congrArg E hx).trans (E.apply_symm_apply y))⟩
  · intro H x
    obtain ⟨y,hy⟩ := H (E x)
    exact ⟨E.symm y,E.injective ((h (E.symm y)).trans ((congrArg g (E.apply_symm_apply y)).trans hy))⟩

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
    (J : Ideal (Pol K m))

local notation "𝑄" => presentedConditions (e := e) (n := n) J

private theorem chart_range_iff_det (i : Index m e n) (p : PresentedChart i J →ₐ[K] A) (g : Pol K m) :
    (∀ x : affine A, presentedChartMap J i p x ∈ principalSupportOpen J g) ↔
      IsUnit (p (principalSupportDet i J g)) := by
  constructor
  · intro H
    apply (isUnit_iff_basicOpen_contains_all _).mpr
    intro x
    let F := x.asIdeal.ResidueField
    let j := IsScalarTower.toAlgHom K A F
    let t : affine A := x
    let y : PrimeSpectrum F := (default : affine F)
    have hx : spec j.toRingHom (default : affine F) = t := by
      have hmem : PrimeSpectrum.comap (algebraMap A F) y ∈
          Set.range (PrimeSpectrum.comap (algebraMap A F)) := ⟨y,rfl⟩
      rw [show Set.range (PrimeSpectrum.comap (algebraMap A F)) = {x} from
        PrimeSpectrum.residueField_comap x, Set.mem_singleton_iff] at hmem
      change PrimeSpectrum.comap (algebraMap A F) y = x
      exact hmem
    have hcomp : spec (A := PresentedChart i J) (j.comp p).toRingHom =
        spec (A := A) j.toRingHom ≫ spec (A := PresentedChart i J) p.toRingHom := by
      unfold spec
      rw [← Spec.map_comp]
      rfl
    have he : ((𝑄).cutRealize i (j.comp p)).val =
        spec (A := A) j.toRingHom ≫ presentedChartMap J i p := by
      change spec (A := PresentedChart i J) (j.comp p).toRingHom ≫ (𝑄).cutPatch i = _
      rw [hcomp,Category.assoc]
      rfl
    have hp : ((𝑄).cutRealize i (j.comp p)).val (default : affine F) =
        presentedChartMap J i p t :=
      (congrArg (fun f : affine F ⟶ (𝑄).cutScheme => f (default : affine F)) he).trans
        (congrArg (presentedChartMap J i p) hx)
    have hu := (principalSupportOpen_mem_iff J i (j.comp p) g).mp (hp.symm ▸ H t)
    exact fun h => hu.ne_zero (Ideal.algebraMap_residueField_eq_zero.mpr h)
  · intro h x
    let d := principalSupportDet i J g
    let t : PrimeSpectrum A := x
    have hx : PrimeSpectrum.comap p.toRingHom t ∈ PrimeSpectrum.basicOpen d := by
      change p d ∉ t.asIdeal
      exact fun hm => t.isPrime.ne_top (t.asIdeal.eq_top_of_isUnit_mem hm h)
    have hr : PrimeSpectrum.comap p.toRingHom t ∈ Set.range
        (PrimeSpectrum.comap (algebraMap (PresentedChart i J) (Localization.Away d))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
      exact hx
    obtain ⟨y,hy⟩ := hr
    apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨i,y,congrArg ((𝑄).cutPatch i) hy⟩

private theorem chart_det_iff_surjective
    (i : Index m e n) (p : PresentedChart i J →ₐ[K] A) (g : Pol K m) :
    IsUnit (p (principalSupportDet i J g)) ↔ Function.Surjective
      (quotientAction (presentedPolynomialKernel i J p) (MvPolynomial.map (algebraMap K A) g)) := by
  let W := presentedPolynomialKernel i J p
  let b := (basis i.L A).map
    (LinearEquiv.ofBijective (basisMap i.L W) (presentedBasisChart J i p).val.property.1)
  let : Module.Free A (Target W) := Module.Free.of_basis b
  let : Module.Finite A (Target W) := Module.Finite.of_basis b
  rw [principalSupportDet_eval]
  change IsUnit (presentedPolynomialAction i J p (MvPolynomial.map (algebraMap K A) g)).det ↔ _
  rw [chartAction_det]
  change IsUnit (quotientAction W (MvPolynomial.map (algebraMap K A) g)).det ↔ _
  rw [← LinearMap.isUnit_iff_isUnit_det,Module.End.isUnit_iff]
  exact ⟨fun h => h.2,fun h => OrzechProperty.bijective_of_surjective_endomorphism _ h⟩

private theorem quotientAction_tensor_commute {B : Type} [CommRing B] [Algebra A B]
    (W : Kernel A m e) (r : Pol A m) (x : Target (Change.extend (algebraMap A B) W)) :
    quotientKernelBaseChange (B := B) W
      (quotientAction (Change.extend (algebraMap A B) W) (MvPolynomial.map (algebraMap A B) r) x) =
      (quotientAction W r).baseChange B (quotientKernelBaseChange (B := B) W x) := by
  let N := Change.extend (algebraMap A B) W
  obtain ⟨u,rfl⟩ := N.mkQ_surjective x
  let ρ := quotientActionBaseChange (quotientAction W) B
  let v : Fin e → B ⊗[A] Target W := fun j => (1 : B) ⊗ₜ[A] quotientGenerators W j
  change quotientKernelBaseChange (B := B) W (MvPolynomial.map (algebraMap A B) r • N.mkQ u) = _
  rw [← N.mkQ.map_smul]
  change QuotPrincipal.read ρ v (MvPolynomial.map (algebraMap A B) r • u) =
    (quotientAction W r).baseChange B (QuotPrincipal.read ρ v u)
  rw [QuotPrincipal.read_smul,quotientActionBaseChange_map]

private theorem quotientAction_localized_surjective_iff
    (a : A) (W : Kernel A m e) (r : Pol A m) :
    Function.Surjective (LocalizedModule.map (Submonoid.powers a) (quotientAction W r)) ↔
      Function.Surjective (quotientAction (Change.extend (algebraMap A (Localization.Away a)) W)
        (MvPolynomial.map (algebraMap A (Localization.Away a)) r)) := by
  let B := Localization.Away a
  let Sₐ := Submonoid.powers a
  let E := LocalizedModule.equivTensorProduct Sₐ (Target W)
  have hE (x : LocalizedModule Sₐ (Target W)) :
      E (LocalizedModule.map Sₐ (quotientAction W r) x) =
        (quotientAction W r).baseChange B (E x) := by
    induction x using LocalizedModule.induction_on with
    | _ y s =>
      simp only [LocalizedModule.map_mk,E,LocalizedModule.equivTensorProduct_apply_mk,
        LinearMap.baseChange_tmul]
  exact (surjective_conjugate E.toEquiv hE).trans
    (surjective_conjugate (quotientKernelBaseChange (B := B) W).toEquiv
      (quotientAction_tensor_commute W r)).symm

/-- The principal support open is detected by multiplication on the
polynomial quotient family of any affine test map. -/
theorem affineTest_range_principalSupport_iff
    (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) (g : Pol K m) :
    (∀ x : affine A, q.val x ∈ principalSupportOpen J g) ↔
      Function.Surjective (quotientAction ((affinePresentedQuotientEquiv J) q).val
        (MvPolynomial.map (algebraMap K A) g)) := by
  let W := ((affinePresentedQuotientEquiv J) q).val
  let r := MvPolynomial.map (algebraMap K A) g
  have h := affinePresentedQuotientEquiv_realizes J q
  unfold RealizesAffineKernel at h
  choose s hs i f hq hW using h
  have hL (x : PrimeSpectrum A) :
      Function.Surjective (LocalizedModule.map (Submonoid.powers (s x)) (quotientAction W r)) ↔
        IsUnit (f x (principalSupportDet (i x) J g)) := by
    rw [quotientAction_localized_surjective_iff,hW x]
    have hc : (algebraMap A (Localization.Away (s x))).comp (algebraMap K A) =
        algebraMap K (Localization.Away (s x)) := (IsScalarTower.algebraMap_eq K A _).symm
    rw [show MvPolynomial.map (algebraMap A (Localization.Away (s x))) r =
        MvPolynomial.map (algebraMap K (Localization.Away (s x))) g by
          rw [show r = _ from rfl,MvPolynomial.map_map,hc]]
    exact (chart_det_iff_surjective J (i x) (f x) g).symm
  constructor
  · intro H
    have hspan : Ideal.span (Set.range s) = ⊤ :=
      PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp (top_unique fun x _ =>
        TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hs x⟩)
    apply surjective_of_localized_span (Set.range s) hspan
    rintro ⟨a,x,rfl⟩
    apply (hL x).mpr
    apply (chart_range_iff_det J (i x) (f x) g).mp
    intro t
    rw [← hq x,Scheme.Hom.comp_apply]
    exact H _
  · intro H x
    let t : PrimeSpectrum A := x
    have hmem : t ∈ Set.range (PrimeSpectrum.comap
        (algebraMap A (Localization.Away (s t)))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (s t)) (s t)]
      exact hs t
    obtain ⟨y,hy⟩ := hmem
    have hu := (hL t).mp (LocalizedModule.map_surjective _ _ H)
    have hh := (chart_range_iff_det J (i t) (f t) g).mpr hu y
    rw [← hq t,Scheme.Hom.comp_apply] at hh
    have he : inclusion (s t) y = x := hy
    exact he ▸ hh

section SheafSupport

open AffineSheafQuotient

local notation "𝑆" => A ⊗[K] (Pol K m ⧸ J)
local notation "𝑀" => ModuleCat.of (CommRingCat.of 𝑆) (Fin e → 𝑆)

local instance supportAmbientSemiring : Semiring 𝑆 :=
  (show CommRing 𝑆 from inferInstance).toRing.toSemiring

local instance supportAmbientAddCommMonoid : AddCommMonoid 𝑆 :=
  (show AddCommGroup 𝑆 from inferInstance).toAddCommMonoid

local instance supportAmbientFreeAddCommMonoid : AddCommMonoid (Fin e → 𝑆) :=
  (show AddCommGroup (Fin e → 𝑆) from inferInstance).toAddCommMonoid

private abbrev sheafFamilyTarget
    (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) :=
  (Fin e → 𝑆) ⧸ kernelEquiv 𝑀 (presentedAffineSheafPoints J q).val

/-- The scheme-theoretic support of the marked affine sheaf quotient,
mapped into the base-changed ambient affine scheme. -/
def affineSheafFamilySupport
    (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) :=
  spec (Ideal.Quotient.mk (Module.annihilator 𝑆 (sheafFamilyTarget J q)))

/-- An arbitrary affine test map factors through the principal support
open exactly when the entire annihilator support of its marked affine
quotient lies in the corresponding ambient principal open. -/
theorem affineTest_principalSupport_factor_iff_annihilator
    (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) (g : Pol K m) :
    (∃ f : affine A ⟶ (principalSupportOpen (e := e) (n := n) J g : Scheme),
      f ≫ (principalSupportOpen J g).ι = q.val) ↔
      ∀ z, affineSheafFamilySupport J q z ∈ PrimeSpectrum.basicOpen
        (presentedPolynomialToTensor J (MvPolynomial.map (algebraMap K A) g)) := by
  let U := principalSupportOpen (e := e) (n := n) J g
  have hf : (∃ f : affine A ⟶ (U : Scheme), f ≫ U.ι = q.val) ↔
      ∀ x : affine A, q.val x ∈ U := by
    constructor
    · rintro ⟨f,hf⟩ x
      rw [← hf,Scheme.Hom.comp_apply]
      exact (f x).property
    · intro h
      have hR : Set.range q.val ⊆ Set.range U.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨x,rfl⟩
        exact h x
      exact ⟨IsOpenImmersion.lift U.ι q.val hR, IsOpenImmersion.lift_fac _ _ _⟩
  rw [hf,affineTest_range_principalSupport_iff,presentedAffineSheafPoints_multiplication_surjective_iff]
  let V := sheafFamilyTarget J q
  let : Module.Finite A V := (presentedAffineSheafPoints J q).property.1
  let : Module.Finite 𝑆 V := Module.Finite.of_restrictScalars_finite A 𝑆 V
  let r := presentedPolynomialToTensor J (MvPolynomial.map (algebraMap K A) g)
  change Function.Surjective (fun x : V => r • x) ↔
    ∀ z : PrimeSpectrum (𝑆 ⧸ Module.annihilator 𝑆 V),
      z ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Module.annihilator 𝑆 V) r)
  exact (unit_in_annihilator_quotient_iff (V := V) r).symm.trans
    (isUnit_iff_basicOpen_contains_all _)

end SheafSupport

end HilbertQuarter.QuotScheme
