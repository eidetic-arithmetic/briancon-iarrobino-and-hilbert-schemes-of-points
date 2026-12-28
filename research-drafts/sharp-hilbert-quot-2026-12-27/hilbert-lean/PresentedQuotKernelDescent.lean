import PrincipalKernelDescent
import BaseChange
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-! # Descent for marked polynomial kernels on principal test patches -/

noncomputable section
open scoped Classical
namespace HilbertQuarter.QuotScheme

open Monomial PolyModule PrincipalKernelDescent

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {m e : ℕ}

attribute [local instance] MvPolynomial.algebraMvPolynomial

private def coefficientLinearMap : Free A m e →ₗ[Pol A m] Free B m e :=
  LinearMap.pi (fun j => (Algebra.linearMap (Pol A m) (Pol B m)).comp (LinearMap.proj j))

private theorem coefficientLinearMap_apply (x : Free A m e) :
    coefficientLinearMap (B := B) x = Change.coeff (algebraMap A B) x := rfl

private theorem polynomial_isLocalization (d : A) [IsLocalization.Away d B] :
    IsLocalization.Away (MvPolynomial.C (σ := Var m) d) (Pol B m) := by
  change IsLocalization (Submonoid.powers (MvPolynomial.C (σ := Var m) d)) (Pol B m)
  rw [← Submonoid.map_powers]
  exact MvPolynomial.isLocalization (Submonoid.powers d) B

private theorem coefficientLinearMap_isLocalized (d : A) [IsLocalization.Away d B] :
    IsLocalizedModule.Away (MvPolynomial.C (σ := Var m) d)
      (coefficientLinearMap (A := A) (B := B) (m := m) (e := e)) := by
  let : IsLocalization.Away (MvPolynomial.C (σ := Var m) d) (Pol B m) :=
    polynomial_isLocalization d
  exact IsLocalizedModule.pi (Submonoid.powers (MvPolynomial.C (σ := Var m) d))
    (fun _ : Fin e => Algebra.linearMap (Pol A m) (Pol B m))

private theorem localizedPolynomialKernel (d : A) [IsLocalization.Away d B] (N : Kernel A m e) :
    letI := polynomial_isLocalization (B := B) (m := m) d
    letI := coefficientLinearMap_isLocalized (B := B) (m := m) (e := e) d
    N.localized' (Pol B m) (Submonoid.powers (MvPolynomial.C d)) coefficientLinearMap =
      Change.extend (algebraMap A B) N := by
  let : IsLocalization.Away (MvPolynomial.C (σ := Var m) d) (Pol B m) :=
    polynomial_isLocalization d
  let : IsLocalizedModule.Away (MvPolynomial.C (σ := Var m) d)
      (coefficientLinearMap (A := A) (B := B) (m := m) (e := e)) :=
    coefficientLinearMap_isLocalized d
  change N.localized' (Pol B m) (Submonoid.powers (MvPolynomial.C d)) coefficientLinearMap = _
  rw [Submodule.localized'_eq_span, Change.extend]
  rfl

variable {I : Type} [Fintype I] (s : I → A)

abbrev coefficientPatch (i : I) := Localization.Away (s i)
abbrev coefficientOverlap (i j : I) :=
  Localization.Away (algebraMap A (coefficientPatch s j) (s i))

def coefficientOverlapLeft (i j : I) : coefficientPatch s i →ₐ[A] coefficientOverlap s i j :=
  IsLocalization.Away.liftAlgHom (s i) (f := Algebra.ofId A (coefficientOverlap s i j)) (by
    change IsUnit (algebraMap A (coefficientOverlap s i j) (s i))
    exact (congrArg (fun t : coefficientOverlap s i j => IsUnit t)
      (IsScalarTower.algebraMap_apply A (coefficientPatch s j) (coefficientOverlap s i j) (s i))).mpr
      (IsLocalization.Away.algebraMap_isUnit _))

variable (N : ∀ i, Kernel (coefficientPatch s i) m e)

set_option maxHeartbeats 600000 in
/-- Stable polynomial kernels descend on any finite family of principal test
patches with equal extensions on their common coefficient localizations. -/
theorem exists_polynomialKernel_descent
    (h : ∀ i j, Change.extend (coefficientOverlapLeft s i j).toRingHom (N i) =
      Change.extend (algebraMap (coefficientPatch s j) (coefficientOverlap s i j)) (N j)) :
    ∃ W : Kernel A m e, ∀ i, Change.extend (algebraMap A (coefficientPatch s i)) W = N i := by
  let R (i : I) := Pol (coefficientPatch s i) m
  let f (i : I) : Free A m e →ₗ[Pol A m] Free (coefficientPatch s i) m e :=
    coefficientLinearMap
  let d (i : I) : Pol A m := MvPolynomial.C (s i)
  let : ∀ i, IsLocalization.Away (d i) (R i) := fun i => polynomial_isLocalization (s i)
  let : ∀ i, IsLocalizedModule.Away (d i) (f i) := fun i => coefficientLinearMap_isLocalized (s i)
  have hp (i j : I) (x : Free A m e) (hx : f i x ∈ N i) :
      ∃ k : ℕ, f j ((d i)^k • x) ∈ N j := by
    let B := coefficientPatch s j
    let C := coefficientOverlap s i j
    let b := coefficientOverlapLeft s i j
    have hcomp : b.toRingHom.comp (algebraMap A (coefficientPatch s i)) =
        (algebraMap B C).comp (algebraMap A B) := by
      apply RingHom.ext
      intro a
      exact (b.commutes a).trans (IsScalarTower.algebraMap_apply A B C a)
    have hx' : Change.coeff b.toRingHom (f i x) ∈ Change.extend b.toRingHom (N i) :=
      Submodule.subset_span ⟨_,hx,rfl⟩
    have hcoeff : Change.coeff (algebraMap B C) (f j x) = Change.coeff b.toRingHom (f i x) := by
      funext p
      change MvPolynomial.map (algebraMap B C) (MvPolynomial.map (algebraMap A B) (x p)) =
        MvPolynomial.map b.toRingHom (MvPolynomial.map (algebraMap A (coefficientPatch s i)) (x p))
      rw [MvPolynomial.map_map, MvPolynomial.map_map, hcomp]
    have hmem : Change.coeff (algebraMap B C) (f j x) ∈
        Change.extend (algebraMap B C) (N j) := by
      rw [hcoeff, ← h i j]
      exact hx'
    let t := algebraMap A B (s i)
    let : IsLocalization.Away (MvPolynomial.C (σ := Var m) t) (Pol C m) :=
      polynomial_isLocalization t
    let : IsLocalizedModule.Away (MvPolynomial.C (σ := Var m) t)
        (coefficientLinearMap (A := B) (B := C) (m := m) (e := e)) :=
      coefficientLinearMap_isLocalized t
    have hmem' : coefficientLinearMap (B := C) (f j x) ∈
        (N j).localized' (Pol C m) (Submonoid.powers (MvPolynomial.C t)) coefficientLinearMap := by
      rw [localizedPolynomialKernel,coefficientLinearMap_apply]
      exact hmem
    obtain ⟨k,hk⟩ := exists_power_smul_of_mem_localized' (MvPolynomial.C t)
      coefficientLinearMap (N j) (f j x) hmem'
    refine ⟨k,?_⟩
    rw [map_smul, ← algebraMap_smul (Pol B m)]
    change (MvPolynomial.map (algebraMap A B) ((MvPolynomial.C (σ := Var m) (s i))^k)) • f j x ∈ N j
    rw [map_pow,MvPolynomial.map_C]
    exact hk
  refine ⟨intersectionOfComaps f N,?_⟩
  intro i
  exact (localizedPolynomialKernel (s i) _).symm.trans
    (intersectionOfComaps_localized d f N hp i)

omit [Fintype I] in
/-- Membership in a marked polynomial kernel can be checked on a covering
family of principal coefficient localizations. -/
theorem mem_polynomialKernel_of_principal (hs : Ideal.span (Set.range s) = ⊤)
    (W : Kernel A m e) (x : Free A m e)
    (h : ∀ i, Change.coeff (algebraMap A (coefficientPatch s i)) x ∈
      Change.extend (algebraMap A (coefficientPatch s i)) W) : x ∈ W := by
  let d (i : I) : Pol A m := MvPolynomial.C (s i)
  let Q : Ideal (Pol A m) := W.comap (LinearMap.toSpanSingleton (Pol A m) (Free A m e) x)
  have hd : Ideal.span (Set.range d) = ⊤ := by
    calc
      _ = Ideal.map (MvPolynomial.C (σ := Var m)) (Ideal.span (Set.range s)) := by
        rw [Ideal.map_span, ← Set.range_comp]
        rfl
      _ = ⊤ := by rw [hs, Ideal.map_top]
  suffices Q = ⊤ by simpa [Q] using Q.eq_top_iff_one.mp this
  by_contra hQ
  obtain ⟨_,⟨i,rfl⟩,hdisj⟩ := Ideal.exists_disjoint_powers_of_span_eq_top
    (Set.range d) hd Q hQ
  let B := coefficientPatch s i
  let : IsLocalization.Away (d i) (Pol B m) := polynomial_isLocalization (s i)
  let : IsLocalizedModule.Away (d i)
      (coefficientLinearMap (A := A) (B := B) (m := m) (e := e)) :=
    coefficientLinearMap_isLocalized (s i)
  have hloc : coefficientLinearMap (B := B) x ∈
      W.localized' (Pol B m) (Submonoid.powers (d i)) coefficientLinearMap := by
    rw [localizedPolynomialKernel, coefficientLinearMap_apply]
    exact h i
  obtain ⟨k,hk⟩ := exists_power_smul_of_mem_localized' (d i) coefficientLinearMap W x hloc
  exact Set.disjoint_right.mp hdisj ⟨k,rfl⟩ (by
    change (d i)^k • x ∈ W
    exact hk)

omit [Fintype I] in
/-- A marked polynomial kernel is determined by its localizations on a
principal cover. -/
theorem eq_polynomialKernel_of_principal (hs : Ideal.span (Set.range s) = ⊤)
    (W V : Kernel A m e)
    (h : ∀ i, Change.extend (algebraMap A (coefficientPatch s i)) W =
      Change.extend (algebraMap A (coefficientPatch s i)) V) : W = V := by
  ext x
  constructor
  · intro hx
    refine mem_polynomialKernel_of_principal s hs V x fun i => ?_
    rw [← h i]
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  · intro hx
    refine mem_polynomialKernel_of_principal s hs W x fun i => ?_
    rw [h i]
    exact Submodule.subset_span ⟨x,hx,rfl⟩

end HilbertQuarter.QuotScheme
