import SmoothJets
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Stalk

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace HilbertQuarter.SmoothJets

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}}

local notation "SpecK" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

/-- The scalar map on an affine open of a scheme over a field. -/
noncomputable def openScalars (f : X ⟶ SpecK) (V : X.Opens) : K →+* Γ(X, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V (by simp)).hom

/-- The scalar map on the local ring of a scheme over a field. -/
noncomputable def stalkScalars (f : X ⟶ SpecK) (z : X) : K →+* X.presheaf.stalk z :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ z trivial).hom

private theorem openScalars_standardSmooth (f : X ⟶ SpecK) (r : ℕ)
    [SmoothOfRelativeDimension r f] (z : X) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : z ∈ V),
      (openScalars f V).IsStandardSmoothOfRelativeDimension r := by
  obtain ⟨U, hU, V, hV, hz, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := r) (f := f) z
  have htop : U = ⊤ := top_le_iff.mp (by
    intro t _
    have he : t = f z := Subsingleton.elim _ _
    simpa [he] using e hz)
  subst U
  refine ⟨V, hV, hz, ?_⟩
  have hΓ := RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  exact (show _ from h.comp hΓ)

/-- The stalk modulo its maximal ideal to order `n` at a rational point of a smooth
scheme. The scalars are induced by the given morphism to the spectrum of the field. -/
theorem smooth_stalk_jet (f : X ⟶ SpecK) (r : ℕ) [SmoothOfRelativeDimension r f]
    (s : SpecK ⟶ X) (hs : s ≫ f = 𝟙 SpecK) {n : ℕ} (hn : 0 < n) :
    letI := (stalkScalars f (s o)).toAlgebra
    Nonempty ((X.presheaf.stalk (s o) ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk (s o)) ^ n)
      ≃ₐ[K] (MvPolynomial (Fin r) K ⧸ MvPolynomial.idealOfVars (Fin r) K ^ n)) := by
  let : Algebra K (X.presheaf.stalk (s o)) := (stalkScalars f (s o)).toAlgebra
  obtain ⟨V, hV, hz, h⟩ := openScalars_standardSmooth f r (s o)
  let : Algebra K Γ(X, V) := (openScalars f V).toAlgebra
  let : Algebra.IsStandardSmoothOfRelativeDimension r K Γ(X, V) := h.toAlgebra
  have hSV : (⊤ : (SpecK).Opens) ≤ s ⁻¹ᵁ V := by
    intro t _
    have he : t = o := Subsingleton.elim _ _
    change s t ∈ V
    rw [he]
    exact hz
  let xring := (s.appLE V ⊤ hSV ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom
  have hcontract : (xring.comp (openScalars f V)) = RingHom.id K := by
    have he : ∀ g : SpecK ⟶ SpecK, g = 𝟙 _ → g.appLE ⊤ ⊤ (by simp) = 𝟙 _ := by
      intro g hg
      subst g
      simp [Scheme.Hom.appLE]
    have hc : f.appLE ⊤ V (by simp) ≫ s.appLE V ⊤ hSV = 𝟙 _ :=
      (Scheme.Hom.appLE_comp_appLE s f ⊤ V ⊤ (by simp) hSV).trans (he (s ≫ f) hs)
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (f.appLE ⊤ V (by simp) ≫ s.appLE V ⊤ hSV) ≫
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom = _
    rw [hc]
    simp
  let x : Γ(X, V) →ₐ[K] K := ⟨xring, DFunLike.congr_fun hcontract⟩
  have hprime : (hV.primeIdealOf ⟨s o, hz⟩).asIdeal = RingHom.ker x.toRingHom := by
    have hp := IsAffineOpen.comap_primeIdealOf_appLE V hV ⊤
      (isAffineOpen_top (SpecK)) hSV (x := o) (by trivial)
    rw [← congrArg PrimeSpectrum.asIdeal hp]
    change Ideal.comap (s.appLE V ⊤ hSV).hom _ = _
    have hbot : ((isAffineOpen_top SpecK).primeIdealOf ⟨o, by trivial⟩).asIdeal = ⊥ := by
      let E := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
      let : Subsingleton (PrimeSpectrum Γ(SpecK, ⊤)) :=
        (PrimeSpectrum.comap_injective_of_surjective E.symm.toRingHom E.symm.surjective).subsingleton
      have he : (isAffineOpen_top SpecK).primeIdealOf ⟨o, by trivial⟩ =
          PrimeSpectrum.comap E.toRingHom o := Subsingleton.elim _ _
      have hzero : (o).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
      rw [he]
      change Ideal.comap E.toRingHom (o).asIdeal = _
      rw [hzero, ← RingHom.ker_eq_comap_bot]
      exact RingHom.ker_coe_equiv E
    rw [hbot, ← RingHom.ker_eq_comap_bot, ← RingHom.ker_equiv_comp
      (s.appLE V ⊤ hSV).hom (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv]
    rfl
  let : Algebra Γ(X, V) (X.presheaf.stalk (s o)) :=
    X.presheaf.algebra_section_stalk ⟨s o, hz⟩
  let : (RingHom.ker x.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective x.toRingHom
      (fun a => ⟨algebraMap K Γ(X, V) a, x.commutes a⟩)
  let : IsLocalization.AtPrime (X.presheaf.stalk (s o)) (RingHom.ker x.toRingHom) := by
    have he : (RingHom.ker x.toRingHom).primeCompl =
        (hV.primeIdealOf ⟨s o, hz⟩).asIdeal.primeCompl := by
      ext a
      simp [hprime]
    change IsLocalization (RingHom.ker x.toRingHom).primeCompl _
    rw [he]
    exact hV.isLocalization_stalk ⟨s o, hz⟩
  let : IsScalarTower K Γ(X, V) (X.presheaf.stalk (s o)) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext a
      change (X.presheaf.germ ⊤ (s o) trivial)
          (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a)) =
        (X.presheaf.germ V (s o) hz) (f.appLE ⊤ V _ ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a))
      exact (X.presheaf.germ_res_apply (homOfLE (show V ≤ ⊤ from le_top)) (s o) hz _).symm)
  let e := (IsLocalization.AtPrime.equivQuotMaximalIdealPow (RingHom.ker x.toRingHom)
    (X.presheaf.stalk (s o)) n).restrictScalars K
  obtain ⟨E⟩ := standardSmooth_jet r x hn
  exact ⟨e.symm.trans E⟩

/-- The finite local neighborhood as a scheme. -/
noncomputable abbrev neighborhood (X : Scheme.{u}) (z : X) (n : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (X.presheaf.stalk z ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk z) ^ n))

/-- The natural map from a finite local neighborhood to the original scheme. -/
noncomputable def neighborhoodMap (X : Scheme.{u}) (z : X) (n : ℕ) :
    neighborhood X z n ⟶ X :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ X.fromSpecStalk z

@[simp] theorem neighborhoodMap_apply {z : X} {n : ℕ} (hn : 0 < n)
    (t : neighborhood X z n) : neighborhoodMap X z n t = z := by
  rw [neighborhoodMap, Scheme.Hom.comp_apply]
  have hq : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (X.presheaf.stalk z) ^ n)))) t =
        IsLocalRing.closedPoint (X.presheaf.stalk z) := by
    apply PrimeSpectrum.ext
    rw [Spec.map_apply]
    let Q := PrimeSpectrum.comap (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (X.presheaf.stalk z) ^ n)) t
    change Q.asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk z)
    refine (IsLocalRing.maximalIdeal.isMaximal _).eq_of_le Q.isPrime.ne_top' ?_ |>.symm
    intro a ha
    refine (Q.isPrime.pow_mem_iff_mem n hn).mp ?_
    change (Ideal.Quotient.mk _) (a ^ n) ∈ (t : PrimeSpectrum _).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]
    exact Submodule.zero_mem _
  rw [hq, Scheme.fromSpecStalk_closedPoint]

/-- The finite local neighborhood of a rational smooth point is isomorphic as a
scheme to the spectrum of the truncated polynomial algebra. -/
theorem smooth_neighborhood_iso (f : X ⟶ SpecK) (r : ℕ) [SmoothOfRelativeDimension r f]
    (s : SpecK ⟶ X) (hs : s ≫ f = 𝟙 SpecK) {n : ℕ} (hn : 0 < n) :
    Nonempty (neighborhood X (s o) n ≅
      Spec (CommRingCat.of
        (MvPolynomial (Fin r) K ⧸ MvPolynomial.idealOfVars (Fin r) K ^ n))) := by
  let : Algebra K (X.presheaf.stalk (s o)) := (stalkScalars f (s o)).toAlgebra
  obtain ⟨E⟩ := smooth_stalk_jet f r s hs hn
  exact ⟨Scheme.Spec.mapIso E.toRingEquiv.symm.toCommRingCatIso.op⟩

end HilbertQuarter.SmoothJets
