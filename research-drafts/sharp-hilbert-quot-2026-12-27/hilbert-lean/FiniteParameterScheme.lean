import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! # Scheme maps from a principal open of a parameter space -/

noncomputable section
open scoped Classical BigOperators
open Algebra CategoryTheory AlgebraicGeometry

namespace HilbertQuarter

/-- A map from a finite type algebra into a parameter fraction field is
defined over one principal open of the parameter ring. The lift has
exactly the original kernel. -/
theorem finiteType_fractionField_factors_away_with_lift
    {K R S : Type} [Field K] [CommRing R] [CommRing S] [IsDomain S]
    [Algebra K R] [Algebra K S] [Algebra.FiniteType K R]
    (f : R →ₐ[K] FractionRing S) :
    ∃ a : S, a ≠ 0 ∧
      ∃ g : R →ₐ[K] Localization.Away a,
        RingHom.ker g.toRingHom = RingHom.ker f.toRingHom ∧
        ∃ j : Localization.Away a →ₐ[K] FractionRing S,
          Function.Injective j ∧
          (∀ s : S, j (algebraMap S (Localization.Away a) s) = algebraMap S (FractionRing S) s) ∧
          j.comp g = f := by
  let F := FractionRing S
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType K R).out
  choose p hp using (fun i : t =>
    IsLocalization.surj (nonZeroDivisors S) (f i.val))
  let a := ∏ i : t, (p i).2.val
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    nonZeroDivisors.coe_ne_zero (p i).2
  let A := Localization.Away a
  let k : S →ₐ[K] F := IsScalarTower.toAlgHom K S F
  have hk : IsUnit (k a) :=
    isUnit_iff_ne_zero.mpr fun h => ha ((IsFractionRing.injective S F) (h.trans (map_zero k).symm))
  let j : A →ₐ[K] F := IsLocalization.Away.liftAlgHom a hk
  have hjs (s : S) : j (algebraMap S A s) = algebraMap S F s :=
    IsLocalization.Away.lift_eq a hk s
  have hj : Function.Injective j := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers a) A j.toRingHom
    intro s hs
    change j (algebraMap S A s) = 0 at hs
    rw [hjs] at hs
    rw [show s = 0 from (IsFractionRing.injective S F) (hs.trans (map_zero _).symm), map_zero]
  have hg : ∀ x : R, f x ∈ j.range := by
    have hh : Algebra.adjoin K (↑t : Set R) ≤ j.range.comap f := by
      apply Algebra.adjoin_le
      intro r hr
      let i : t := ⟨r, hr⟩
      have hi : (p i).2.val ∣ a := Finset.dvd_prod_of_mem (fun i : t => (p i).2.val) (Finset.mem_univ i)
      obtain ⟨u, hu⟩ := IsLocalization.Away.isUnit_of_dvd (S := A) a hi
      apply j.mem_range.mpr
      refine ⟨algebraMap S A (p i).1 * ↑u⁻¹, ?_⟩
      have hd : algebraMap S F (p i).2.val ≠ 0 := fun h =>
        nonZeroDivisors.coe_ne_zero (p i).2 ((IsFractionRing.injective S F) (h.trans (map_zero _).symm))
      have huinv : j (↑u⁻¹ : A) * algebraMap S F (p i).2.val = 1 := by
        calc
          _ = j ((↑u⁻¹ : A) * algebraMap S A (p i).2.val) := by rw [map_mul, hjs]
          _ = 1 := by rw [← hu, Units.inv_mul, map_one]
      apply mul_right_cancel₀ hd
      rw [map_mul, hjs, mul_assoc, huinv, mul_one]
      exact (hp i).symm
    rw [ht] at hh
    exact fun r => hh (show r ∈ (⊤ : Subalgebra K R) from trivial)
  let g := (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (f.codRestrict j.range hg)
  have hgf (r : R) : j (g r) = f r := by
    change ((AlgEquiv.ofInjective j hj) ((AlgEquiv.ofInjective j hj).symm ⟨f r, hg r⟩)).val = f r
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨a, ha, g, ?_, j, hj, hjs, AlgHom.ext hgf⟩
  ext r
  simp only [RingHom.mem_ker]
  change g r = 0 ↔ f r = 0
  rw [← hgf r, map_eq_zero_iff j hj]

/-- The lift over a principal open has the same kernel as the fraction-field point. -/
theorem finiteType_fractionField_factors_away
    {K R S : Type} [Field K] [CommRing R] [CommRing S] [IsDomain S]
    [Algebra K R] [Algebra K S] [Algebra.FiniteType K R]
    (f : R →ₐ[K] FractionRing S) :
    ∃ a : S, a ≠ 0 ∧
      ∃ g : R →ₐ[K] Localization.Away a,
        RingHom.ker g.toRingHom = RingHom.ker f.toRingHom := by
  obtain ⟨a, ha, g, hk, _⟩ := finiteType_fractionField_factors_away_with_lift f
  exact ⟨a, ha, g, hk⟩

/-- The principal-open parameter scheme maps dominantly to the prime
evaluation closure. -/
theorem finiteType_fractionField_dominant_closure_with_lift
    {K R S : Type} [Field K] [CommRing R] [CommRing S] [IsDomain S]
    [Algebra K R] [Algebra K S] [Algebra.FiniteType K R]
    (f : R →ₐ[K] FractionRing S) :
    ∃ a : S, a ≠ 0 ∧
      ∃ g : R ⧸ RingHom.ker f.toRingHom →ₐ[K] Localization.Away a,
        Function.Injective g ∧
        DenseRange (Spec.map (CommRingCat.ofHom g.toRingHom)) ∧
        ∃ j : Localization.Away a →ₐ[K] FractionRing S,
          Function.Injective j ∧
          (∀ s : S, j (algebraMap S (Localization.Away a) s) = algebraMap S (FractionRing S) s) ∧
          (j.comp g).comp (Ideal.Quotient.mkₐ K (RingHom.ker f.toRingHom)) = f := by
  obtain ⟨a, ha, g, hk, j, hj, hjs, hgf⟩ := finiteType_fractionField_factors_away_with_lift f
  let P := RingHom.ker f.toRingHom
  let G := Ideal.Quotient.liftₐ P g fun r hr => RingHom.mem_ker.mp (hk.symm ▸ hr)
  have hG : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change r ∈ RingHom.ker f.toRingHom
    rw [← hk]
    exact RingHom.mem_ker.mpr hx
  refine ⟨a, ha, G, hG, ?_, j, hj, hjs, ?_⟩
  · change DenseRange (PrimeSpectrum.comap G.toRingHom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      ((RingHom.injective_iff_ker_eq_bot G.toRingHom).mp hG)]
    exact bot_le
  · apply AlgHom.ext
    intro r
    exact DFunLike.congr_fun hgf r

/-- The principal-open parameter scheme maps dominantly to the prime
evaluation closure. -/
theorem finiteType_fractionField_dominant_closure
    {K R S : Type} [Field K] [CommRing R] [CommRing S] [IsDomain S]
    [Algebra K R] [Algebra K S] [Algebra.FiniteType K R]
    (f : R →ₐ[K] FractionRing S) :
    ∃ a : S, a ≠ 0 ∧
      ∃ g : R ⧸ RingHom.ker f.toRingHom →ₐ[K] Localization.Away a,
        Function.Injective g ∧
        DenseRange (Spec.map (CommRingCat.ofHom g.toRingHom)) := by
  obtain ⟨a, ha, g, hg, hdense, _⟩ := finiteType_fractionField_dominant_closure_with_lift f
  exact ⟨a, ha, g, hg, hdense⟩

end HilbertQuarter
