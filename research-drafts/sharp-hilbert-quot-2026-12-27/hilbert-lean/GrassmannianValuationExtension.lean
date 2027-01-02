/-
The saturation argument is adapted from Tau Ceti's RingTheory/Grassmannian/ValuationRing.lean
at 889d196cf3a0de6adc10f4af973ade7627be7052.
Copyright (c) 2026 The Tau Ceti contributors.
Released under the Apache 2.0 license in LICENSE.TauCeti.
-/
import GrassmannianBaseChangeSpan
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Extension of a Grassmannian point over a valuation ring -/

noncomputable section
open Module LinearMap TensorProduct TensorProduct.AlgebraTensorModule

namespace HilbertQuarter

variable {K V F M : Type} [Field K] [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra K V] [Algebra K F] [Algebra V F] [IsScalarTower K V F]
    [IsFractionRing V F] [AddCommGroup M] [Module K M] {r : ℕ}

private abbrev coefficientExtension : V ⊗[K] M →ₗ[V] F ⊗[K] M :=
  AlgebraTensorModule.rTensor K M (Algebra.linearMap V F)

private def valuationSaturation (N : Grassmannian F (F ⊗[K] M) r) :
    Submodule V (V ⊗[K] M) :=
  (N.toSubmodule.restrictScalars V).comap coefficientExtension

omit [IsDomain V] [ValuationRing V] [IsFractionRing V F] in
private theorem ker_baseChangeMkQ_eq_span (W : Submodule V (V ⊗[K] M)) :
    (Grassmannian.baseChangeMkQ F W).ker =
      Submodule.span F (coefficientExtension '' (W : Set (V ⊗[K] M))) := by
  let E := cancelBaseChange K V F F M
  have hker : (W.mkQ.baseChange F).ker = W.baseChange F := by
    ext x
    change x ∈ (W.mkQ.lTensor F).ker ↔ x ∈ (W.subtype.lTensor F).range
    rw [lTensor_mkQ]
  have hE (x : V ⊗[K] M) : E ((1 : F) ⊗ₜ[V] x) = coefficientExtension x := by
    induction x using TensorProduct.inductionOn <;>
      simp_all [E, cancelBaseChange_tmul, Algebra.smul_def, coefficientExtension, TensorProduct.tmul_add]
  rw [Grassmannian.baseChangeMkQ, LinearMap.ker_comp, hker]
  change (W.baseChange F).comap E.symm.toLinearMap = _
  rw [← Submodule.map_equiv_eq_comap_symm E, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  rw [Submodule.map_coe, Set.image_image]
  exact congrArg (fun u => u '' (W : Set (V ⊗[K] M))) (funext hE)

omit [IsDomain V] [ValuationRing V] in
private theorem valuationSaturation_localizes (N : Grassmannian F (F ⊗[K] M) r) :
    (Grassmannian.baseChangeMkQ F (valuationSaturation (V := V) N)).ker = N.toSubmodule := by
  rw [ker_baseChangeMkQ_eq_span]
  simpa only [valuationSaturation, Submodule.localized'_eq_span] using
    (Submodule.localized'gi F (nonZeroDivisors V) (coefficientExtension (K := K) (M := M))).l_u_eq N.toSubmodule

omit [IsDomain V] [ValuationRing V] in
private theorem valuationSaturation_torsion_eq_bot (N : Grassmannian F (F ⊗[K] M) r) :
    Submodule.torsion V ((V ⊗[K] M) ⧸ valuationSaturation (V := V) N) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun q hq => ?_
  obtain ⟨⟨a, ha⟩, haq⟩ := (Submodule.mem_torsion_iff q).mp hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at haq
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change coefficientExtension x ∈ N.toSubmodule
  have hx : (⟨a, ha⟩ : nonZeroDivisors V) • coefficientExtension x ∈ N.toSubmodule := by
    change coefficientExtension (a • x) ∈ N.toSubmodule at haq
    rw [map_smul] at haq
    exact haq
  exact (IsLocalization.smul_mem_iff (S := nonZeroDivisors V)
    (s := ⟨a, ha⟩) (N' := N.toSubmodule)).mp hx

/-- A point over the fraction field of a valuation ring extends to the
valuation ring by taking the saturated inverse image of its relation plane. -/
theorem grassmannian_exists_valuationExtension [Module.Finite V (V ⊗[K] M)]
    (N : Grassmannian F (F ⊗[K] M) r) :
    ∃ P : Grassmannian V (V ⊗[K] M) r,
      Grassmannian.map (IsScalarTower.toAlgHom K V F) P = N := by
  let W := valuationSaturation (V := V) N
  let Q := (V ⊗[K] M) ⧸ W
  let : Module.Flat V Q :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr (valuationSaturation_torsion_eq_bot N)
  let : Module.Free V Q := Module.free_of_flat_of_isLocalRing
  let E : ((F ⊗[K] M) ⧸ N.toSubmodule) ≃ₗ[F] F ⊗[V] Q :=
    Submodule.quotEquivOfEq _ _ (valuationSaturation_localizes N).symm ≪≫ₗ
      Grassmannian.baseChangeMkQEquiv W
  have hr (p : PrimeSpectrum V) : rankAtStalk (R := V) Q p = r := by
    let p₀ : PrimeSpectrum F := ⟨⊥, Ideal.isPrime_bot⟩
    have hconst : rankAtStalk (R := V) Q p = rankAtStalk (R := V) Q
        (PrimeSpectrum.comap (algebraMap V F) p₀) := by simp
    rw [hconst, ← rankAtStalk_baseChange, ← rankAtStalk_eq_of_equiv E]
    exact N.rankAtStalk_eq p₀
  refine ⟨{ toSubmodule := W
            finite_quotient := inferInstance
            projective_quotient := inferInstance
            rankAtStalk_eq := hr }, ?_⟩
  apply Grassmannian.ext
  rw [grassmannianMap_span]
  have hcoeff : ⇑((IsScalarTower.toAlgHom K V F).toLinearMap.rTensor M) =
      ⇑(coefficientExtension (K := K) (V := V) (F := F) (M := M)) := by
    funext x
    induction x using TensorProduct.inductionOn <;> simp_all [coefficientExtension]
  change Submodule.span F (((IsScalarTower.toAlgHom K V F).toLinearMap.rTensor M) ''
    (W : Set (V ⊗[K] M))) = _
  rw [hcoeff, ← ker_baseChangeMkQ_eq_span]
  exact valuationSaturation_localizes N

end HilbertQuarter
