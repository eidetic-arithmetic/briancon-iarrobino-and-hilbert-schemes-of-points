import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Finiteness.Projective

noncomputable section
open scoped TensorProduct
open LocalizedModule TensorProduct

namespace HilbertQuarter.AffineSheafQuotient

section Local

variable {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module.Finite R N]

/-- Fiberwise surjectivity of a list of candidate generators gives
surjectivity on the local ring. -/
theorem surjective_of_residueField_baseChange (f : M →ₗ[R] N)
    (h : Function.Surjective (f.lTensor (IsLocalRing.ResidueField R))) :
    Function.Surjective f := by
  let k := IsLocalRing.ResidueField R
  let I := IsLocalRing.maximalIdeal R
  apply f.surjective_of_surjective_comp_mkQ I
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
  intro y
  let E := TensorProduct.quotTensorEquivQuotSMul N I
  obtain ⟨z, hz⟩ := h (E.symm y)
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective R M k IsLocalRing.residue_surjective z
  refine ⟨x, ?_⟩
  have hq := congrArg E hz
  rw [LinearEquiv.apply_symm_apply] at hq
  change TensorProduct.quotTensorEquivQuotSMul N I (Ideal.Quotient.mk I 1 ⊗ₜ[R] f x) = y at hq
  change (Submodule.Quotient.mk (f x) : N ⧸ (I • (⊤ : Submodule R N))) = y
  simpa only [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul] using hq

end Local

section Localization

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.Finite R M] [Module.Finite R N]
    [Module.Projective R M] [Module.Projective R N]

omit [Module.Finite R M] [Module.Finite R N] [Module.Projective R M] [Module.Projective R N] in
private theorem localizedMap_tensor (U : Submonoid R) (f : M →ₗ[R] N) :
    (LocalizedModule.equivTensorProduct U N) ∘ map U f =
      f.baseChange (Localization U) ∘ LocalizedModule.equivTensorProduct U M := by
  funext x
  induction x using LocalizedModule.induction_on with
  | _ m s => simp [Function.comp_apply]

omit [Module.Finite R M] [Module.Projective R M] [Module.Projective R N] in
/-- Base change to the localization at a prime is surjective if base
change to its residue field is surjective. -/
theorem atPrime_surjective_of_residueField (p : PrimeSpectrum R) (f : M →ₗ[R] N)
    (h : Function.Surjective (f.baseChange p.asIdeal.ResidueField)) :
    Function.Surjective (map p.asIdeal.primeCompl f) := by
  let A := Localization.AtPrime p.asIdeal
  let k := p.asIdeal.ResidueField
  let F := f.baseChange A
  let E := AlgebraTensorModule.cancelBaseChange R A k k M
  let G := AlgebraTensorModule.cancelBaseChange R A k k N
  have hc : f.baseChange k ∘ E = G ∘ F.lTensor k := by
    funext s
    induction s using TensorProduct.inductionOn with
    | add s t hs ht => simp only [Function.comp_apply, map_add] at hs ht ⊢; rw [hs,ht]
    | tmul b x =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [Function.comp_apply, TensorProduct.tmul_add, map_add] at hx hy ⊢
        rw [hx,hy]
      | tmul a m => simp [E,G,F]
  have hf : Function.Surjective F :=
    surjective_of_residueField_baseChange F
      (Function.Surjective.of_comp_iff' G.bijective _ |>.mp (hc ▸ h.comp E.surjective))
  have he := localizedMap_tensor p.asIdeal.primeCompl f
  exact Function.Surjective.of_comp_iff' (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl N).bijective _
    |>.mp (he.symm ▸ hf.comp (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M).surjective)

/-- A prescribed map between finite projective modules of equal ranks that
spans one fiber is an isomorphism on a principal neighborhood of that fiber. -/
theorem exists_away_bijective_of_residueField (p : PrimeSpectrum R) (f : M →ₗ[R] N)
    (hrank : ∀ x : PrimeSpectrum R, Module.rankAtStalk M x = Module.rankAtStalk N x)
    (h : Function.Surjective (f.baseChange p.asIdeal.ResidueField)) :
    ∃ a ∉ p.asIdeal, Function.Bijective (f.baseChange (Localization.Away a)) := by
  obtain ⟨a, ha, hs⟩ := Module.exists_localizedMap_away_surjective_of_localizedMap_atPrime_surjective
    p.asIdeal f (atPrime_surjective_of_residueField p f h)
  have hr (m : PrimeSpectrum (Localization.Away a)) :
      Module.rankAtStalk (LocalizedModule.Away a M) m =
        Module.rankAtStalk (LocalizedModule.Away a N) m := by
    rw [Module.rankAtStalk_isBaseChange (isBaseChange (Submonoid.powers a) M),
      Module.rankAtStalk_isBaseChange (isBaseChange (Submonoid.powers a) N)]
    exact hrank _
  have hb : Function.Bijective (map (Submonoid.powers a) f) := by
    apply bijective_of_localized_maximal
    intro m hm
    let : Module.Free (Localization.AtPrime m) (LocalizedModule.AtPrime m (LocalizedModule.Away a M)) :=
      Module.free_of_flat_of_isLocalRing
    let : Module.Free (Localization.AtPrime m) (LocalizedModule.AtPrime m (LocalizedModule.Away a N)) :=
      Module.free_of_flat_of_isLocalRing
    exact OrzechProperty.bijective_of_surjective_of_finrank_le _
      (map_surjective m.primeCompl _ hs) (hr ⟨m, hm.isPrime⟩).le
  have he := localizedMap_tensor (Submonoid.powers a) f
  refine ⟨a, ha, (equivTensorProduct (Submonoid.powers a) M).bijective.of_comp_iff _ |>.mp ?_⟩
  exact he ▸ (equivTensorProduct (Submonoid.powers a) N).bijective.comp hb

end Localization
end HilbertQuarter.AffineSheafQuotient
