import RelativeQuotPushforwardRank
import AffineTildePullback
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # The locally free rank of an affine quotient family -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction


/-- A finite projective module of constant residue-field rank `n` defines
a sheaf of locally free rank `n` on the affine scheme. -/
theorem tilde_hasLocallyFreeRank {R : CommRingCat.{0}} (M : ModuleCat.{0} R)
    [Module.Finite R M] [Module.Projective R M] (n : ℕ)
    (h : ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] M) = n) :
    HasLocallyFreeRank (tilde M) n := by
  intro p
  let _ : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  let S := p.asIdeal.primeCompl
  let Rₚ := Localization.AtPrime p.asIdeal
  let Mₚ := LocalizedModule S M
  let _ : Module.Finite Rₚ Mₚ := Module.Finite.of_isLocalizedModule S (Rₚ := Rₚ)
    (LocalizedModule.mkLinearMap S M)
  let _ : Module.Free Rₚ Mₚ := Module.free_of_flat_of_isLocalRing
  have hp : Module.finrank Rₚ Mₚ = n := (Module.rankAtStalk_eq p).trans (h p)
  let b := (Module.finBasis Rₚ Mₚ).reindex ((finCongr hp).trans Equiv.ulift.symm)
  obtain ⟨s, hs, c, _⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers S
    (LocalizedModule.mkLinearMap S M) Rₚ b
  let B := CommRingCat.of (Localization.Away s)
  let a : R ⟶ B := CommRingCat.ofHom (algebraMap R B)
  let j := Spec.map a
  let _ : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway (R := R) s
  have hU : (j.opensRange : Set (Spec R)) = (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
  have hj : p ∈ j.opensRange := by
    change p ∈ (j.opensRange : Set (Spec R))
    rw [hU]
    exact hs
  refine ⟨j.opensRange, hj, ⟨freeOnOpensRange j (tilde M) _ ?_⟩⟩
  let D := (ModuleCat.restrictScalars a.hom).obj (ModuleCat.of B B)
  let _ : Module B D := inferInstanceAs (Module B B)
  let _ : IsScalarTower R B D := IsScalarTower.of_compHom _ _ _
  let v : D ≃ₗ[B] B :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let e : (ModuleCat.extendScalars a.hom).obj M ≅ ModuleCat.of B (LocalizedModule.Away s M) :=
    ((TensorProduct.AlgebraTensorModule.congr v (LinearEquiv.refl R M)).trans
      (LocalizedModule.isBaseChange (.powers s) M).equiv).toModuleIso
  exact ((Scheme.Modules.restrictFunctorIsoPullback j).app (tilde M)) ≪≫
    (AffineSheaves.tildePullback a).app M ≪≫
    (tilde.functor B).mapIso (e ≪≫ c.repr.toModuleIso) ≪≫ tildeFinsupp _

end HilbertQuarter.RelativeQuotRestriction
