import RelativeQuotPushforwardRank
import AffineTildePullback
import PrincipalBasisDescent

/-! # Recovering affine module rank from a locally free sheaf -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

/-- A locally free rank-`n` sheaf on a spectrum supplies a basis of the same
rank on a principal neighborhood of every prime. -/
private theorem exists_principal_basis_of_tilde_hasLocallyFreeRank
    {R : CommRingCat.{0}} (M : ModuleCat.{0} R) (n : ℕ)
    (h : HasLocallyFreeRank (tilde M) n) (p : PrimeSpectrum R) :
    ∃ s : R, p ∈ PrimeSpectrum.basicOpen s ∧
      Nonempty (Module.Basis (Fin n) (Localization.Away s) (LocalizedModule.Away s M)) := by
  obtain ⟨U, hp, ⟨c⟩⟩ := h p
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp U.isOpen
  let B := CommRingCat.of (Localization.Away s)
  let a : R ⟶ B := CommRingCat.ofHom (algebraMap R B)
  let j := Spec.map a
  let _ : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway (R := R) s
  have hj : Set.range j ⊆ Set.range U.ι := by
    change Set.range (PrimeSpectrum.comap (algebraMap R B)) ⊆ Set.range U.ι
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s, U.range_ι]
    exact hsub
  let l := IsOpenImmersion.lift U.ι j hj
  let F := Scheme.Modules.restrictFunctor l
  let I := ULift.{0} (Fin n)
  let _ : PreservesColimitsOfShape (Discrete I) F :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete I) (Scheme.Modules.restrictFunctor l))
  have hl : l ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  let E : (tilde M).restrict j ≅ SheafOfModules.free I :=
    (Scheme.Modules.restrictFunctorCongr hl.symm).app (tilde M) ≪≫
    (Scheme.Modules.restrictFunctorComp l U.ι).app (tilde M) ≪≫
    F.mapIso c ≪≫ (SheafOfModules.mapFreeIso F I (Scheme.Modules.restrictUnitIso l).symm).symm
  let D := (ModuleCat.restrictScalars a.hom).obj (ModuleCat.of B B)
  let _ : Module B D := inferInstanceAs (Module B B)
  let _ : IsScalarTower R B D := IsScalarTower.of_compHom _ _ _
  let v : D ≃ₗ[B] B :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let T := ModuleCat.of B (LocalizedModule.Away s M)
  let W := ModuleCat.of B (I →₀ B)
  let eb : (ModuleCat.extendScalars a.hom).obj M ≅ T :=
    ((TensorProduct.AlgebraTensorModule.congr v (LinearEquiv.refl R M)).trans
      (LocalizedModule.isBaseChange (.powers s) M).equiv).toModuleIso
  let H : tilde T ≅ tilde W :=
    (tilde.functor B).mapIso eb.symm ≪≫ ((AffineSheaves.tildePullback a).app M).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback j).app (tilde M)).symm ≪≫ E ≪≫
    (tildeFinsupp (R := B) I).symm
  let G := moduleSpecΓFunctor (R := B)
  let Ψ := (tilde.toTildeΓNatIso (R := B)).app T ≪≫ G.mapIso H ≪≫
    ((tilde.toTildeΓNatIso (R := B)).app W).symm
  let b : Module.Basis I B (LocalizedModule.Away s M) :=
    Finsupp.basisSingleOne.map Ψ.toLinearEquiv.symm
  exact ⟨s, hs, ⟨b.reindex Equiv.ulift⟩⟩

/-- If the sheaf associated to an affine module is locally free of rank `n`,
the module is finite projective of residue-field rank `n`. -/
theorem finite_projective_rank_of_tilde_hasLocallyFreeRank
    {R : CommRingCat.{0}} (M : ModuleCat.{0} R) (n : ℕ)
    (h : HasLocallyFreeRank (tilde M) n) :
    Module.Finite R M ∧ Module.Projective R M ∧
      ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] M) = n := by
  classical
  choose s hp hb using exists_principal_basis_of_tilde_hasLocallyFreeRank M n h
  have hs : Ideal.span (Set.range s) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
    apply top_unique
    intro p _
    exact Opens.mem_iSup.mpr ⟨p, hp p⟩
  exact PrincipalKernelDescent.finite_projective_rank_of_principal_bases s n hs
    (fun p => (hb p).some)

end HilbertQuarter.RelativeQuotRestriction
