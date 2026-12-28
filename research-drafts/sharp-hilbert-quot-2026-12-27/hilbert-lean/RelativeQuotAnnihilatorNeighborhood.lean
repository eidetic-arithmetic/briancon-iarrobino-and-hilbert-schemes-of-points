import RelativeQuotAnnihilatorRestriction

/-! # Recovering a closed support from an open neighborhood -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

universe u

/-- The canonical annihilator support avoids every open on whose affine
subopens the module has zero sections. -/
theorem annihilatorSupport_disjoint_of_vanishes {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (W : X.Opens) (hzero : ∀ U : X.affineOpens, U.val ≤ W → Subsingleton Γ(M, U)) :
    Disjoint ((annihilatorIdealSheaf M hM).support : Set X) (W : Set X) := by
  rw [Set.disjoint_left]
  intro x hx hxW
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
  let V : X.affineOpens := ⟨U,hU⟩
  have hx' := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hxU).mp hx
  have h1 : (1 : Γ(X, U)) ∈ (annihilatorIdealSheaf M hM).ideal V :=
    Module.mem_annihilator.mpr fun s => (hzero V hUW).allEq _ _
  apply ((Scheme.mem_zeroLocus_iff X _ x).mp hx') 1 h1
  simpa only [Scheme.basicOpen_one] using hxU

/-- An open neighborhood of an ideal sheaf's support contains its entire
closed subscheme. The restriction of the subscheme to the neighborhood maps
isomorphically onto it, with the original closed immersion. -/
theorem subschemeIso_of_support_subset {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (I : X.IdealSheafData) (h : (I.support : Set X) ⊆ j.opensRange) :
    ∃ e : (I.comap j).subscheme ≅ I.subscheme,
      e.hom ≫ I.subschemeι = (I.comap j).subschemeι ≫ j := by
  let k := pullback.snd j I.subschemeι
  have hk : k.opensRange = ⊤ := by
    rw [Scheme.Hom.opensRange_pullbackSnd]
    apply top_unique
    intro x _
    apply h
    rw [← I.range_subschemeι]
    exact ⟨x,rfl⟩
  let _ : IsIso k := isIso_of_isOpenImmersion_of_opensRange_eq_top k hk
  let e := I.comapIso j ≪≫ asIso k
  refine ⟨e, ?_⟩
  change (I.comapIso j).hom ≫ pullback.snd _ _ ≫ I.subschemeι = _
  rw [← pullback.condition, I.comapIso_hom_fst_assoc]

end HilbertQuarter.RelativeQuotRestriction
