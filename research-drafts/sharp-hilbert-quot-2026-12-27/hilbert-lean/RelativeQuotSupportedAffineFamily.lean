import RelativeQuotFamilyDescent
import RelativeQuotAnnihilatorNeighborhood
import RelativeQuotAffineSupportExtension
import RelativeQuotAffineRank
import RelativeQuotAffineRankConverse

/-! # A supported affine quotient gives a relative Quot family -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000

namespace HilbertQuarter.RelativeQuotRestriction

@[reassoc]
private theorem subschemeIsoOfEq_hom_ι {X : Scheme} {I J : X.IdealSheafData} (h : I = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι = I.subschemeι := by
  subst J
  simp

/-- The coefficient module on a supporting affine open gives the
pushforward sheaf on the affine test. -/
def supportedAffinePushforwardIso {A : Type} [CommRing A] {R : CommRingCat.{0}} [Algebra A R]
    (V : ModuleCat.{0} R) [Module A V] [IsScalarTower A R V]
    {X : Scheme.{0}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A))
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (M : X.Modules) (C : Set X) (hC : IsClosed C) (hinside : C ⊆ j.opensRange)
    (hzero : VanishesOn M ⟨Cᶜ, hC.isOpen_compl⟩) (e : M.restrict j ≅ tilde V) :
    (Scheme.Modules.pushforward f).obj M ≅ tilde (ModuleCat.of A V) := by
  let a : CommRingCat.of A ⟶ R := CommRingCat.ofHom (algebraMap A R)
  let L : ModuleCat.{0} (CommRingCat.of A) := ModuleCat.of A V
  let lin : L ≃ₗ[A] (ModuleCat.restrictScalars a.hom).obj V :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun r x => (algebraMap_smul R r x).symm }
  exact (Scheme.Modules.pushforward f).mapIso
      (restrictPushforwardIsoOfClosedSupport j M C hC hinside hzero ≪≫
        (Scheme.Modules.pushforward j).mapIso e) ≪≫
    (Scheme.Modules.pushforwardComp j f).app (tilde V) ≪≫
    (Scheme.Modules.pushforwardCongr hj).app (tilde V) ≪≫
    (tildeRestrictScalarsIso a V).symm ≪≫ (tilde.functor _).mapIso lin.symm.toModuleIso

/-- Local freeness of the supported pushforward recovers finite
projectivity and residue-field rank of the affine coefficient module. -/
theorem finite_projective_rank_of_supportedAffine_pushforward {A : Type} [CommRing A]
    {R : CommRingCat.{0}} [Algebra A R] (V : ModuleCat.{0} R) [Module A V]
    [IsScalarTower A R V] {X : Scheme.{0}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A))
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (M : X.Modules) (C : Set X) (hC : IsClosed C) (hinside : C ⊆ j.opensRange)
    (hzero : VanishesOn M ⟨Cᶜ, hC.isOpen_compl⟩) (e : M.restrict j ≅ tilde V)
    (n : ℕ) (h : HasLocallyFreeRank ((Scheme.Modules.pushforward f).obj M) n) :
    Module.Finite A V ∧ Module.Projective A V ∧ ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] V) = n := by
  let L : ModuleCat.{0} (CommRingCat.of A) := ModuleCat.of A V
  let g := supportedAffinePushforwardIso V j f hj M C hC hinside hzero e
  exact finite_projective_rank_of_tilde_hasLocallyFreeRank (R := CommRingCat.of A) L n (by
    intro x
    obtain ⟨W, hW, ⟨b⟩⟩ := h x
    exact ⟨W, hW, ⟨(Scheme.Modules.restrictFunctor W.ι).mapIso g.symm ≪≫ b⟩⟩)

/-- A quasicoherent module supported inside an affine open, whose restriction
has finite projective coefficients of residue-field rank `n`, has finite
annihilator support over the coefficient scheme and pushforward of rank `n`. -/
theorem isRelativeQuotFamily_of_affine_restriction {A : Type} [CommRing A]
    {R : CommRingCat.{0}} [Algebra A R] [Algebra.FiniteType A R]
    (V : ModuleCat.{0} R) [Module A V] [IsScalarTower A R V]
    [Module.Finite A V] [Module.Projective A V] (n : ℕ)
    (hrank : ∀ a : PrimeSpectrum A, Module.finrank a.asIdeal.ResidueField
      (a.asIdeal.ResidueField ⊗[A] V) = n)
    {X : Scheme.{0}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A))
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ W : X.affineOpens, Module.Finite Γ(X, W) Γ(M, W))
    (C : Set X) (hC : IsClosed C) (hinside : C ⊆ j.opensRange)
    (hzero : VanishesOn M ⟨Cᶜ, hC.isOpen_compl⟩) (e : M.restrict j ≅ tilde V) :
    IsRelativeQuotFamily f M n := by
  let I := annihilatorIdealSheaf M hM
  have hs : (I.support : Set X) ⊆ j.opensRange := by
    intro x hx
    apply hinside
    by_contra hc
    exact Set.disjoint_left.mp (annihilatorSupport_disjoint_of_vanishes M hM
      ⟨Cᶜ, hC.isOpen_compl⟩ fun _ => hzero _) hx hc
  let hS := finiteSections_restrict_openImmersion j M hM
  let v := (moduleSpecΓFunctor.mapIso e ≪≫ ((tilde.toTildeΓNatIso (R := R)).app V).symm).toLinearEquiv
  let k := annihilatorSupportι V
  have hJ : I.comap j = k.ker := by
    rw [annihilatorIdealSheaf_comap_openImmersion _ M hM hS, annihilatorIdealSheaf_eq_ker_Spec,
      v.annihilator_eq]
    rfl
  obtain ⟨b, hb⟩ := subschemeIso_of_support_subset j I hs
  let h := asIso k.toImage ≪≫ eqToIso (congrArg Scheme.IdealSheafData.subscheme hJ.symm) ≪≫ b
  have hk : h.hom ≫ I.subschemeι = k ≫ j := by
    simp only [h, Iso.trans_hom, asIso_hom, Category.assoc, hb]
    have heq := subschemeIsoOfEq_hom_ι_assoc hJ.symm j
    exact (congrArg (fun z => k.toImage ≫ z) heq).trans (k.toImage_imageι_assoc j)
  have hfinite : IsFinite (k ≫ j ≫ f) := by
    rw [hj]
    change IsFinite (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ Spec.map _)
    rw [← Spec.map_comp]
    exact AffineSheafQuotient.finite_annihilator_support A R V
  refine ⟨inferInstance, hM, ?_, ?_⟩
  · change IsFinite (I.subschemeι ≫ f)
    have hcomp : IsFinite (h.hom ≫ I.subschemeι ≫ f) := by
      rw [← Category.assoc, hk, Category.assoc]
      exact hfinite
    let _ := hcomp
    have hfin' : IsFinite (h.inv ≫ h.hom ≫ I.subschemeι ≫ f) := inferInstance
    simpa only [Iso.inv_hom_id_assoc] using hfin'
  · let L : ModuleCat.{0} (CommRingCat.of A) := ModuleCat.of A V
    let g := supportedAffinePushforwardIso V j f hj M C hC hinside hzero e
    have hL := tilde_hasLocallyFreeRank (R := CommRingCat.of A) L n (fun x => hrank x)
    intro x
    obtain ⟨W, hW, ⟨c⟩⟩ := hL x
    exact ⟨W, hW, ⟨(Scheme.Modules.restrictFunctor W.ι).mapIso g ≪≫ c⟩⟩

end HilbertQuarter.RelativeQuotRestriction
