import RelativeQuotQuasicoherentDescent
import RelativeQuotAnnihilatorDescent
import RelativeQuotAnnihilatorAffine
import RelativeQuotFiniteSections
import RelativeQuotPushforwardRank

/-! # Descending finite support and constant rank for marked quotients -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

universe u

private theorem quasicoherent_of_restrictions {X : Scheme.{u}} {I : Type u}
    (U : I → X.Opens) (hU : IsOpenCover U) (M : X.Modules)
    (N : ∀ i, (U i : Scheme).Modules) [∀ i, (N i).IsQuasicoherent]
    (e : ∀ i, M.restrict (U i).ι ≅ N i) : M.IsQuasicoherent := by
  choose c hc using hU.exists_mem
  have h (x : X) : ∃ V ∈ X.affineOpens, x ∈ V ∧ V ≤ U (c x) :=
    (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) (hc x)
  choose V hV hx hle using h
  refine SheafOfModules.QuasicoherentData.isQuasicoherent (M := M)
    { I := X, X := V, coversTop := ?_, presentation := ?_ }
  · rw [Opens.coversTop_iff]
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  · intro x
    let i := c x
    let a := X.homOfLE (hle x)
    let F := Scheme.Modules.restrictFunctor a
    have ha : a ≫ (U i).ι = (V x).ι := Scheme.homOfLE_ι _ _
    let b := (Scheme.Modules.restrictFunctorCongr ha.symm).app M ≪≫
      (Scheme.Modules.restrictFunctorComp a (U i).ι).app M ≪≫ F.mapIso (e i)
    exact presentationOver M (V x) ((affineOpenPresentation (V x) (hV x)
      ((N i).restrict a)).ofIsIso b.inv)

/-- The conditions on the target of a finite-support relative Quot family
of rank `n` over the test scheme. -/
structure IsRelativeQuotFamily {X T : Scheme.{u}} (f : X ⟶ T) (M : X.Modules)
    (n : ℕ) : Prop where
  quasiCoherent : M.IsQuasicoherent
  finiteSections : ∀ V : X.affineOpens, Module.Finite Γ(X, V) Γ(M, V)
  finiteSupport : let _ := quasiCoherent
    IsFinite ((annihilatorIdealSheaf M finiteSections).subschemeι ≫ f)
  locallyFreeRank : HasLocallyFreeRank ((Scheme.Modules.pushforward f).obj M) n

/-- Compatible relative Quot families on inverse images of a base-open cover
descend to a marked quotient whose canonical support is finite and whose
pushforward has the same locally free rank. -/
theorem gluedMarkedQuotient_isRelativeQuotFamily {X T : Scheme.{u}} (f : X ⟶ T)
    {I : Type u} (U : I → T.Opens) (hcover : IsOpenCover U) {E : X.Modules}
    [E.IsQuasicoherent] (hE : ∀ V : X.affineOpens, Module.Finite Γ(X, V) Γ(E, V))
    (N : ∀ i, (f ⁻¹ᵁ U i : X.Opens).toScheme.Modules)
    (p : ∀ i, E.restrict (f ⁻¹ᵁ U i).ι ⟶ N i) [∀ i, Epi (p i)] (n : ℕ)
    (hN : ∀ i, IsRelativeQuotFamily (f ∣_ U i) (N i) n)
    (hcompat : ∀ (i j : I) (V : X.Opens), V ≤ f ⁻¹ᵁ U i → V ≤ f ⁻¹ᵁ U j →
      ∀ x : Γ(E,V), (adjointMarkedMap (fun k => f ⁻¹ᵁ U k) N p i).app V x = 0 ↔
        (adjointMarkedMap (fun k => f ⁻¹ᵁ U k) N p j).app V x = 0) :
    IsRelativeQuotFamily f (gluedMarkedQuotient (fun i => f ⁻¹ᵁ U i) N p) n := by
  let W (i : I) := f ⁻¹ᵁ U i
  let M := gluedMarkedQuotient W N p
  let _ (i : I) : (N i).IsQuasicoherent := (hN i).quasiCoherent
  let e (i : I) : M.restrict (W i).ι ≅ N i :=
    (gluedMarkedQuotient_recovers W N p hcompat i).choose
  let _ : M.IsQuasicoherent := quasicoherent_of_restrictions W (hcover.comap ⟨f, f.continuous⟩) M N e
  have hM (V : X.affineOpens) : Module.Finite Γ(X, V) Γ(M, V) := by
    let _ := hE V
    exact finiteSections_of_quasicoherent_epi (gluedMarkedQuotientMap W N p) V
  let hres (i : I) := finiteSections_restrict_openImmersion (W i).ι M hM
  refine ⟨inferInstance, hM, finite_annihilator_of_baseCover f U hcover M hM hres ?_,
    pushforward_hasLocallyFreeRank_of_localRank f U hcover M N n (fun i => ⟨e i⟩)
      (fun i => (hN i).locallyFreeRank)⟩
  intro i
  rw [annihilatorIdealSheaf_congr (hres i) (hN i).finiteSections (e i)]
  exact (hN i).finiteSupport

end HilbertQuarter.RelativeQuotRestriction
