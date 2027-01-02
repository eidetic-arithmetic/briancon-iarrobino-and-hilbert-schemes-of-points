import RelativeQuotFamilyDescent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # Restriction of relative Quot families to open tests -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

universe u

set_option backward.isDefEq.respectTransparency false

private theorem hasLocallyFreeRank_of_iso {T : Scheme.{u}} {M N : T.Modules}
    (e : M ≅ N) {n : ℕ} (hN : HasLocallyFreeRank N n) :
    HasLocallyFreeRank M n := by
  intro x
  obtain ⟨U, hx, ⟨a⟩⟩ := hN x
  exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ a⟩⟩

/-- Pullback of a sheaf locally free of rank `n` has the same locally free rank. -/
theorem hasLocallyFreeRank_pullback {S T : Scheme.{u}} (j : S ⟶ T)
    (M : T.Modules) {n : ℕ} (h : HasLocallyFreeRank M n) :
    HasLocallyFreeRank ((Scheme.Modules.pullback j).obj M) n := by
  intro x
  obtain ⟨U, hx, ⟨a⟩⟩ := h (j x)
  let V := j ⁻¹ᵁ U
  let k := j ∣_ U
  let F := Scheme.Modules.pullback k
  let N := (Scheme.Modules.pullback j).obj M
  refine ⟨V, hx, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback V.ι).app N ≪≫
    (Scheme.Modules.pullbackComp V.ι j).app M ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι j U).symm).app M ≪≫
    ((Scheme.Modules.pullbackComp k U.ι).app M).symm ≪≫
    F.mapIso (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫ a) ≪≫
    SheafOfModules.pullbackObjFreeIso k.toRingCatSheafHom (ULift.{u} (Fin n))

/-- Relative Quot family conditions restrict to inverse images of opens
of the test scheme. -/
theorem IsRelativeQuotFamily.restrict {X T : Scheme.{u}} {f : X ⟶ T}
    {M : X.Modules} {n : ℕ} (h : IsRelativeQuotFamily f M n) (U : T.Opens) :
    IsRelativeQuotFamily (f ∣_ U) (M.restrict (f ⁻¹ᵁ U).ι) n := by
  let j := (f ⁻¹ᵁ U).ι
  let _ : M.IsQuasicoherent := h.quasiCoherent
  let N := M.restrict j
  let hN := finiteSections_restrict_openImmersion j M h.finiteSections
  refine ⟨inferInstance, hN, ?_, ?_⟩
  · let I := annihilatorIdealSheaf M h.finiteSections
    change IsFinite ((annihilatorIdealSheaf N hN).subschemeι ≫ f ∣_ U)
    rw [← annihilatorIdealSheaf_comap_openImmersion j M h.finiteSections hN]
    let H := (IsPullback.of_hasPullback j I.subschemeι).paste_horiz
      (isPullback_morphismRestrict f U)
    let g := pullback.fst j I.subschemeι ≫ f ∣_ U
    let _ : IsFinite g :=
      IsZariskiLocalAtTarget.of_isPullback (P := @IsFinite) H.flip h.finiteSupport
    have hcomp : IsFinite ((I.comapIso j).hom ≫ g) := inferInstance
    simpa only [g, Scheme.IdealSheafData.comapIso_hom_fst_assoc] using hcomp
  · let P := (Scheme.Modules.pushforward f).obj M
    let a := (restrictPushforward f U).app M
    let b := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app P
    exact hasLocallyFreeRank_of_iso (a.symm ≪≫ b) (hasLocallyFreeRank_pullback U.ι P h.locallyFreeRank)

end HilbertQuarter.RelativeQuotRestriction
