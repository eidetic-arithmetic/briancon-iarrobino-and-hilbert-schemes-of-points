import RelativeQuotFamilyDescent
import RelativeQuotAnnihilatorRestriction

/-! # Invariance of the relative family conditions under isomorphism -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

universe u

set_option backward.isDefEq.respectTransparency false

/-- The relative Quot family conditions are invariant under an isomorphism of targets. -/
theorem IsRelativeQuotFamily.of_iso {X T : Scheme.{u}} {f : X ⟶ T} {M N : X.Modules}
    {n : ℕ} (h : IsRelativeQuotFamily f M n) (e : M ≅ N) : IsRelativeQuotFamily f N n := by
  let _ : M.IsQuasicoherent := h.quasiCoherent
  let hN : N.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e h.quasiCoherent
  let _ : N.IsQuasicoherent := hN
  have hfinite (U : X.affineOpens) : Module.Finite Γ(X, U) Γ(N, U) := by
    let _ : Module.Finite (X.ringCatSheaf.obj.obj (Opposite.op (U : X.Opens)))
        (M.val.obj (Opposite.op (U : X.Opens))) := h.finiteSections U
    let a := (e.hom.val.app (Opposite.op (U : X.Opens))).hom
    have ha : Function.Surjective a :=
      (ConcreteCategory.bijective_of_isIso (e.hom.app (U : X.Opens))).surjective
    exact Module.Finite.of_surjective a ha
  refine ⟨hN, hfinite, ?_, ?_⟩
  · change IsFinite ((annihilatorIdealSheaf N hfinite).subschemeι ≫ f)
    rw [← annihilatorIdealSheaf_congr h.finiteSections hfinite e]
    exact h.finiteSupport
  · intro x
    obtain ⟨U, hU, ⟨a⟩⟩ := h.locallyFreeRank x
    let b := (Scheme.Modules.restrictFunctor U.ι).mapIso ((Scheme.Modules.pushforward f).mapIso e.symm)
    exact ⟨U, hU, ⟨b ≪≫ a⟩⟩

end HilbertQuarter.RelativeQuotRestriction
