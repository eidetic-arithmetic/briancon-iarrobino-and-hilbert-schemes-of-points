import RelativeQuotAnnihilator
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Open restriction of the annihilator ideal sheaf -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

universe u

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The annihilator ideal sheaf restricts to the annihilator of the restriction
under an open immersion. -/
theorem annihilatorIdealSheaf_comap_openImmersion {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (hN : ∀ U : Y.affineOpens, Module.Finite Γ(Y, U) Γ(M.restrict j, U)) :
    (annihilatorIdealSheaf M hM).comap j = annihilatorIdealSheaf (M.restrict j) hN := by
  apply Scheme.IdealSheafData.ext
  funext U
  let I := annihilatorIdealSheaf M hM
  change (I.comap j).ideal U = Module.annihilator Γ(Y, U) Γ(M.restrict j, U)
  unfold Scheme.IdealSheafData.comap
  rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion I.subschemeι
    (pullback.fst j I.subschemeι) (pullback.snd j I.subschemeι) j
    (IsPullback.of_hasPullback j I.subschemeι) U, I.ker_subschemeι]
  change (Module.annihilator Γ(X, j ''ᵁ U) Γ(M, j ''ᵁ U)).comap (j.appIso U).inv.hom =
    Module.annihilator Γ(Y, U) Γ(M.restrict j, U)
  ext r
  simp only [Ideal.mem_comap, Module.mem_annihilator]
  let a := M.restrictAppIso j U
  constructor
  · intro h s
    apply (ConcreteCategory.bijective_of_isIso a.hom).injective
    simpa only [map_zero, a, Scheme.Modules.smul_restrictAppIso_hom_apply] using h (a.hom s)
  · intro h s
    obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso a.hom).surjective s
    simpa only [map_zero, a, Scheme.Modules.smul_restrictAppIso_hom_apply] using
      congrArg a.hom (h t)

/-- The annihilator ideal sheaf is invariant under isomorphisms of modules. -/
theorem annihilatorIdealSheaf_congr {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (hN : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(N, U)) (e : M ≅ N) :
    annihilatorIdealSheaf M hM = annihilatorIdealSheaf N hN := by
  apply Scheme.IdealSheafData.ext
  funext U
  let f := (e.hom.val.app (Opposite.op (U : X.Opens))).hom
  have hf : Function.Bijective f := ConcreteCategory.bijective_of_isIso (e.hom.app (U : X.Opens))
  exact (LinearEquiv.ofBijective f hf).annihilator_eq

end HilbertQuarter.RelativeQuotRestriction
