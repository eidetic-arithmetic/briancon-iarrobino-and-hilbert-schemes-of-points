import RelativeQuotAnnihilatorRestriction
import RelativeQuotRestriction

/-! # Vanishing away from the canonical annihilator support -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A quasicoherent target with finite affine sections vanishes off its
canonical scheme-theoretic support. -/
theorem vanishesOn_compl_annihilatorSupport {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) :
    VanishesOn M ⟨((annihilatorIdealSheaf M hM).support : Set X)ᶜ,
      (annihilatorIdealSheaf M hM).support.isClosed.isOpen_compl⟩ := by
  let I := annihilatorIdealSheaf M hM
  let W : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  have hzero (U : X.affineOpens) (hU : U.val ≤ W) : Subsingleton Γ(M, U) := by
    have htop : I.ideal U = ⊤ := by
      have hs : U.val ≤ ⨆ a : I.ideal U, X.basicOpen (a : Γ(X, U)) := by
        intro x hx
        have hns : x ∉ I.support := hU hx
        have hnz : x ∉ X.zeroLocus (U := U.val) (I.ideal U : Set Γ(X, U)) :=
          fun hz => hns ((Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hx).mpr hz)
        rw [Scheme.mem_zeroLocus_iff] at hnz
        push Not at hnz
        obtain ⟨r, hr, hxr⟩ := hnz
        exact Opens.mem_iSup.mpr ⟨⟨r, hr⟩, hxr⟩
      simpa only [Ideal.span_eq] using U.property.self_le_iSup_basicOpen_iff.mp hs
    have hone : (1 : Γ(X, U)) ∈ Module.annihilator Γ(X, U) Γ(M, U) := by
      change (1 : Γ(X, U)) ∈ I.ideal U
      rw [htop]
      exact Submodule.mem_top
    have hz (z : Γ(M, U)) : z = 0 :=
      (one_smul Γ(X, U) z).symm.trans ((Module.mem_annihilator.mp hone) z)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  change VanishesOn M W
  intro V hV
  refine ⟨fun x y => M.isSheaf.section_ext ?_⟩
  intro z hz
  obtain ⟨U, hU, hzU, hUV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hz
  exact ⟨U, hUV, hzU, (hzero ⟨U, hU⟩ (hUV.trans hV)).allEq _ _⟩

end HilbertQuarter.RelativeQuotRestriction
