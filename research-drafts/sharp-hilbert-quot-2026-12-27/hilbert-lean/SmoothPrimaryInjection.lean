import SmoothPrimaryJet
import SmoothDepthCoordinates

/-! # Free truncated-stalk modules in the original primary summand -/
noncomputable section
open scoped Classical
namespace HilbertQuarter.SmoothJets

open PolyModule QuotFunctor ChartRing ChartPoints MatrixChart Jets Monomial Box
attribute [local instance] varType

variable {F R E₀ : Type} [Field F] [CommRing R] [Algebra F R] [Field E₀] [Algebra E₀ F]
  {m e v s : ℕ} {L : Frame m e} [Finite (Col L)] (hL : Valid L v)
  (a : Ring E₀ L v true →ₐ[E₀] F) (x : R →ₐ[F] F)
  (E : PolynomialJet F m v ≃ₐ[F] Jet x v) (hv : 0 < v)

abbrev primaryPower (s : ℕ) : Submodule (Jet x v) (primaryModule hL a x E) :=
  RingHom.ker (residue x hv).toRingHom ^ s • ⊤

abbrev primaryJet (s : ℕ) :=
  primaryModule hL a x E ⧸ primaryPower hL a x E hv s

def primaryJetAction (hs : s ≤ v) : Jet x s →ₐ[F] Module.End F (primaryJet hL a x E hv s) := by
  let ρ := Algebra.lsmul F F (M := primaryJet hL a x E hv s) (A := Jet x v)
  let f := depthMap x hs
  let lift := Ideal.Quotient.liftₐ (RingHom.ker f) ρ (fun b hb => by
    apply LinearMap.ext
    intro u
    obtain ⟨u,rfl⟩ := (primaryPower hL a x E hv s).mkQ_surjective u
    change (primaryPower hL a x E hv s).mkQ (b • u) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change b ∈ RingHom.ker (depthMap x hs).toRingHom at hb
    rw [depthMap_ker x hv hs] at hb
    exact Submodule.smul_mem_smul hb Submodule.mem_top)
  exact lift.comp (Ideal.quotientKerAlgEquivOfSurjective (depthMap_surjective x hs)).symm.toAlgHom

theorem primaryJetAction_depthMap (hs : s ≤ v) (b : Jet x v)
    (z : primaryJet hL a x E hv s) :
    primaryJetAction hL a x E hv hs (depthMap x hs b) z = b • z := by
  dsimp only [primaryJetAction]
  rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
  have h := Ideal.quotientKerAlgEquivOfSurjective_symm_apply (depthMap_surjective x hs) b
  change (Ideal.quotientKerAlgEquivOfSurjective (depthMap_surjective x hs)).symm
    (depthMap x hs b) = Ideal.Quotient.mk _ b at h
  rw [h]
  rfl

abbrev primaryJetModule (hs : s ≤ v) : Module (Jet x s) (primaryJet hL a x E hv s) :=
  Module.compHom _ (primaryJetAction hL a x E hv hs).toRingHom

/-- The chart word tail is the actual ideal-power quotient of the primary module. -/
def coordinatePrimaryJetEquiv :
    ChartJet L (record hL a).val s ≃ₗ[F] primaryJet hL a x E hv s :=
  (Submodule.Quotient.equiv _ _ (coordinatePrimaryEquiv hL a x E)
    (coordinatePrimaryEquiv_tail hL a x E hv s)).trans
      (Submodule.Quotient.restrictScalarsEquiv F (primaryPower hL a x E hv s))

theorem coordinatePrimaryJetEquiv_mk (u : Space L F) :
    coordinatePrimaryJetEquiv hL a x E hv
      ((chartTail L (record hL a).val s).mkQ u) =
        (primaryPower hL a x E hv s).mkQ (coordinatePrimaryEquiv hL a x E u) := rfl

end HilbertQuarter.SmoothJets
