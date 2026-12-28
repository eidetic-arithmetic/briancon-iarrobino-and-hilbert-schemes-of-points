import SmoothQuasiProjectiveModels
import SmoothBasisTransitions

/-! # Transition matrices of actual free sheaf frames -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
namespace HilbertQuarter.SmoothJets

variable {S : Type} [CommRing S] {e : ℕ}

def freeSectionsBasis :
    Basis (Fin e) S (moduleSpecΓFunctor.obj
      (SheafOfModules.free (R := (AffineTest.affine S).ringCatSheaf) (Fin e))) := by
  let R := CommRingCat.of S
  let M := ModuleCat.of R (Fin e →₀ R)
  let a := (tilde.toTildeΓNatIso (R := R)).app M
  let b := (moduleSpecΓFunctor (R := R)).mapIso (tildeFinsupp (R := R) (Fin e))
  exact (Finsupp.basisSingleOne : Basis (Fin e) S (Fin e →₀ S)).map (a ≪≫ b).toLinearEquiv

variable {M : (AffineTest.affine S).Modules}

def sectionsFrame (b : M ≅ SheafOfModules.free (Fin e)) :
    Basis (Fin e) S (moduleSpecΓFunctor.obj M) :=
  freeSectionsBasis.map (moduleSpecΓFunctor.mapIso b.symm).toLinearEquiv

/-- Two actual sheaf trivializations on the same affine open determine
the unit matrix relating their frames of sections. -/
def sheafFrameTransition (b c : M ≅ SheafOfModules.free (Fin e)) :
    (Matrix (Fin e) (Fin e) S)ˣ :=
  basisFrameTransition (sectionsFrame b) (sectionsFrame c)

theorem sheafFrameTransition_trans (b c d : M ≅ SheafOfModules.free (Fin e)) :
    sheafFrameTransition b c * sheafFrameTransition c d = sheafFrameTransition b d := by
  exact (basisFrameTransition_trans (sectionsFrame b) (sectionsFrame c) (sectionsFrame d)).symm

end HilbertQuarter.SmoothJets
