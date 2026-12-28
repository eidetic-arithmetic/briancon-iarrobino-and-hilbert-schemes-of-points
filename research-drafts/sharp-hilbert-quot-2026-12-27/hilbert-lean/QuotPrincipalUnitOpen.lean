import QuotSupportGluing

/-! # The whole Quot scheme as the principal open for denominator one -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing Overlap PolyModule

variable {K : Type} [Field K] {m e n : ℕ} (J : Ideal (Pol K m))
local notation "D" => presentedConditions (e := e) (n := n) J

@[simp] theorem principalSupportDet_one (i : Index m e n) :
    principalSupportDet i J 1 = 1 := by
  simp [principalSupportDet,presentedDenominator]

@[simp] theorem principalSupportOpen_one :
    principalSupportOpen (e := e) (n := n) J 1 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i,y,rfl⟩ := (D).cutPresentation.cover x
  change Index m e n at i
  change PrimeSpectrum (PresentedChart i J) at y
  have h : y ∈ Set.range (principalSupportInclusion i J 1) := by
    let d := principalSupportDet i J 1
    change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (PresentedChart i J) (Localization.Away d)))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
    change y ∈ PrimeSpectrum.basicOpen (principalSupportDet i J 1)
    rw [principalSupportDet_one,PrimeSpectrum.basicOpen_one]
    trivial
  obtain ⟨z,hz⟩ := h
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,z,congrArg ((D).cutPatch i) hz⟩

/-- The global Quot scheme is the principal-support open for denominator one. -/
def principalSupportOpenOneIso :
    (principalSupportOpen (e := e) (n := n) J 1 : Scheme) ≅ (D).cutScheme := by
  let U := principalSupportOpen (e := e) (n := n) J 1
  have h : U.ι.opensRange = ⊤ := (Scheme.Opens.opensRange_ι U).trans (principalSupportOpen_one J)
  let : IsIso U.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top U.ι h
  exact asIso U.ι

end HilbertQuarter.QuotScheme
