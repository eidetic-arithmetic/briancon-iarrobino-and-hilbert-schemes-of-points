import RelativeQuotRestriction
import AffineSheafQuotient
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Vanishing of affine quasicoherent sheaves away from their annihilator -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

universe u

variable {R : CommRingCat.{u}}

/-- The open complement of the annihilator support of an affine module. -/
def annihilatorSupportComplement (M : ModuleCat R) : (Spec R).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (Module.annihilator R M))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The sheaf associated to an affine module vanishes away from the
scheme-theoretic support defined by its annihilator. -/
theorem tilde_vanishesOn_annihilatorSupportComplement (M : ModuleCat R) :
    VanishesOn (tilde M) (annihilatorSupportComplement M) := by
  intro U hU
  let F : TopCat.Sheaf Ab (Spec R) := ⟨(tilde M).presheaf,(tilde M).isSheaf⟩
  refine ⟨fun x y => TopCat.Presheaf.section_ext F U x y fun p hp => ?_⟩
  let q : PrimeSpectrum.Top R := p
  have hpt : q ∉ PrimeSpectrum.zeroLocus (Module.annihilator R M) := hU hp
  have hpt' : ¬(Module.annihilator R M : Set R) ⊆ q.asIdeal := hpt
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp hpt'
  have hzero : Subsingleton ((tilde M).presheaf.stalk q) :=
    (IsLocalizedModule.subsingleton_iff q.asIdeal.primeCompl (tilde.toStalk M q).hom).mpr
      (fun m => ⟨a,ha',Module.mem_annihilator.mp ha m⟩)
  exact hzero.allEq _ _

/-- A quasicoherent sheaf on an affine scheme vanishes away from the
annihilator support of its sections. -/
theorem affineQuasicoherent_vanishesOn_annihilatorSupportComplement (M : (Spec R).Modules)
    [M.IsQuasicoherent] :
    VanishesOn M (annihilatorSupportComplement (moduleSpecΓFunctor.obj M)) := by
  have : IsIso (Scheme.Modules.fromTildeΓ (R := R) M) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance
  let e := asIso (Scheme.Modules.fromTildeΓ (R := R) M)
  intro U hU
  let h := tilde_vanishesOn_annihilatorSupportComplement (moduleSpecΓFunctor.obj M) U hU
  exact ⟨fun x y => (ConcreteCategory.bijective_of_isIso (e.inv.app U)).injective (h.allEq _ _)⟩

/-- The target of a marked affine quotient vanishes on every open
disjoint from the annihilator of its actual marked module quotient. -/
theorem markedAffineQuotient_vanishesOn_quotientSupport {M : ModuleCat R}
    (P : AffineSheafQuotient.Presentation M) :
    VanishesOn P.target ⟨(PrimeSpectrum.zeroLocus (Module.annihilator R
      (M ⧸ AffineSheafQuotient.sectionKernel P)))ᶜ,
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩ := by
  let _ := P.quasiCoherent
  have h := (AffineSheafQuotient.quotientSectionsEquiv P).annihilator_eq
  rw [h]
  exact affineQuasicoherent_vanishesOn_annihilatorSupportComplement P.target

/-- A family of supports finite over the base has closed image in a
separated scheme over that base. -/
theorem isClosed_range_of_finite_relative_support {Z Y T : Scheme.{u}}
    (f : Z ⟶ Y) (g : Y ⟶ T) [IsSeparated g] [IsFinite (f ≫ g)] :
    IsClosed (Set.range f) := by
  have : MorphismProperty.HasOfPostcompProperty @UniversallyClosed @IsSeparated :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
      fun _ _ _ _ => inferInstanceAs (UniversallyClosed _)
  have : UniversallyClosed f := MorphismProperty.of_postcomp (W' := @IsSeparated) @UniversallyClosed f g
    inferInstance (show UniversallyClosed (f ≫ g) from inferInstance)
  exact f.isClosedMap.isClosed_range

end HilbertQuarter.RelativeQuotRestriction
