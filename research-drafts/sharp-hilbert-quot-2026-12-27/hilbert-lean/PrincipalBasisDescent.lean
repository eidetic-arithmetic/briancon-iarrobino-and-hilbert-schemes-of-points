import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Finite projectivity and fiber rank from principal bases -/

noncomputable section
open scoped TensorProduct

namespace HilbertQuarter.PrincipalKernelDescent

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A module with a rank-`n` basis on each open in a covering family of
principal opens is finite projective of constant fiber rank `n`. -/
theorem finite_projective_rank_of_principal_bases (s : I → R) (n : ℕ)
    (hs : Ideal.span (Set.range s) = ⊤)
    (b : ∀ i, Module.Basis (Fin n) (Localization.Away (s i)) (LocalizedModule.Away (s i) M)) :
    Module.Finite R M ∧ Module.Projective R M ∧
      ∀ p : PrimeSpectrum R,
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) = n := by
  have hcover (p : PrimeSpectrum R) : ∃ i, p ∈ PrimeSpectrum.basicOpen (s i) := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hs]
    trivial
  let hfree (i : I) : Module.Free (Localization.Away (s i)) (LocalizedModule.Away (s i) M) :=
    Module.Free.of_basis (b i)
  let : Module.FinitePresentation R M := by
    apply Module.FinitePresentation.of_localizationSpan (Set.range s) hs
    rintro ⟨_,⟨i,rfl⟩⟩
    let : Module.Free (Localization.Away (s i)) (LocalizedModule.Away (s i) M) := hfree i
    let : Module.Finite (Localization.Away (s i)) (LocalizedModule.Away (s i) M) :=
      Module.Finite.of_basis (b i)
    exact Module.finitePresentation_of_projective _ _
  let : Module.Projective R M := by
    apply (Module.freeLocus_eq_univ_iff (R := R) (M := M)).mp
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨i,hi⟩ := hcover p
    let : Module.Free (Localization.Away (s i)) (LocalizedModule.Away (s i) M) := hfree i
    exact ((Module.basicOpen_subset_freeLocus_iff (R := R) (M := M)).mpr inferInstance) hi
  refine ⟨inferInstance,inferInstance,?_⟩
  intro p
  obtain ⟨i,hi⟩ := hcover p
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (s i)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (s i)) (s i)]
    exact hi
  obtain ⟨q,rfl⟩ := hp
  let : Nontrivial (Localization.Away (s i)) := q.nontrivial
  let : Module.Free (Localization.Away (s i)) (LocalizedModule.Away (s i) M) := hfree i
  calc
    _ = Module.rankAtStalk M ((PrimeSpectrum.comap (algebraMap R (Localization.Away (s i)))) q) :=
       (Module.rankAtStalk_eq _).symm
    _ = Module.rankAtStalk (LocalizedModule.Away (s i) M) q :=
      (Module.rankAtStalk_isBaseChange (LocalizedModule.isBaseChange (Submonoid.powers (s i)) M) q).symm
    _ = Module.finrank (Localization.Away (s i)) (LocalizedModule.Away (s i) M) := by
      exact congrFun (Module.rankAtStalk_eq_finrank_of_free
        (R := Localization.Away (s i)) (M := LocalizedModule.Away (s i) M)) q
    _ = n := (Module.finrank_eq_card_basis (b i)).trans (Fintype.card_fin n)

end HilbertQuarter.PrincipalKernelDescent
