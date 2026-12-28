import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # A common principal neighborhood inside an affine open -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HilbertQuarter

variable {R : Type*} [CommRing R]

/-- In an affine scheme, a finite family in an open set lies in a single
principal open contained in the same open set. -/
theorem exists_basicOpen_containing_finite {I : Type*} [Fintype I]
    (U : TopologicalSpace.Opens (PrimeSpectrum R)) (x : I → PrimeSpectrum R)
    (hU : ∀ i, x i ∈ U) :
    ∃ f : R, PrimeSpectrum.basicOpen f ≤ U ∧ ∀ i, x i ∈ PrimeSpectrum.basicOpen f := by
  classical
  let J := PrimeSpectrum.vanishingIdeal (↑U : Set (PrimeSpectrum R))ᶜ
  have hclosed : PrimeSpectrum.zeroLocus (J : Set R) = (↑U : Set (PrimeSpectrum R))ᶜ := by
    unfold J
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, U.isOpen.isClosed_compl.closure_eq]
  have hJ (i : I) : ¬ J ≤ (x i).asIdeal := by
    intro h
    have hx : x i ∈ PrimeSpectrum.zeroLocus (J : Set R) := h
    rw [hclosed] at hx
    exact hx (hU i)
  have hfind : ∃ f ∈ J, ∀ i, f ∉ (x i).asIdeal := by
    by_cases hI : Nonempty I
    · let i₀ : I := Classical.choice hI
      by_contra! h
      have hsub : (J : Set R) ⊆ ⋃ i ∈ (↑(Finset.univ : Finset I) : Set I), (x i).asIdeal := by
        intro f hf
        obtain ⟨i,hi⟩ := h f hf
        exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,hi⟩
      obtain ⟨i,_,hi⟩ := (Ideal.subset_union_prime (s := Finset.univ)
        (f := fun i => (x i).asIdeal) i₀ i₀ (fun i _ _ _ => (x i).isPrime)).mp hsub
      exact hJ i hi
    · exact ⟨0,Ideal.zero_mem _,fun i => (hI ⟨i⟩).elim⟩
  obtain ⟨f,hf,hx⟩ := hfind
  refine ⟨f,?_,hx⟩
  intro y hy
  by_contra hn
  have hyJ : y ∈ PrimeSpectrum.zeroLocus (J : Set R) := by
    rw [hclosed]
    exact hn
  exact hy (hyJ hf)

end HilbertQuarter
