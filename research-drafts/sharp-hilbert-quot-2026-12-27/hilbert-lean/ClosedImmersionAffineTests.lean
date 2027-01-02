import AffineTestComparison
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Recognizing a closed immersion from its affine tests -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter

/-- Two monomorphisms with the same factorization condition on affine tests
have isomorphic sources over their common target. In particular, an affine
test description by a closed subscheme proves closed immersion. -/
theorem isClosedImmersion_of_same_affine_tests {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Z ⟶ Y) [Mono f] [IsClosedImmersion g]
    (h : ∀ (A : CommRingCat.{0}) (p : Spec A ⟶ Y),
      (∃ u : Spec A ⟶ X, u ≫ f = p) ↔ ∃ v : Spec A ⟶ Z, v ≫ g = p) :
    IsClosedImmersion f := by
  let forward (A : CommRingCat.{0}) (u : Spec A ⟶ X) :=
    Classical.choose ((h A (u ≫ f)).mp ⟨u, rfl⟩)
  have hforward (A : CommRingCat.{0}) (u : Spec A ⟶ X) : forward A u ≫ g = u ≫ f :=
    Classical.choose_spec ((h A (u ≫ f)).mp ⟨u, rfl⟩)
  have hbij (A : CommRingCat.{0}) : Function.Bijective (forward A) := by
    constructor
    · intro u v huv
      apply (cancel_mono f).mp
      rw [← hforward, ← hforward, huv]
    · intro v
      obtain ⟨u, hu⟩ := (h A (v ≫ g)).mpr ⟨v, rfl⟩
      exact ⟨u, (cancel_mono g).mp ((hforward A u).trans hu)⟩
  let E (A : CommRingCat.{0}) := Equiv.ofBijective (forward A) (hbij A)
  have hE {A B : CommRingCat.{0}} (p : B ⟶ A) (u : Spec B ⟶ X) :
      E A (Spec.map p ≫ u) = Spec.map p ≫ E B u := by
    apply (cancel_mono g).mp
    change forward A (Spec.map p ≫ u) ≫ g = (Spec.map p ≫ forward B u) ≫ g
    simp only [Category.assoc, hforward]
  have he := isoOfAffineTestEquiv_over f g E hE hforward
  rw [← he]
  infer_instance

/-- For a normalized quotient with its chosen linear section, containment
of the relation space in a fixed kernel is a linear map equation. -/
theorem kernel_le_kernel_iff_section_comp
    {A M V C : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup V] [Module A V]
    [AddCommGroup C] [Module A C]
    (q : M →ₗ[A] V) (s : V →ₗ[A] M) (π : M →ₗ[A] C)
    (hs : q.comp s = LinearMap.id) :
    LinearMap.ker q ≤ LinearMap.ker π ↔ (π.comp s).comp q = π := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have hm : x - s (q x) ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_sub]
      have hq := DFunLike.congr_fun hs (q x)
      rw [LinearMap.comp_apply, LinearMap.id_apply] at hq
      rw [hq, sub_self]
    have hp := LinearMap.mem_ker.mp (h hm)
    rw [map_sub, sub_eq_zero] at hp
    exact hp.symm
  · intro h x hx
    have he := DFunLike.congr_fun h x
    change π (s (q x)) = π x at he
    rw [LinearMap.mem_ker.mp hx, map_zero, map_zero] at he
    exact LinearMap.mem_ker.mpr he.symm

end HilbertQuarter
