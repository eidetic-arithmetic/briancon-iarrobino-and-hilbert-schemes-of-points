import FiniteAffineNeighborhood
import Mathlib.AlgebraicGeometry.AffineScheme

/-! # A common principal overlap around an entire finite support -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace HilbertQuarter

variable {X : Scheme} {U V : X.Opens} {I : Type*} [Fintype I]

theorem exists_basicOpen_le_finite (hU : IsAffineOpen U) (x : I → X)
    (hx : ∀ i, x i ∈ U ⊓ V) :
    ∃ f : Γ(X, U), X.basicOpen f ≤ V ∧ ∀ i, x i ∈ X.basicOpen f := by
  let y (i : I) := hU.primeIdealOf ⟨x i,(hx i).1⟩
  have hy (i : I) : y i ∈ hU.fromSpec ⁻¹ᵁ V := by
    change hU.fromSpec (y i) ∈ V
    rw [hU.fromSpec_primeIdealOf]
    exact (hx i).2
  obtain ⟨f,hf,hfx⟩ := exists_basicOpen_containing_finite (hU.fromSpec ⁻¹ᵁ V) y hy
  refine ⟨f,?_,?_⟩
  · rw [← hU.fromSpec_image_basicOpen]
    rintro _ ⟨z,hz,rfl⟩
    exact hf hz
  · intro i
    rw [← hU.fromSpec_image_basicOpen]
    exact ⟨y i,hfx i,hU.fromSpec_primeIdealOf _⟩

/-- Two affine opens containing a finite support have a common smaller
open containing that support which is principal in both opens. -/
theorem exists_common_principal_finite (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : I → X) (hx : ∀ i, x i ∈ U ⊓ V) :
    ∃ (f : Γ(X, U)) (g : Γ(X, V)),
      X.basicOpen f = X.basicOpen g ∧ ∀ i, x i ∈ X.basicOpen f := by
  obtain ⟨f,hf,hfx⟩ := exists_basicOpen_le_finite hU x hx
  obtain ⟨g,hg,hgx⟩ := exists_basicOpen_le_finite hV x (fun i => ⟨(hx i).2,hfx i⟩)
  obtain ⟨f',hf'⟩ := hU.basicOpen_basicOpen_is_basicOpen f
    (X.presheaf.map (homOfLE hf : _ ⟶ V).op g)
  replace hf' := (hf'.trans (RingedSpace.basicOpen_res _ _ _)).trans (inf_eq_right.mpr hg)
  exact ⟨f',g,hf',fun i => hf'.symm ▸ hgx i⟩

end HilbertQuarter
