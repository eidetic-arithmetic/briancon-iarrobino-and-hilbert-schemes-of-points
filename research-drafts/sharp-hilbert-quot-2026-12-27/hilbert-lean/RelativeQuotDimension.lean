import RelativeQuotPrincipalMaps
import WholeSupportOpen
import SmoothQuotCover
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Dimension transfer from the whole-support opens of a relative Quot scheme -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace HilbertQuarter.QuotScheme

open AffineTest PolyModule Mesh

/-- For a finite universal support with nonempty fibers, the local
affine Quot identifications supply an actual open cover of the whole
parameter scheme. All its opens have the same numerical cutoff. -/
theorem relative_dimension_bounds_of_wholeSupport {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K A : Type) [Field K] [Infinite K] [CommRing A] [Algebra K A]
        {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
        (X : Scheme.{0}) (f : X ⟶ Proj 𝒜) [IsImmersion f]
        (q : X ⟶ affine K) [SmoothOfRelativeDimension r q]
        (N : X.Modules) [N.IsQuasicoherent],
        (∀ (a : ℕ) (J : Ideal (Pol K a)) (i : affine (Pol K a ⧸ J) ⟶ X)
          [IsOpenImmersion i], let M := moduleSpecΓFunctor.obj (N.restrict i)
          Module.Finite (Pol K a ⧸ J) M ∧ Module.Projective (Pol K a ⧸ J) M ∧
          ∀ y : PrimeSpectrum (Pol K a ⧸ J), Module.finrank y.asIdeal.ResidueField
            (y.asIdeal.ResidueField ⊗[Pol K a ⧸ J] M) = e) →
        (∀ c : K, algebraMap K A c ∈ 𝒜 0) →
        ∀ (Z Y : Scheme.{0}) [Nonempty Y] (p : Z ⟶ Y) [IsFinite p]
          (a : Z ⟶ X), Function.Surjective p →
          (∀ D : FramedModel (q := q) N r e,
            Nonempty (((wholeSupportOpen p a D.map.opensRange) : Scheme) ≅
              (presentedConditions (e := e) (n := n) D.J).cutScheme)) →
          (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤ topologicalKrullDim Y ∧
            topologicalKrullDim Y ≤ ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C,hC⟩ := smooth_covered_dimension_bounds hr hε
  refine ⟨C,?_⟩
  intro e n he hn K A _ _ _ _ σ _ _ 𝒜 _ X f _ q _ N _ hN hK Z Y _ p _ a hp hCharts
  let U (D : FramedModel (q := q) N r e) := wholeSupportOpen p a D.map.opensRange
  have hU : ∀ y : Y, ∃ D, y ∈ U D := by
    intro y
    let I := { z : Z // p z = y }
    let _ : Fintype I := (p.finite_preimage_singleton y).fintype
    let _ : Nonempty I := by obtain ⟨z,hz⟩ := hp y; exact ⟨⟨z,hz⟩⟩
    obtain ⟨D,hD⟩ := exists_framed_model 𝒜 f q (r := r) N e hN (fun i : I => a i.val) hK
    exact ⟨D,(mem_wholeSupportOpen p a _ _).2 (fun z hz => hD ⟨z,hz⟩)⟩
  let V := Y.openCoverOfIsOpenCover U (by
    change (⨆ i, U i) = ⊤
    apply top_unique
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr (hU y))
  exact hC e n he hn K Y V fun i =>
    ⟨i.a,i.J,i.nontrivial,i.smooth,hCharts i⟩

end HilbertQuarter.QuotScheme
