import RelativeQuotFrames
import WholeSupportOpen
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Covering the base of a finite family by whole-support framed opens -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace HilbertQuarter

universe u v

/-- A system of ambient opens that contains each finite set in one member
gives a cover of the base of every finite support family. -/
theorem wholeSupportOpen_isOpenCover_of_finite_points {I : Type v} {X Z T : Scheme.{u}}
    (p : Z ⟶ T) [IsFinite p] (a : Z ⟶ X) (U : I → X.Opens)
    (hU : ∀ F : Set X, F.Finite → ∃ i, F ⊆ U i) :
    IsOpenCover (fun i => wholeSupportOpen p a (U i)) := by
  rw [IsOpenCover]
  apply top_unique
  intro t _
  let F := a '' (p ⁻¹' {t})
  obtain ⟨i, hi⟩ := hU F ((p.finite_preimage_singleton t).image a)
  exact Opens.mem_iSup.mpr ⟨i, (mem_wholeSupportOpen p a (U i) t).mpr
    (fun z hz => hi ⟨z, hz, rfl⟩)⟩

namespace QuotScheme

open AffineTest PolyModule SmoothJets

/-- The whole-support opens of the given finite family obtained from all
actual framed ambient models cover the test scheme. A fixed ambient point
also supplies a framed model for an empty fiber. -/
theorem framedWholeSupport_isOpenCover
    {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X Z T : Scheme.{0}} [Nonempty X] (f : X ⟶ Proj 𝒜) [IsImmersion f]
    (q : X ⟶ affine K) {r : ℕ} [SmoothOfRelativeDimension r q]
    (N : X.Modules) [N.IsQuasicoherent] (e : ℕ)
    (hN : ∀ (m : ℕ) (J : Ideal (Pol K m)) (i : affine (Pol K m ⧸ J) ⟶ X)
      [IsOpenImmersion i], let M := moduleSpecΓFunctor.obj (N.restrict i)
      Module.Finite (Pol K m ⧸ J) M ∧ Module.Projective (Pol K m ⧸ J) M ∧
      ∀ y : PrimeSpectrum (Pol K m ⧸ J), Module.finrank y.asIdeal.ResidueField
        (y.asIdeal.ResidueField ⊗[Pol K m ⧸ J] M) = e)
    (hK : ∀ c : K, algebraMap K A c ∈ 𝒜 0)
    (p : Z ⟶ T) [IsFinite p] (a : Z ⟶ X) :
    IsOpenCover (fun M : FramedModel (q := q) N r e => wholeSupportOpen p a M.map.opensRange) := by
  apply wholeSupportOpen_isOpenCover_of_finite_points
  intro F hF
  let : Fintype F := hF.fintype
  let x : Option F → X
    | none => Classical.choice ‹Nonempty X›
    | some z => z.1
  obtain ⟨M, hM⟩ := exists_framed_model 𝒜 f q (r := r) N e hN x hK
  exact ⟨M, fun z hz => hM (some ⟨z, hz⟩)⟩

end QuotScheme
end HilbertQuarter
