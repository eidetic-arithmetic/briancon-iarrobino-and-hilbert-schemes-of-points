import MeshPrimaryJetAlgebra
import MeshMovingPrimaryOpen

/-! # Free truncated polynomial modules in the primary jets of general members -/

noncomputable section
open scoped Classical

namespace HilbertQuarter.MeshSupport
open Mesh Box ChartRing ChartPoints MatrixChart Monomial Jets SplitSpecialization Module
attribute [local instance] varType

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {m e n : ℕ} (L : Frame m e) [Finite (Col L)] (hL : Valid L n)

def GeometricPrimaryJetOpen (z : ChartRing.Ring K L n false →ₐ[K] R) (P : Finset (Fin e))
    (v d : ℕ) : Prop :=
  ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
    ∀ (F : Type) [Field F] [Algebra K F] (ψ : R →ₐ[K] F), ψ r ≠ 0 →
      let ψG := (IsScalarTower.toAlgHom K F (AlgebraicClosure F)).comp ψ
      let x := points K (AlgebraicClosure F) L hL false (ψG.comp z)
      ∃ p : Point (ops L x.val),
        v ≤ finrank (AlgebraicClosure F) (block (ops L x.val) p) ∧
        Function.Injective (primaryPositionJetAlgebraMap L x.property p P d)

theorem GeometricPrimaryOpen.jetAlgebra {v d : ℕ} {z : ChartRing.Ring K L n false →ₐ[K] R}
    {P : Finset (Fin e)} (hd : d ≤ v) (h : GeometricPrimaryOpen L hL z P v d) :
    GeometricPrimaryJetOpen L hL z P v d := by
  obtain ⟨r,hr,hdense,hopen⟩ := h
  refine ⟨r,hr,hdense,?_⟩
  intro F _ _ ψ hψ
  obtain ⟨p,hv,hi⟩ := hopen F ψ hψ
  exact ⟨p,hv,primaryPositionJetAlgebraMap_injective L _ p P hd hi⟩

/-- Every near-maximal integral unrestricted chart family has a dense
open whose primary jets contain the selected free module over the actual
truncated coordinate algebra at the indicated depth. -/
theorem uniform_moving_primary_jet_family {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧ ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K R : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
        (L : Frame m e) [Finite (Col L)] (hL : Valid L n)
        (z : ChartRing.Ring K L n false →ₐ[K] R), Function.Surjective z →
        (⌈(1-ζ)*rankDimension m e n⌉₊ : WithBot ℕ∞) ≤ ringKrullDim R →
        let d := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
        ∃ (v : ℕ) (P : Finset (Fin e)), d ≤ v ∧
          (1-ε)*(n : ℝ) < v ∧ (1-ε)*(e : ℝ) ≤ (P.card : ℝ) ∧
          GeometricPrimaryJetOpen L hL z P v d := by
  obtain ⟨ζ,hζ,H,hH,hRigidity⟩ := uniform_moving_primary_family hm hε hε'
  refine ⟨ζ,hζ,H,hH,?_⟩
  intro e n he hn K R _ _ _ _ L _ hL z hz hDim
  obtain ⟨v,P,hd,hv,hP,hOpen⟩ := hRigidity e n he hn K R L hL z hz hDim
  exact ⟨v,P,hd,hv,hP,GeometricPrimaryOpen.jetAlgebra L hL hd hOpen⟩

end HilbertQuarter.MeshSupport
