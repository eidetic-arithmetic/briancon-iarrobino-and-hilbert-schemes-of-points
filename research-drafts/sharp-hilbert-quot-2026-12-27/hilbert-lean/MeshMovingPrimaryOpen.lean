import MeshMovingGeneral
import MeshSplitPrimary

/-! # Free jets at the actual primary support of general members -/

noncomputable section
open scoped Classical

namespace HilbertQuarter.MeshSupport
open Mesh Box ChartRing ChartPoints MatrixChart Monomial Jets SplitSpecialization Module
attribute [local instance] varType

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {m e n : ℕ} (L : Frame m e) [Finite (Col L)] (hL : Valid L n)

def GeometricPrimaryOpen (z : ChartRing.Ring K L n false →ₐ[K] R) (P : Finset (Fin e))
    (v d : ℕ) : Prop :=
  ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
    ∀ (F : Type) [Field F] [Algebra K F] (ψ : R →ₐ[K] F), ψ r ≠ 0 →
      let ψG := (IsScalarTower.toAlgHom K F (AlgebraicClosure F)).comp ψ
      let x := points K (AlgebraicClosure F) L hL false (ψG.comp z)
      ∃ p : Point (ops L x.val),
        v ≤ finrank (AlgebraicClosure F) (block (ops L x.val) p) ∧
        Function.Injective (primaryPositionJetMap L x.property p v P d)

theorem GeometricSplitOpen.primary {v d : ℕ} (Q : Frame m e) [Finite (Col Q)] [NeZero v]
    (hQ : Valid Q v) {z : ChartRing.Ring K L n false →ₐ[K] R} {P : Finset (Fin e)}
    (hd : d ≤ v) (h : GeometricSplitOpen L Q hQ z P hd) :
    GeometricPrimaryOpen L hL z P v d := by
  obtain ⟨r,hr,hdense,hopen⟩ := h
  refine ⟨r,hr,hdense,?_⟩
  intro F _ _ ψ hψ
  let G := AlgebraicClosure F
  let ψG := (IsScalarTower.toAlgHom K F G).comp ψ
  let x := points K G L hL false (ψG.comp z)
  obtain ⟨D,hD,hy,hI⟩ := hopen F ψ hψ
  have hJ : Function.Injective (chartPositionJetMap Q hy P d) := by
    let E := positionJetAlgebraEquiv (F := G) (U := Var m) P hd
    intro a b hab
    obtain ⟨a',rfl⟩ := E.surjective a
    obtain ⟨b',rfl⟩ := E.surjective b
    exact congrArg E (hI hab)
  obtain ⟨p,_,hv,hi⟩ := primary_injective L Q hQ x.property hD hy P d hJ
  exact ⟨p,hv,hi⟩

/-- Every integral unrestricted chart family near the sharp Krull dimension
has a dense open whose geometric members retain the same free positions
at a primary support of almost full length. -/
theorem uniform_moving_primary_family {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧ ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K R : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
        (L : Frame m e) [Finite (Col L)] (hL : Valid L n)
        (z : ChartRing.Ring K L n false →ₐ[K] R), Function.Surjective z →
        (⌈(1-ζ)*rankDimension m e n⌉₊ : WithBot ℕ∞) ≤ ringKrullDim R →
        let d := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
        ∃ (v : ℕ) (P : Finset (Fin e)), d ≤ v ∧
          (1-ε)*(n : ℝ) < v ∧ (1-ε)*(e : ℝ) ≤ (P.card : ℝ) ∧
          GeometricPrimaryOpen L hL z P v d := by
  obtain ⟨ζ,hζ,H,hH,hRigidity⟩ := uniform_moving_integral_family hm hε hε'
  refine ⟨ζ,hζ,H,hH,?_⟩
  intro e n he hn K R _ _ _ _ L _ hL z hz hDim
  obtain ⟨v,hv₀,Q,hQ,hd,P,hv,hP,hOpen⟩ := hRigidity e n he hn K R L hL z hz hDim
  let _ := colType Q hQ
  let _ : NeZero v := ⟨hv₀.ne'⟩
  exact ⟨v,P,hd,hv,hP,GeometricSplitOpen.primary L hL Q hQ hd hOpen⟩

end HilbertQuarter.MeshSupport
