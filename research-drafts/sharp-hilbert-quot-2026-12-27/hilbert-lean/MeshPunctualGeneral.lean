import MeshCentralSharp
import MeshUniformRigidity
import MeshChartSpecialization
import ChartRank

/-! # Free jets on a dense open of an integral punctual family -/

noncomputable section
open scoped Classical Cardinal
namespace HilbertQuarter.Mesh
open Box ChartRing ChartPoints MatrixChart Monomial Jets Parameters
attribute [local instance] varType

section GenericCount
variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
  {m e n : ℕ} (L : Frame m e) [Finite (Col L)] (hL : Valid L n)

def genericPoint {p : Bool} (z : ChartRing.Ring K L n p →ₐ[K] R) :
    ChartRing.Ring K L n p →ₐ[K] FractionRing R :=
  (IsScalarTower.toAlgHom K R (FractionRing R)).comp z

theorem generic_count {p : Bool} (z : ChartRing.Ring K L n p →ₐ[K] R)
    (hz : Function.Surjective z) :
    count K (points K (FractionRing R) L hL p (genericPoint L z)).val = Algebra.trdeg K R := by
  let Q := FractionRing R
  let f : R →ₐ[K] Q := IsScalarTower.toAlgHom K R Q
  rw [ChartRank.entries, genericPoint, AffineRank.range_comp z hz f]
  exact (AlgEquiv.ofInjective f (IsFractionRing.injective R Q)).trdeg_eq.symm

end GenericCount

section Open
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {m e n : ℕ} [NeZero n] (L : Frame m e) [Finite (Col L)] (hL : Valid L n)

/-- The same generator positions work with the original variable actions
at every field-valued point of one dense basic open. -/
def FreePositionsOpen (z : ChartRing.Ring K L n true →ₐ[K] R) (P : Finset (Fin e)) (d : ℕ) : Prop :=
  ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
    ∀ (F : Type) [Field F] [Algebra K F] (ψ : R →ₐ[K] F), ψ r ≠ 0 →
      let x := punctualEntries L (ψ.comp z)
      let hx := punctualEntries_normal L hL (ψ.comp z)
      Function.Injective (chartPositionJetMap L hx P d) ∧
        ∀ i v, chartPositionJetMap L hx P d (positionAction P d i v) =
          chartJetAction L x d i (chartPositionJetMap L hx P d v)

theorem freePositionsOpen_of_generic [IsDomain R] (z : ChartRing.Ring K L n true →ₐ[K] R)
    (P : Finset (Fin e)) (d : ℕ)
    (h : Function.Injective (chartPositionJetMap L
      (punctualEntries_normal L hL (genericPoint L z)) P d)) :
    FreePositionsOpen L hL z P d := by
  obtain ⟨r,hr,hdense,hopen⟩ :=
    chart_positions_on_basicOpen L hL (Q := FractionRing R) z P d h
  refine ⟨r,hr,hdense,fun F _ _ ψ hψ => ⟨hopen F ψ hψ,?_⟩⟩
  let x := punctualEntries L (ψ.comp z)
  have hx : Normal L n true (ops L x) (generators L x) :=
    punctualEntries_normal L hL (ψ.comp z)
  obtain ⟨hw,_,_⟩ := punctual_record L hL hx K
  exact chartPositionJetMap_intertwines L hL hx hw P d

end Open

/-- Near the sharp Krull dimension, every integral family in a punctual
chart has a dense open with almost all positions free at the stated depth. -/
theorem uniform_punctual_integral_family {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ hn : 0 < n, ∀ (K R : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
        (L : Frame m e) [Finite (Col L)] (hL : Valid L n)
        (z : ChartRing.Ring K L n true →ₐ[K] R), Function.Surjective z →
        (⌈(1-ζ)*rankDimension m e n⌉₊ : WithBot ℕ∞) ≤ ringKrullDim R →
        let s := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
        let _ : NeZero n := ⟨hn.ne'⟩
        ∃ P : Finset (Fin e), (1-ε)*(e : ℝ) ≤ (P.card : ℝ) ∧ FreePositionsOpen L hL z P s := by
  obtain ⟨ζ,hζ,H,hRigidity⟩ := uniform_punctual_rigidity hm (strict_scalar_mesh hm) hε hε₁
  refine ⟨ζ,hζ,H,?_⟩
  intro e n he hn hn₀ K R _ _ _ _ L _ hL z hz hd
  let _ : NeZero n := ⟨hn₀.ne'⟩
  let _ : Algebra.FiniteType K R := Algebra.FiniteType.of_surjective z hz
  let Q := FractionRing R
  let x := punctualEntries L (genericPoint L z)
  have hx : Normal L n true (ops L x) (generators L x) :=
    punctualEntries_normal L hL (genericPoint L z)
  have hc : count K x = Algebra.trdeg K R := generic_count L hL z hz
  rw [(AffineRank.normal K R).1] at hd
  have hd' : ⌈(1-ζ)*rankDimension m e n⌉₊ ≤ (Algebra.trdeg K R).toNat := by exact_mod_cast hd
  have hcount : (1-ζ)*rankDimension m e n ≤ ((count K x).toNat : ℝ) := by
    rw [hc]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hd')
  obtain ⟨P,hP,hI,_⟩ := hRigidity e n he hn hn₀ K Q L hL x hx hcount
  exact ⟨P,hP,freePositionsOpen_of_generic L hL z P _ hI⟩

end HilbertQuarter.Mesh
