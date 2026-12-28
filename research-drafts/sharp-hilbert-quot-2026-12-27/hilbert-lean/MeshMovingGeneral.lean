import MeshMovingRigidity
import MeshPunctualGeneral
import MeshSplitPoint

/-! # Free jets on a dense open of an integral moving-support family -/

noncomputable section
open scoped Classical Cardinal

namespace HilbertQuarter.MeshSupport
open Mesh Box ChartRing ChartPoints MatrixChart Monomial Jets Parameters SplitSpecialization
attribute [local instance] varType

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {m e n v : ℕ} (L Q : Frame m e) [Finite (Col L)] [Finite (Col Q)]
  [NeZero v] (hQ : Valid Q v)

/-- On the basic open, the same chart shape and generator positions work
in a translated invariant direct summand. -/
def GeometricSplitOpen (z : ChartRing.Ring K L n false →ₐ[K] R) (P : Finset (Fin e))
    {d : ℕ} (hd : d ≤ v) : Prop :=
  ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
    ∀ (F : Type) [Field F] [Algebra K F] (ψ : R →ₐ[K] F), ψ r ≠ 0 →
      ∃ D : SplitData L Q (AlgebraicClosure F),
        IsSplit L Q (algebraMap F (AlgebraicClosure F) ∘ entries (relations K L n false) (ψ.comp z)) D ∧
        ∃ hy : Normal Q v true (ops Q D.entries) (generators Q D.entries),
          Function.Injective (chartPositionJetAlgebraMap Q hy hQ P hd)

set_option maxHeartbeats 800000 in
/-- Near the sharp Krull dimension, the dominant summand and selected free
jets exist on a dense open of every integral unrestricted chart family. -/
theorem uniform_moving_integral_family {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧ ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K R : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
        (L : Frame m e) [Finite (Col L)] (_hL : Valid L n)
        (z : ChartRing.Ring K L n false →ₐ[K] R), Function.Surjective z →
        (⌈(1-ζ)*rankDimension m e n⌉₊ : WithBot ℕ∞) ≤ ringKrullDim R →
        let d := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
        ∃ (v : ℕ) (hv : 0 < v) (Q : Frame m e) (hQ : Valid Q v),
          let _ := colType Q hQ
          let _ : NeZero v := ⟨hv.ne'⟩
          ∃ (hd : d ≤ v) (P : Finset (Fin e)),
            (1-ε)*(n : ℝ) < v ∧ (1-ε)*(e : ℝ) ≤ (P.card : ℝ) ∧
            GeometricSplitOpen L Q hQ z P hd := by
  obtain ⟨ζ,hζ,H,hH,hRigidity⟩ := uniform_moving_rigidity hm hε hε'
  refine ⟨ζ,hζ,H,hH,?_⟩
  intro e n he hn K R _ _ _ _ L _ hL z hz hDim
  let _ : Algebra.FiniteType K R := Algebra.FiniteType.of_surjective z hz
  let Frac := FractionRing R
  let t := entries (relations K L n false) z
  let x := entries (relations K L n false) (genericPoint L z)
  have hx : Normal L n false (ops L x) (generators L x) :=
    (points K Frac L hL false (genericPoint L z)).property
  have hc : count K x = Algebra.trdeg K R := generic_count L hL z hz
  rw [(AffineRank.normal K R).1] at hDim
  have hDim' : ⌈(1-ζ)*rankDimension m e n⌉₊ ≤ (Algebra.trdeg K R).toNat := by exact_mod_cast hDim
  have hcount : (1-ζ)*rankDimension m e n ≤ ((count K x).toNat : ℝ) := by
    rw [hc]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hDim')
  obtain ⟨G,_,_,_,_,_,_,zG,p,hzG,hzmap,hv,hv₀,Q,hQ,y,g,hy,hop,hgen,hd,P,hP,hI⟩ :=
    hRigidity e n he hn K Frac L hL x hx hcount
  let v := Module.finrank G (block (ops L zG) p)
  let _ := colType Q hQ
  let _ : NeZero v := ⟨hv₀.ne'⟩
  let d := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
  let _ : Algebra R G := Algebra.compHom G (algebraMap R Frac)
  let _ : IsScalarTower R Frac G := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower K R G := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply K Frac G,IsScalarTower.algebraMap_apply K R Frac]
    rfl
  let D := pointData L Q hzG p y g
  have hp : IsSplit L Q zG D := pointData_split L Q hzG p y g hop hgen
  have hmap : zG = algebraMap R G ∘ t := hzmap
  rw [hmap] at hp
  have hJ : Function.Injective (chartPositionJetMap Q hy P d) := by
    let E := positionJetAlgebraEquiv (F := G) (U := Var m) P hd
    intro a b hab
    obtain ⟨a',rfl⟩ := E.surjective a
    obtain ⟨b',rfl⟩ := E.surjective b
    exact congrArg E (hI hab)
  obtain ⟨r,hr,hdense,hopen⟩ := split_on_basicOpen L Q hQ P d (k := K) (R := R) (Qfield := Frac) t D hp hy hJ
  refine ⟨v,hv₀,Q,hQ,hd,P,hv,hP,r,hr,hdense,?_⟩
  intro F _ _ ψ hψ
  obtain ⟨D',hD',hy',hJ'⟩ := hopen F ψ hψ
  exact ⟨D',hD',hy',chartPositionJetAlgebraMap_injective Q hy' hQ P hd hJ'⟩

end HilbertQuarter.MeshSupport
