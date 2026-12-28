import SmoothPrimaryInjectionResult
import SmoothPresentedUpper

/-! # Geometric generic points of integral smooth affine Quot families -/
noncomputable section
open AlgebraicGeometry
open scoped Classical Cardinal
namespace HilbertQuarter.QuotScheme

open AffineTest FieldPointDimension PolyModule ChartRing Overlap Mesh SmoothJets

variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]

private theorem generic_chart_trdeg {S : Type} [CommRing S] [Algebra K S]
    (z : S →ₐ[K] R) (hz : Function.Surjective z) :
    Algebra.trdeg K ((IsScalarTower.toAlgHom K R (AlgebraicClosure (FractionRing R))).comp z).range =
      Algebra.trdeg K R := by
  let G := AlgebraicClosure (FractionRing R)
  let j : R →ₐ[K] G := IsScalarTower.toAlgHom K R G
  rw [AffineRank.range_comp z hz j]
  have hj : Function.Injective j := by
    change Function.Injective (algebraMap R G)
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) G]
    exact (algebraMap (FractionRing R) G).injective.comp (IsFractionRing.injective R _)
  have hj' : Function.Injective j.rangeRestrict := fun a b hab => hj (congrArg Subtype.val hab)
  exact (trdeg_le_of_surjective j.rangeRestrict j.rangeRestrict_surjective).antisymm
    (trdeg_le_of_injective j.rangeRestrict hj')

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- An integral closed family in a normalized smooth affine chart
has the intrinsic jet conclusion at its geometric generic point. -/
theorem smooth_affine_generic_primary_rigidity {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧ ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K S R : Type) [Field K] [CommRing S] [Algebra K S]
        [CommRing R] [IsDomain R] [Algebra K R]
        [SmoothOfRelativeDimension (m+1) (Spec.algebraMap K S)]
        (Y : Scheme.{0}) (q : Y ⟶ affine K) (D : RepresentsAffineKernels (S := S) q e n)
        (P : AffinePresentation q) (j : P.I),
        letI := P.chartAlgebra j
        ∀ z : P.ring j →ₐ[K] R, Function.Surjective z →
        (⌈(1-ζ)*rankDimension m e n⌉₊ : WithBot ℕ∞) ≤ ringKrullDim R →
        let G := AlgebraicClosure (FractionRing R)
        let p := P.realize j ((IsScalarTower.toAlgHom K R G).comp z)
        ∃ (B : AffineSupportRecords (m := m) (n := n) p (D.point G p).val)
          (i : Fin B.l),
          (1-ε)*(n:ℝ) < B.v i ∧
          letI := colType (B.L i) (B.valid i)
          let s := ⌊(1-ε)*baseRadius m ((n:ℝ)/e)⌋₊
          ∃ (hs : s ≤ B.v i) (I : Finset (Fin e)),
            (1-ε)*(e:ℝ) ≤ (I.card:ℝ) ∧
            let u := relativeAugmentation (B.x i)
            letI := primaryJetModule (B.valid i) (B.a i) u (B.coordinate i) (B.positive i) hs
            ∃ f : (I → Jet u s) →ₗ[Jet u s]
                primaryJet (B.valid i) (B.a i) u (B.coordinate i) (B.positive i) s,
              Function.Injective f := by
  obtain ⟨ζ,hζ,H,hH,hR⟩ := smooth_affine_primary_rigidity hm hε hε'
  refine ⟨ζ,hζ,H,hH,?_⟩
  intro e n he hn K S R _ _ _ _ _ _ _ Y q D P j
  let := P.chartAlgebra j
  intro z hz hdim
  let : Algebra.FiniteType K (P.ring j) := P.chart_finiteType j
  let : Algebra.FiniteType K R := Algebra.FiniteType.of_surjective z hz
  let G := AlgebraicClosure (FractionRing R)
  let g := (IsScalarTower.toAlgHom K R G).comp z
  have hnear : (1-ζ)*rankDimension m e n ≤ ((Algebra.trdeg K g.range).toNat : ℝ) := by
    have ht : Algebra.trdeg K g.range = Algebra.trdeg K R := generic_chart_trdeg z hz
    rw [ht]
    rw [(AffineRank.normal K R).1] at hdim
    have h := (Nat.cast_le (α := WithBot ℕ∞)).mp hdim
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  exact hR e n he hn K S G Y q D P j g hnear

end HilbertQuarter.QuotScheme
