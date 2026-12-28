import SmoothPresentedDenseOpenRigidity
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Dense-open rigidity for closed families in the glued affine Quot scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HilbertQuarter.FieldPointDimension

set_option maxHeartbeats 1500000 in
/-- A closed integral family has an affine chart preimage retaining any
specified finite lower bound on its dimension. -/
theorem AffinePresentation.closedFamily_chart {K : Type} [Field K] {Y X : Scheme.{0}}
    {q : Y ⟶ AffineTest.affine K} (D : AffinePresentation q)
    (f : X ⟶ Y) [IsClosedImmersion f] [IsIntegral X] {b : ℕ}
    (h : (b : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ∃ (i : D.I) (I : Ideal (D.ring i)), IsDomain (D.ring i ⧸ I) ∧
      (b : WithBot ℕ∞) ≤ ringKrullDim (D.ring i ⧸ I) ∧
      ∃ j : Spec (.of (D.ring i ⧸ I)) ⟶ X, IsOpenImmersion j ∧ DenseRange j ∧
        j ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ D.map i := by
  rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at h
  obtain ⟨c,hc⟩ := Order.le_krullDim_iff.mp h
  obtain ⟨i,y,hy⟩ := D.cover (f c.head)
  let _ : IsOpenImmersion (D.map i) := D.isOpen i
  obtain ⟨t,ht,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := D.map i)
    c.head y hy.symm
  let P := pullback f (D.map i)
  let L := pullback.fst f (D.map i)
  let R := pullback.snd f (D.map i)
  let _ : Nonempty P := ⟨t⟩
  let _ : IsIntegral P := isIntegral_of_isOpenImmersion L
  obtain ⟨I,E,hE⟩ := IsClosedImmersion.Spec_iff.mp (show IsClosedImmersion R by infer_instance)
  let _ : IsIntegral (Spec (.of (D.ring i ⧸ I))) := IsIntegral.of_isIso E.hom
  have hdom : IsDomain (D.ring i ⧸ I) := (affine_isIntegral_iff (.of (D.ring i ⧸ I))).mp inferInstance
  let j := E.inv ≫ L
  have hj : j ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ D.map i := by
    change (E.inv ≫ L) ≫ f = _
    rw [Category.assoc]
    change E.inv ≫ pullback.fst f (D.map i) ≫ f = _
    rw [pullback.condition]
    change E.inv ≫ R ≫ D.map i = _
    simp only [hE,Category.assoc,Iso.inv_hom_id_assoc]
  have hpoint : j (E.hom t) = c.head := by
    change (E.hom ≫ E.inv ≫ L) t = c.head
    simpa only [Iso.hom_inv_id_assoc] using ht
  have hjOpen : IsOpenImmersion j := inferInstance
  have hjDense : DenseRange j := j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _
  refine ⟨i,I,hdom,?_,j,hjOpen,hjDense,hj⟩
  have he : topologicalKrullDim (Spec (.of (D.ring i ⧸ I))) = ringKrullDim (D.ring i ⧸ I) :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  rw [← he,OpenAtlas.dim_points]
  refine le_iSup_of_le (E.hom t) ?_
  rw [← coheight_eq_of_isOpenImmersion j,hpoint,← hc]
  exact WithBot.coe_le_coe.mpr Order.length_le_coheight_head

end HilbertQuarter.FieldPointDimension

namespace HilbertQuarter.QuotScheme
open ChartRing PolyModule Overlap Mesh FieldPointDimension

set_option maxHeartbeats 3000000 in
/-- An integral closed family in the glued smooth affine Quot scheme has
a dense open carrying the uniform primary-jet conclusion. -/
theorem smooth_presented_uniform_closed_primary_family {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧
      ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K : Type) [Field K] (a : ℕ) (J : Ideal (Pol K a))
        [SmoothOfRelativeDimension (m+1) (Spec.algebraMap K (Pol K a ⧸ J))]
        (X : Scheme.{0}) (f : X ⟶ (presentedConditions (e := e) (n := n) J).cutScheme)
        [IsClosedImmersion f] [IsIntegral X],
        (⌈(1-ζ)*rankDimension m e n⌉₊ : WithBot ℕ∞) ≤ topologicalKrullDim X →
        let d := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
        ∃ (i : Index a e n) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra K R)
          (z : PresentedChart i J →ₐ[K] R) (j : Spec (.of R) ⟶ X),
          Function.Surjective z ∧ IsOpenImmersion j ∧ DenseRange j ∧
          j ≫ f = Spec.map (CommRingCat.ofHom z.toRingHom) ≫ (presentedConditions J).cutPatch i ∧
          ∃ (v : ℕ) (A : Finset (Fin e)), d ≤ v ∧
            (1-ε)*(n : ℝ) < v ∧ (1-ε)*(e : ℝ) ≤ (A.card : ℝ) ∧
            GeometricPresentedPrimaryOpen i J z v d A := by
  obtain ⟨ζ,hζ,H,hH,hRigidity⟩ := smooth_presented_uniform_primary_family hm hε hε'
  refine ⟨ζ,hζ,H,hH,?_⟩
  intro e n he hn K _ a J _ X f _ _ hdim
  let D := presentedConditions (e := e) (n := n) J
  obtain ⟨i,I,hDomain,hDim,j,hOpen,hDense,hComp⟩ := D.cutPresentation.closedFamily_chart f hdim
  let R := D.cutPresentation.ring i ⧸ I
  let π : PresentedChart i J →+* R := Ideal.Quotient.mk I
  let _ : IsDomain R := hDomain
  let _ : Algebra K R := (π.comp (algebraMap K (PresentedChart i J))).toAlgebra
  let z : PresentedChart i J →ₐ[K] R := ⟨π,fun _ => rfl⟩
  have hz : Function.Surjective z := Ideal.Quotient.mk_surjective (I := I)
  obtain ⟨v,A,hDepth,hLength,hRank,hFamily⟩ := hRigidity e n he hn K R a J i z hz hDim
  exact ⟨i,R,inferInstance,hDomain,inferInstance,z,j,hz,hOpen,hDense,hComp,
    v,A,hDepth,hLength,hRank,hFamily⟩

end HilbertQuarter.QuotScheme
