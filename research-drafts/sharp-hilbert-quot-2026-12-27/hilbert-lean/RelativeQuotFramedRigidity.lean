import RelativeQuotFramedAtlas
import SmoothPresentedClosedRigidity

/-! # Dense-open rigidity on the glued framed Quot scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.QuotScheme
open AffineTest Overlap PolyModule Mesh

private theorem exists_glued_patch_of_dimension (D : Scheme.GlueData.{0}) {Y : Scheme.{0}}
    (f : Y ⟶ D.glued) {b : ℕ} (hb : (b : WithBot ℕ∞) ≤ topologicalKrullDim Y) :
    ∃ i : D.J, Nonempty (pullback f (D.ι i) : Scheme.{0}) ∧
      (b : WithBot ℕ∞) ≤ topologicalKrullDim (pullback f (D.ι i) : Scheme.{0}) := by
  rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))] at hb
  obtain ⟨c,hc⟩ := Order.le_krullDim_iff.mp hb
  obtain ⟨i,y,hy⟩ := D.ι_jointly_surjective (f c.head)
  obtain ⟨t,ht,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := D.ι i) c.head y hy.symm
  refine ⟨i,⟨t⟩,?_⟩
  rw [OpenAtlas.dim_points]
  refine le_iSup_of_le t ?_
  rw [← coheight_eq_of_isOpenImmersion (pullback.fst f (D.ι i)),ht,← hc]
  exact WithBot.coe_le_coe.mpr Order.length_le_coheight_head

set_option maxHeartbeats 1500000 in
/-- A near-leading integral closed family in the glued framed Quot scheme
has the uniform dense-open primary-jet rigidity conclusion in an actual
normalized chart of one of its framed models. -/
theorem framedQuot_uniform_closed_primary_family {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧
      ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K : Type) [Field K] (X : Scheme.{0}) (q : X ⟶ affine K) (N : X.Modules),
        let D := framedQuotGlueData (q := q) (N := N) (r := m+1) (e := e) n
        ∀ (Y : Scheme.{0}) (f : Y ⟶ D.glued) [IsClosedImmersion f] [IsIntegral Y],
        (⌈(1-ζ)*rankDimension m e n⌉₊ : WithBot ℕ∞) ≤ topologicalKrullDim Y →
        let d := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
        ∃ (A : FramedModel (q := q) N (m+1) e) (i : Index A.a e n)
          (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra K R)
          (z : PresentedChart i A.J →ₐ[K] R) (j : Spec (.of R) ⟶ Y),
          Function.Surjective z ∧ IsOpenImmersion j ∧ DenseRange j ∧
          j ≫ f = Spec.map (CommRingCat.ofHom z.toRingHom) ≫
            (presentedConditions A.J).cutPatch i ≫ D.ι A ∧
          ∃ (v : ℕ) (P : Finset (Fin e)), d ≤ v ∧
            (1-ε)*(n : ℝ) < v ∧ (1-ε)*(e : ℝ) ≤ (P.card : ℝ) ∧
            GeometricPresentedPrimaryOpen i A.J z v d P := by
  obtain ⟨ζ,hζ,H,hH,hRigidity⟩ := smooth_presented_uniform_closed_primary_family hm hε hε'
  refine ⟨ζ,hζ,H,hH,?_⟩
  intro e n he hn K _ X q N
  dsimp only
  intro Y f _ _ hdim
  let D := framedQuotGlueData (q := q) (N := N) (r := m+1) (e := e) n
  obtain ⟨A,hA,hDim⟩ := exists_glued_patch_of_dimension D f hdim
  change FramedModel (q := q) N (m+1) e at A
  let _ : IsOpenImmersion (D.ι A) := D.ι_isOpenImmersion A
  let Z := pullback f (D.ι A)
  let L := pullback.fst f (D.ι A)
  let R : Z ⟶ (presentedConditions (e := e) (n := n) A.J).cutScheme := pullback.snd f (D.ι A)
  let _ : Nonempty Z := hA
  let _ : IsOpenImmersion L := inferInstanceAs (IsOpenImmersion (pullback.fst f (D.ι A)))
  have hR : IsClosedImmersion R := inferInstanceAs (IsClosedImmersion (pullback.snd f (D.ι A)))
  have hZ : IsIntegral Z := isIntegral_of_isOpenImmersion L
  have hL : DenseRange L := L.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _
  obtain ⟨i,T,_,_,_,z,j,hz,hjOpen,hjDense,hj,v,P,hd,hv,hP,hFamily⟩ :=
    @hRigidity e n he hn K _ A.a A.J A.smooth Z R hR hZ hDim
  let _ := hjOpen
  refine ⟨A,i,T,inferInstance,inferInstance,inferInstance,z,j ≫ L,hz,inferInstance,
    hL.comp hjDense L.continuous,?_,v,P,hd,hv,hP,hFamily⟩
  have hLR : L ≫ f = R ≫ D.ι A := pullback.condition
  calc
    (j ≫ L) ≫ f = j ≫ (L ≫ f) := Category.assoc _ _ _
    _ = j ≫ (R ≫ D.ι A) := congrArg (fun p => j ≫ p) hLR
    _ = (j ≫ R) ≫ D.ι A := (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom z.toRingHom) ≫ (presentedConditions A.J).cutPatch i) ≫ D.ι A :=
      congrArg (fun p => p ≫ D.ι A) hj
    _ = _ := Category.assoc _ _ _

end HilbertQuarter.QuotScheme
