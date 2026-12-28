import SmoothAffineDescent
import SmoothAffineLocalChart
import SmoothLocalCoordinates

/-! # Descent of smooth affine quotient kernels through principal charts -/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct BigOperators Cardinal

namespace HilbertQuarter.SmoothJets

open FieldPointDimension AffineTest PolyModule
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]


open Monomial ChartRing ChartPoints MatrixChart Jets

private theorem chart_descends {E G : Type} [Field E] [Field G] [Algebra E G]
    (B : IntermediateField E G) {m e n : ℕ} (L : Frame m e) [Finite (Col L)]
    (p : Ring E L n true →ₐ[E] G)
    (hp : ∀ i, entries (relations E L n true) p i ∈ B) :
    ∃ q : Ring E L n true →ₐ[E] B, B.val.comp q = p := by
  let P := MvPolynomial (Cell L) E
  let U := relations E L n true
  let v : Cell L → B := fun i => ⟨entries U p i,hp i⟩
  let a : P →ₐ[E] B := MvPolynomial.aeval v
  have ha : B.val.comp a = p.comp (Ideal.Quotient.mkₐ E (Ideal.span U)) := by
    calc
      B.val.comp a = MvPolynomial.aeval (entries U p) := by
        apply MvPolynomial.algHom_ext
        intro i
        change (MvPolynomial.aeval v (MvPolynomial.X i) : G) =
          MvPolynomial.aeval (entries U p) (MvPolynomial.X i)
        simp only [MvPolynomial.aeval_X, v]
      _ = _ := from_entries U p
  have hb (y : Ring E L n true) : p y ∈ B := by
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span U) y
    have h := AlgHom.congr_fun ha t
    exact h ▸ (a t).property
  exact ⟨p.codRestrict B.toSubalgebra hb,rfl⟩

theorem exists_etale_smooth_variables {m : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension (m+1) K S] :
    ∃ c : PolyModule.Pol K m →ₐ[K] S, c.Etale := by
  obtain ⟨c,hc⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial (m+1) K S
  let : Fintype (Var m) := ChartRing.varType m
  let E := MvPolynomial.renameEquiv K (Fintype.equivFinOfCardEq (ChartRing.var_card m))
  exact ⟨c.comp E.toAlgHom, RingHom.Etale.stableUnderComposition E.toRingHom c.toRingHom
    (RingHom.Etale.of_bijective E.bijective) hc⟩

/-- Actual support kernels, pointed jet coordinates, and a field
from which the original quotient can be reconstructed. -/
structure AffineSupportRecords {Y : Scheme.{0}} {q : Y ⟶ affine K} {G : Type}
    [Field G] [Algebra K G] (p : Points q G) {m e n : ℕ}
    (W : Submodule (G ⊗[K] S) (Fin e → G ⊗[K] S)) where
  l : ℕ
  x : Fin l → S →ₐ[K] G
  v : Fin l → ℕ
  distinct : Function.Injective x
  positive : ∀ i, 0 < v i
  lengths : (∑ i, v i) = n
  N : ∀ i, Submodule (Jet (relativeAugmentation (x i)) (v i))
    (Fin e → Jet (relativeAugmentation (x i)) (v i))
  localLength : ∀ i,
    Module.Finite G ((Fin e → Jet (relativeAugmentation (x i)) (v i)) ⧸ N i) ∧
    Module.finrank G ((Fin e → Jet (relativeAugmentation (x i)) (v i)) ⧸ N i) = v i
  reconstruct : glueSupport (fun i => RingHom.ker (relativeAugmentation (x i)).toRingHom ^ v i) N = W
  E : IntermediateField K G
  overhead : Algebra.trdeg K E ≤ (((m+1)*l : ℕ) : Cardinal)
  coordinate : ∀ i, PolynomialJet G m (v i) ≃ₐ[G] Jet (relativeAugmentation (x i)) (v i)
  L : Fin l → Frame m e
  valid : ∀ i, Valid (L i) (v i)
  a : ∀ i, letI := colType (L i) (valid i)
    Ring E (L i) (v i) true →ₐ[E] G
  kernel : ∀ i, letI := colType (L i) (valid i)
    coordinateSupportKernel (coordinate i) (valid i) (a i) = N i
  descends : ∀ B : IntermediateField E G,
    (∀ i, letI := colType (L i) (valid i)
      ∀ j, (ChartPoints.points E G (L i) (valid i) true (a i)).val j ∈ B) →
    ∃ u : Points q (B.restrictScalars K), changeField (B.restrictScalars K).val u = p

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- A smooth affine scheme with a free bundle satisfies the concrete
support-and-punctual-chart descent criterion. Each support point may use
its own principal standard-smooth neighborhood. -/
theorem smooth_affine_support_records {Y : Scheme.{0}} (q : Y ⟶ affine K)
    {m e n : ℕ} [SmoothOfRelativeDimension (m+1) (Spec.algebraMap K S)]
    (D : RepresentsAffineKernels (S := S) q e n)
    (G : Type) [Field G] [IsAlgClosed G] [Algebra K G] (p : Points q G) :
    Nonempty (AffineSupportRecords (m := m) (n := n) p (D.point G p).val) := by
  classical
  let W := (D.point G p).val
  let : Module.Finite G ((Fin e → G ⊗[K] S) ⧸ W) := (D.point G p).property.1
  obtain ⟨l,x,v,hx,hpos,hsum,N,hN,hglue⟩ := affine_relative_support_exact W
  choose d hd hsm using fun i : Fin l => smoothAffine_local_chart (m+1) (x i)
  let : ∀ i, Algebra.IsStandardSmoothOfRelativeDimension (m+1) K (Localization.Away (d i)) :=
    hsm
  let z (i : Fin l) := awaySection (d i) (x i) (hd i)
  obtain ⟨E,hE,hz⟩ := joint_support_field (r := m+1) (fun i => Localization.Away (d i)) z
  have hmem (i : Fin l) (a : S) : x i a ∈ E := by
    have h := hz i (algebraMap S (Localization.Away (d i)) a)
    change awaySection (d i) (x i) (hd i) (algebraMap S (Localization.Away (d i)) a) ∈ E at h
    simpa only [awaySection_algebraMap] using h
  choose c hc using fun i : Fin l =>
    exists_etale_smooth_variables (K := K) (S := Localization.Away (d i)) (m := m)
  have hchart (i : Fin l) : ∃ (L : Frame m e) (hL : Valid L (v i)),
      letI := colType L hL
      ∃ a : Ring E L (v i) true →ₐ[E] G,
        coordinateSupportKernel (awayPointedJetEquiv (d i) (c i) (hc i) (x i) (hd i) (hpos i))
          hL a = N i := by
    let : Module.Finite G ((Fin e → Jet (relativeAugmentation (x i)) (v i)) ⧸ N i) := (hN i).1
    exact exists_coordinateSupportKernel
      (awayPointedJetEquiv (d i) (c i) (hc i) (x i) (hd i) (hpos i)) (N i) (hN i).2
  choose L hL h using hchart
  choose a ha using h
  refine ⟨⟨l,x,v,hx,hpos,hsum.trans (D.point G p).property.2,N,hN,hglue,
    E,by simpa using hE,fun i => awayPointedJetEquiv (d i) (c i) (hc i) (x i) (hd i) (hpos i),
    L,hL,a,ha,?_⟩⟩
  intro B hB
  let B' := B.restrictScalars K
  let j : B' →ₐ[K] G := B'.val
  let xB (i : Fin l) : S →ₐ[K] B' := (x i).codRestrict B'.toSubalgebra (by
    intro s
    change x i s ∈ B
    exact B.algebraMap_mem (⟨x i s,hmem i s⟩ : E))
  have hxb : (fun i => j.comp (xB i)) = x := rfl
  have hdB (i : Fin l) : IsUnit (xB i (d i)) :=
    isUnit_iff_ne_zero.mpr (fun h => (hd i).ne_zero
      ((show x i (d i) = j (xB i (d i)) from rfl).trans ((congrArg j h).trans (map_zero j))))
  have hxB : Function.Injective xB := by
    intro i i' hi
    exact hx (by simpa only [← hxb] using congrArg (j.comp) hi)
  have hfield (i : Fin l) :
      letI := colType (L i) (hL i)
      ∃ b : Ring E (L i) (v i) true →ₐ[E] B, B.val.comp b = a i := by
    let : Fintype (Col (L i)) := colType (L i) (hL i)
    exact chart_descends B (L i) (a i) (hB i)
  choose b hb using hfield
  let N_B (i : Fin l) : Submodule (Jet (relativeAugmentation (xB i)) (v i))
      (Fin e → Jet (relativeAugmentation (xB i)) (v i)) :=
    letI := colType (L i) (hL i)
    coordinateSupportKernel (awayPointedJetEquiv (d i) (c i) (hc i) (xB i) (hdB i) (hpos i))
      (hL i) (b i)
  have hlength (i : Fin l) :
      Module.Finite B' ((Fin e → Jet (relativeAugmentation (xB i)) (v i)) ⧸ N_B i) ∧
        Module.finrank B' ((Fin e → Jet (relativeAugmentation (xB i)) (v i)) ⧸ N_B i) = v i := by
    let : Fintype (Col (L i)) := colType (L i) (hL i)
    exact coordinateSupportKernel_length
      (awayPointedJetEquiv (d i) (c i) (hc i) (xB i) (hdB i) (hpos i)) (hL i) (b i)
  let N_G (i : Fin l) : Submodule (Jet (relativeAugmentation (j.comp (xB i))) (v i))
      (Fin e → Jet (relativeAugmentation (j.comp (xB i))) (v i)) := N i
  have hcompat (i : Fin l) (u : Fin e → Jet (relativeAugmentation (xB i)) (v i))
      (hu : u ∈ N_B i) :
      (fun k => coefficientJetMap j (xB i) (v i) (u k)) ∈ N_G i := by
    let : Fintype (Col (L i)) := colType (L i) (hL i)
    have h' := coordinateSupportKernel_coefficient_mem (d i) (c i) (hc i)
      (xB i) (hdB i) (hpos i) (hL i) j B.val rfl (b i) u hu
    let vG := awayPointedJetEquiv (d i) (c i) (hc i) (x i) (hd i) (hpos i)
    have he : coordinateSupportKernel vG (hL i) (B.val.comp (b i)) = N_G i :=
      (congrArg (coordinateSupportKernel vG (hL i)) (hb i)).trans (ha i)
    exact he ▸ h'
  let J_B i := RingHom.ker (relativeAugmentation (xB i)).toRingHom ^ v i
  let W_B := glueSupport J_B N_B
  have hpw : Pairwise fun i i' => IsCoprime (J_B i) (J_B i') :=
    pairwise_augmentation_pow _ (relativeAugmentation_injective.comp hxB) v
  let : ∀ i, Module.Finite B' ((Fin e → Jet (relativeAugmentation (xB i)) (v i)) ⧸ N_B i) :=
    fun i => (hlength i).1
  let : ∀ i, Module.Finite G ((Fin e → Jet (relativeAugmentation (j.comp (xB i))) (v i)) ⧸ N_G i) :=
    fun i => (hN i).1
  let : Module.Finite B' ((Fin e → B' ⊗[K] S) ⧸ W_B) :=
    Module.Finite.equiv (glueSupportQuotientEquiv J_B hpw N_B).symm
  have hwlen : Module.finrank B' ((Fin e → B' ⊗[K] S) ⧸ W_B) = n := by
    rw [finrank_glueSupport J_B hpw N_B, ← hsum.trans (D.point G p).property.2]
    exact Finset.sum_congr rfl fun i _ => (hlength i).2
  let Q_B : AffineKernelPoint K S e n B' := ⟨W_B,inferInstance,hwlen⟩
  let pB := (D.point B').symm Q_B
  refine ⟨pB,(D.point G).injective (Subtype.ext ?_)⟩
  apply Submodule.restrictScalars_injective G (G ⊗[K] S) (Fin e → G ⊗[K] S)
  rw [D.natural _ _ j pB, show D.point B' pB = Q_B from Equiv.apply_symm_apply _ _]
  have hspan := glueSupport_coefficient_span j xB hxB v N_B N_G hcompat
    (fun i => (hN i).2.trans (hlength i).2.symm)
  exact hspan.trans (congrArg (Submodule.restrictScalars G) hglue)

theorem smooth_affine_quotientSupportDescent {Y : Scheme.{0}} (q : Y ⟶ affine K)
    {m e n : ℕ} [SmoothOfRelativeDimension (m+1) (Spec.algebraMap K S)]
    (D : RepresentsAffineKernels (S := S) q e n) :
    QuotientSupportDescent q m e n := by
  intro G _ _ _ p
  obtain ⟨B⟩ := smooth_affine_support_records q (m := m) D G p
  let x (i : Fin B.l) : Cell (B.L i) → G :=
    letI := colType (B.L i) (B.valid i)
    (ChartPoints.points B.E G (B.L i) (B.valid i) true (B.a i)).val
  refine ⟨B.l,B.v,B.E,B.positive,B.lengths,B.overhead,B.L,B.valid,x,?_,B.descends⟩
  intro i
  let := colType (B.L i) (B.valid i)
  exact (ChartPoints.points B.E G (B.L i) (B.valid i) true (B.a i)).property
end HilbertQuarter.SmoothJets
