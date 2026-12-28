import SmoothAffineLengths
import SmoothSupportCost
import SmoothKernelDescent
import SmoothMovingBounds
import SmoothLocalQuotients

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct BigOperators Cardinal

namespace HilbertQuarter.SmoothJets

open FieldPointDimension AffineTest PolyModule

/-- Finite-colength stable kernels on the base change of an affine free bundle. -/
def AffineKernelPoint (K S : Type) [Field K] [CommRing S] [Algebra K S]
    (e n : ℕ) (F : Type) [Field F] [Algebra K F] :=
  { W : Submodule (F ⊗[K] S) (Fin e → F ⊗[K] S) //
    Module.Finite F ((Fin e → F ⊗[K] S) ⧸ W) ∧
      Module.finrank F ((Fin e → F ⊗[K] S) ⧸ W) = n }

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

/-- A scheme classifies the actual affine finite-colength kernels if it gives the
ordinary field-valued quotient functor, including extension of the kernel. -/
structure RepresentsAffineKernels {Y : Scheme.{0}} (q : Y ⟶ affine K) (e n : ℕ) where
  point : ∀ (F : Type) [Field F] [Algebra K F], Points q F ≃ AffineKernelPoint K S e n F
  natural : ∀ (F G : Type) [Field F] [Field G] [Algebra K F] [Algebra K G]
    (j : F →ₐ[K] G) (p : Points q F),
    ((point G (changeField j p)).val.restrictScalars G) =
      Submodule.span G (coefficientVector (S := S) j '' (point F p).val)

section Relative

variable {G : Type} [Field G] [Algebra K G] {e : ℕ}

private def augmentationPoint (u : G ⊗[K] S →ₐ[G] G) : S →ₐ[K] G :=
  (u.restrictScalars K).comp Algebra.TensorProduct.includeRight

@[simp] private theorem relativeAugmentation_augmentationPoint (u : G ⊗[K] S →ₐ[G] G) :
    relativeAugmentation (augmentationPoint u) = u := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    change relativeAugmentation (augmentationPoint u) (a ⊗ₜ[K] (1 : S)) =
      u (algebraMap G (G ⊗[K] S) a)
    simp only [relativeAugmentation_tmul, map_one, mul_one]
    exact (u.commutes a).symm
  · apply AlgHom.ext
    intro s
    change relativeAugmentation (augmentationPoint u) ((1 : G) ⊗ₜ[K] s) = _
    rw [relativeAugmentation_tmul, one_mul]
    rfl

/-- A finite quotient over a field extension has actual support jets of the
base-changed affine algebra, indexed by the finite support set. -/
theorem affine_relative_support_exact [IsAlgClosed G] (W : Submodule (G ⊗[K] S) (Fin e → G ⊗[K] S))
    [Module.Finite G ((Fin e → G ⊗[K] S) ⧸ W)] :
    ∃ (l : ℕ) (x : Fin l → S →ₐ[K] G) (len : Fin l → ℕ),
      Function.Injective x ∧ (∀ i, 0 < len i) ∧
      (∑ i, len i) = Module.finrank G ((Fin e → G ⊗[K] S) ⧸ W) ∧
      ∃ (N : ∀ i, Submodule (Jet (relativeAugmentation (x i)) (len i))
          (Fin e → Jet (relativeAugmentation (x i)) (len i))),
        (∀ i, Module.Finite G ((Fin e → Jet (relativeAugmentation (x i)) (len i)) ⧸ N i) ∧
          Module.finrank G ((Fin e → Jet (relativeAugmentation (x i)) (len i)) ⧸ N i) = len i) ∧
        glueSupport (fun i => RingHom.ker (relativeAugmentation (x i)).toRingHom ^ len i) N = W := by
  obtain ⟨I,_,u,v,hu,hv,hsum,N,hN,hg⟩ := affine_support_exact (K := G) W
  let l := Fintype.card I
  let E : Fin l ≃ I := (Fintype.equivFin I).symm
  let x i := augmentationPoint (u (E i))
  let len i := v (E i)
  have haug : (fun i => relativeAugmentation (x i)) = u ∘ E :=
    funext fun _ => relativeAugmentation_augmentationPoint _
  have hx : Function.Injective x := by
    intro i j h
    apply E.injective
    apply hu
    exact (relativeAugmentation_augmentationPoint _).symm.trans
      ((congrArg relativeAugmentation h).trans (relativeAugmentation_augmentationPoint _))
  refine ⟨l,x,len,hx,fun i => hv (E i),?_,?_⟩
  · rw [← hsum]
    exact Fintype.sum_equiv E _ _ (fun _ => rfl)
  · let R (a : Fin l → (G ⊗[K] S →ₐ[G] G)) : Prop :=
      ∃ (M : ∀ i, Submodule (Jet (a i) (len i)) (Fin e → Jet (a i) (len i))),
        (∀ i, Module.Finite G ((Fin e → Jet (a i) (len i)) ⧸ M i) ∧
          Module.finrank G ((Fin e → Jet (a i) (len i)) ⧸ M i) = len i) ∧
        glueSupport (fun i => RingHom.ker (a i).toRingHom ^ len i) M = W
    change R (fun i => relativeAugmentation (x i))
    rw [haug]
    refine ⟨fun i => N (E i),fun i => hN (E i),?_⟩
    rw [← hg]
    ext a
    simp only [mem_glueSupport, Function.comp_apply]
    exact ⟨fun h i => by obtain ⟨j,rfl⟩ := E.surjective i; exact h j,
      fun h i => h (E i)⟩

end Relative

section Reconstruction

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

private theorem exists_etale_project_variables {m : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension (m+1) K S] :
    ∃ c : PolyModule.Pol K m →ₐ[K] S, c.Etale := by
  obtain ⟨c,hc⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial (m+1) K S
  let : Fintype (Var m) := ChartRing.varType m
  let E := MvPolynomial.renameEquiv K (Fintype.equivFinOfCardEq (ChartRing.var_card m))
  exact ⟨c.comp E.toAlgHom, RingHom.Etale.stableUnderComposition E.toRingHom c.toRingHom
    (RingHom.Etale.of_bijective E.bijective) hc⟩

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- For a standard smooth affine algebra and a free bundle, the field-natural
quotient-kernel representation implies the concrete support-and-punctual-chart
descent criterion. -/
theorem affine_quotientSupportDescent {Y : Scheme.{0}} (q : Y ⟶ affine K)
    {m e n : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension (m+1) K S]
    (D : RepresentsAffineKernels (S := S) q e n) :
    QuotientSupportDescent q m e n := by
  classical
  intro G _ _ _ p
  let W := (D.point G p).val
  let : Module.Finite G ((Fin e → G ⊗[K] S) ⧸ W) := (D.point G p).property.1
  obtain ⟨l,x,v,hx,hpos,hsum,N,hN,hglue⟩ := affine_relative_support_exact W
  obtain ⟨E,hE,hmem⟩ := joint_support_field (r := m+1) (fun _ : Fin l => S) x
  obtain ⟨c,hc⟩ := exists_etale_project_variables (K := K) (S := S) (m := m)
  have hchart (i : Fin l) : ∃ (L : Frame m e) (hL : Valid L (v i)),
      letI := colType L hL
      ∃ a : Ring E L (v i) true →ₐ[E] G, chartSupportKernel c hc (x i) (hpos i) hL a = N i := by
    let : Module.Finite G ((Fin e → Jet (relativeAugmentation (x i)) (v i)) ⧸ N i) := (hN i).1
    exact exists_chartSupportKernel c hc (x i) (hpos i) (N i) (hN i).2
  choose L hL h using hchart
  choose a ha using h
  refine ⟨l,v,E,hpos,hsum.trans (D.point G p).property.2,by simpa using hE,?_⟩
  let t (i : Fin l) : Cell (L i) → G :=
    letI := colType (L i) (hL i)
    (ChartPoints.points E G (L i) (hL i) true (a i)).val
  refine ⟨L,hL,t,(fun i => by
    let : Fintype (Col (L i)) := colType (L i) (hL i)
    exact (ChartPoints.points E G (L i) (hL i) true (a i)).property),?_⟩
  intro B hB
  let B' := B.restrictScalars K
  let j : B' →ₐ[K] G := B'.val
  let xB (i : Fin l) : S →ₐ[K] B' := (x i).codRestrict B'.toSubalgebra (by
    intro s
    change x i s ∈ B
    exact B.algebraMap_mem (⟨x i s,hmem i s⟩ : E))
  have hxb : (fun i => j.comp (xB i)) = x := rfl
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
    chartSupportKernel c hc (xB i) (hpos i) (hL i) (b i)
  have hlength (i : Fin l) :
      Module.Finite B' ((Fin e → Jet (relativeAugmentation (xB i)) (v i)) ⧸ N_B i) ∧
        Module.finrank B' ((Fin e → Jet (relativeAugmentation (xB i)) (v i)) ⧸ N_B i) = v i := by
    let : Fintype (Col (L i)) := colType (L i) (hL i)
    exact chartSupportKernel_length c hc (xB i) (hpos i) (hL i) (b i)
  let N_G (i : Fin l) : Submodule (Jet (relativeAugmentation (j.comp (xB i))) (v i))
      (Fin e → Jet (relativeAugmentation (j.comp (xB i))) (v i)) := N i
  have hcompat (i : Fin l) (u : Fin e → Jet (relativeAugmentation (xB i)) (v i))
      (hu : u ∈ N_B i) :
      (fun k => coefficientJetMap j (xB i) (v i) (u k)) ∈ N_G i := by
    let : Fintype (Col (L i)) := colType (L i) (hL i)
    have h' := chartSupportKernel_coefficient_mem c hc (xB i) (hpos i) (hL i)
      j B.val rfl (b i) u hu
    have he : chartSupportKernel c hc (x i) (hpos i) (hL i) (B.val.comp (b i)) = N_G i :=
      (congrArg (chartSupportKernel c hc (x i) (hpos i) (hL i)) (hb i)).trans (ha i)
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

end Reconstruction

end HilbertQuarter.SmoothJets
