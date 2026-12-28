import PresentedQuotientEquations
import PresentedQuotientBaseChange
import SmoothSupportGluing

/-! # Field points of Quot on a presented affine algebra -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical TensorProduct
namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotFunctor Coverage

variable {K F : Type} [Field K] [Field F] [Algebra K F] {m e n : ℕ}
    (J : Ideal (Pol K m))

abbrev fiberIdeal : Ideal (Pol F m) := SmoothJets.presentedIdeal (A := F) J
abbrev fiberRing := Pol F m ⧸ (fiberIdeal (F := F) J)

private theorem mapped_ideal_le_iff (N : Kernel F m e) :
    (fiberIdeal (F := F) J • ⊤ : Kernel F m e) ≤ N ↔
    ∀ g ∈ J, ∀ j : Fin e,
      MvPolynomial.map (algebraMap K F) g • PolyModule.gen F m e j ∈ N := by
  constructor
  · intro h g hg j
    apply h
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hg) trivial
  · intro h
    let A : Ideal (Pol F m) :=
      { carrier := {g | ∀ j : Fin e, g • PolyModule.gen F m e j ∈ N}
        zero_mem' := fun j => by simp
        add_mem' := fun {a b} ha hb j => by rw [add_smul]; exact N.add_mem (ha j) (hb j)
        smul_mem' := fun r g hg j => by rw [smul_eq_mul, mul_smul]; exact N.smul_mem r (hg j) }
    have hA : fiberIdeal (F := F) J ≤ A := Ideal.map_le_iff_le_comap.mpr h
    apply Submodule.smul_le.mpr
    intro a ha v _
    have hv := (PolyModule.gen F m e).sum_repr v
    rw [← hv,Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact N.smul_mem _ (hA ha j)

private theorem ideal_pts_iff (a : QuotScheme.Points K false F m e n) :
    (presentedConditions J).InCut a ↔
      (fiberIdeal (F := F) J • ⊤ : Kernel F m e) ≤ (fieldPoint K false F a).val := by
  rw [mapped_ideal_le_iff]
  constructor
  · rintro ⟨i,f,hf,hreal⟩
    rw [fieldPoint_eq K false F a i f hreal]
    change relationIdeal i J ≤ RingHom.ker f.toRingHom at hf
    have heq := (relationIdeal_kernel i J f.toRingHom).mp hf
    rwa [Overlap.image_alg] at heq
  · intro h
    obtain ⟨i,f,hreal⟩ := QuotScheme.factor K false F a
    refine ⟨i,f,?_ ,hreal⟩
    change relationIdeal i J ≤ RingHom.ker f.toRingHom
    rw [relationIdeal_kernel,Overlap.image_alg]
    rw [fieldPoint_eq K false F a i f hreal] at h
    exact h

/-- For every coefficient field the cut atlas classifies exactly finite
quotients killed by the relations of the ambient algebra. -/
def presentedPolynomialPoints :
    FieldPointDimension.Points (presentedConditions (e := e) (n := n) J).cutBase F ≃
      {N : {N : Kernel F m e // QuotPoint n false N} //
        (fiberIdeal (F := F) J • ⊤ : Kernel F m e) ≤ N.val} :=
  (presentedConditions J).cutFieldEquiv.trans
    ((fieldEquiv K false F m e n).subtypeEquiv (ideal_pts_iff J))

section Reduce
open SmoothJets

variable (I : Ideal (Pol F m))

private theorem reduction_surjects :
    Function.Surjective (reduceSupport (e := e) I) := by
  intro u
  choose v hv using fun j => Ideal.Quotient.mk_surjective (u j)
  exact ⟨v,funext hv⟩

private def reduction_quotient (W : Kernel F m e)
    (hW : (I • ⊤ : Kernel F m e) ≤ W) :
    QuotFunctor.Target W ≃ₗ[F] ((Fin e → Pol F m ⧸ I) ⧸ Submodule.map (reduceSupport I) W) := by
  let W' := Submodule.map (reduceSupport I) W
  let f := (W'.mkQ.restrictScalars F).comp (reduceSupportLinear I)
  have hker : LinearMap.ker f = W.restrictScalars F := by
    ext x
    rw [LinearMap.mem_ker]
    change W'.mkQ (reduceSupport I x) = 0 ↔ x ∈ W
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change x ∈ Submodule.comap (reduceSupport I) W' ↔ x ∈ W
    rw [Submodule.comap_map_eq,ker_reduceSupport,sup_eq_left.mpr hW]
  have hf : Function.Surjective f := W'.mkQ_surjective.comp (reduction_surjects I)
  let E := f.quotKerEquivOfSurjective hf
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans E

private def reduceKernels :
    {W : {W : Kernel F m e // QuotPoint n false W} // (I • ⊤ : Kernel F m e) ≤ W.val} ≃
      {V : Submodule (Pol F m ⧸ I) (Fin e → Pol F m ⧸ I) //
        Module.Finite F ((Fin e → Pol F m ⧸ I) ⧸ V) ∧
        Module.finrank F ((Fin e → Pol F m ⧸ I) ⧸ V) = n} where
  toFun W :=
    let E := reduction_quotient I W.val.val W.property
    let _ := W.val.property.1
    ⟨Submodule.map (reduceSupport I) W.val.val,Module.Finite.equiv E,
      E.finrank_eq.symm.trans W.val.property.2.1⟩
  invFun V := by
    let W := Submodule.comap (reduceSupport I) V.val
    have hW : (I • ⊤ : Kernel F m e) ≤ W := by
      rw [← ker_reduceSupport]
      exact Submodule.comap_mono bot_le
    have he : Submodule.map (reduceSupport I) W = V.val :=
      Submodule.map_comap_eq_of_surjective (reduction_surjects I) _
    let E := (reduction_quotient I W hW).trans
      ((Submodule.quotEquivOfEq _ _ he).restrictScalars F)
    let _ := V.property.1
    exact ⟨⟨W,Module.Finite.equiv E.symm,E.finrank_eq.trans V.property.2,by simp⟩,hW⟩
  left_inv W := by
    apply Subtype.ext
    apply Subtype.ext
    change Submodule.comap (reduceSupport I) (Submodule.map (reduceSupport I) W.val.val) = W.val.val
    rw [Submodule.comap_map_eq,ker_reduceSupport,sup_eq_left.mpr W.property]
  right_inv V := Subtype.ext (Submodule.map_comap_eq_of_surjective (reduction_surjects I) _)

/-- Points of the actual cut Quot scheme, expressed as stable quotient
kernels over the base-changed presented affine algebra. -/
def presentedFieldPoints :
    FieldPointDimension.Points (presentedConditions (e := e) (n := n) J).cutBase F ≃
      {V : Submodule (fiberRing (F := F) J) (Fin e → fiberRing (F := F) J) //
        Module.Finite F ((Fin e → fiberRing (F := F) J) ⧸ V) ∧
        Module.finrank F ((Fin e → fiberRing (F := F) J) ⧸ V) = n} :=
  (presentedPolynomialPoints J).trans (reduceKernels (fiberIdeal (F := F) J))

end Reduce

end HilbertQuarter.QuotScheme
