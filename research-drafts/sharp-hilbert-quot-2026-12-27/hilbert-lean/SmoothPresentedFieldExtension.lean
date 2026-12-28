import SmoothAffinePresentedBounds
import ChartRank

/-! # Restriction of the actual presented Quot dimension under field extension -/

open AlgebraicGeometry
open scoped TensorProduct Cardinal

namespace HilbertQuarter.QuotScheme

open PolyModule SmoothJets Overlap ChartRing ChartPoints Parameters

attribute [local instance] ChartRing.varType

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {a e n : ℕ} (J : Ideal (Pol K a))

private theorem cutPatch_finiteType (i : Index a e n) :
    Algebra.FiniteType K ((presentedConditions (e := e) (n := n) J).A i) := by
  let D := presentedConditions (e := e) (n := n) J
  let : Algebra.FiniteType K (R i K false) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K (ChartRing.defining K i.L n false)) Ideal.Quotient.mk_surjective
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (D.ideal i))
    Ideal.Quotient.mk_surjective

set_option maxHeartbeats 1500000 in
private theorem cutPatch_restrict (i : Index a e n) :
    ringKrullDim ((presentedConditions (e := e) (n := n) (presentedIdeal (A := F) J)).A i) ≤
      ringKrullDim ((presentedConditions (e := e) (n := n) J).A i) := by
  let JF := presentedIdeal (A := F) J
  let A_F := (presentedConditions JF).A i
  let A_K := (presentedConditions J).A i
  let : Algebra.FiniteType F A_F := cutPatch_finiteType JF i
  let : Algebra.FiniteType K A_K := cutPatch_finiteType J i
  change ringKrullDim A_F ≤ ringKrullDim A_K
  rw [ringKrullDim,Order.krullDim]
  refine iSup_le fun chain => ?_
  obtain ⟨G,_,_,f,hd⟩ := AffineRank.point_of_le (A := A_F) F (Order.LTSeries.length_le_krullDim chain)
  let : Algebra K G := Algebra.compHom G (algebraMap K F)
  let : IsScalarTower K F G := IsScalarTower.of_algebraMap_eq' rfl
  let qF : R i F false →ₐ[F] A_F := Ideal.Quotient.mkₐ F ((presentedConditions JF).ideal i)
  let uF := f.comp qF
  let y := points F G i.L i.h false uF
  let uK := (points K G i.L i.h false).symm y
  have hy : points K G i.L i.h false uK = y := Equiv.apply_symm_apply _ _
  have hobj : obj i uK = obj i uF := by
    change (QuotFunctor.represents i.L K G i.h false uK).val =
      (QuotFunctor.represents i.L F G i.h false uF).val
    rw [Change.kernel_formula i.L i.h false uK, Change.kernel_formula i.L i.h false uF]
    exact congrArg (Border.moduleOf i.L) (congrArg Subtype.val hy)
  have hF : relationIdeal i JF ≤ RingHom.ker uF.toRingHom := by
    intro t ht
    have hzero : qF t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
    change f (qF t) = 0
    rw [hzero, map_zero]
  have hK : relationIdeal i J ≤ RingHom.ker uK.toRingHom := by
    rw [relationIdeal_kernel, Overlap.image_alg] at hF ⊢
    intro r hr j
    have hf := hF (MvPolynomial.map (algebraMap K F) r)
      (Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap K F)) hr) j
    change MvPolynomial.map (algebraMap F G) (MvPolynomial.map (algebraMap K F) r) •
      PolyModule.gen G a e j ∈ obj i uF at hf
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq, ← hobj] at hf
    exact hf
  let qK : R i K false →ₐ[K] A_K := Ideal.Quotient.mkₐ K ((presentedConditions J).ideal i)
  let k : A_K →ₐ[K] G := Ideal.Quotient.liftₐ ((presentedConditions J).ideal i) uK
    (fun t ht => RingHom.mem_ker.mp (hK ht))
  have hkrange : uK.range = k.range := by
    have heq : uK = k.comp qK := AlgHom.ext fun _ => rfl
    rw [heq]
    exact AffineRank.range_comp (K := K) (B := A_K) qK
      (Ideal.Quotient.mkₐ_surjective _ _) k
  have hfrange : uF.range = f.range :=
    AffineRank.range_comp (K := F) (B := A_F) qF (Ideal.Quotient.mkₐ_surjective _ _) f
  have hk := ChartRank.entries K i.L i.h false uK
  have hf := ChartRank.entries F i.L i.h false uF
  rw [hy, hkrange] at hk
  change count F y.val = _ at hf
  rw [hfrange] at hf
  exact AffineRank.le_of_point (K := K) (A := A_K) k
    (hd.trans (hf.ge.trans ((Parameters.restrict F y.val).trans hk.le)))

/-- Extending the base field cannot increase the Krull dimension of the actual
presented Quot scheme. The comparison uses normalized chart points and their
coordinate subalgebras, including for nonreduced presentations. -/
theorem presented_restrict_field :
    topologicalKrullDim (presentedConditions (e := e) (n := n) (presentedIdeal (A := F) J)).cutScheme ≤
      topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme := by
  rw [(presentedConditions (e := e) (n := n) (presentedIdeal (A := F) J)).cutPresentation.dim_eq,
    (presentedConditions (e := e) (n := n) J).cutPresentation.dim_eq]
  exact iSup_le fun i => le_iSup_of_le i (cutPatch_restrict (F := F) J i)

end HilbertQuarter.QuotScheme
