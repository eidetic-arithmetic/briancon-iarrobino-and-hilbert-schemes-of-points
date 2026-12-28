import RelativeQuotAmbient
import QuotSupportMembership

/-! # The overlap of two whole-support Quot opens -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HilbertQuarter.QuotScheme

open AffineTest FieldPointDimension SmoothJets

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e n : ℕ} (A B : AmbientModel q r)

abbrev AmbientModel.scheme := (presentedConditions (e := e) (n := n) A.J).cutScheme

def AmbientModel.overlap : (A.scheme (e := e) (n := n)).Opens :=
  supportOverlapOpen A.J (A.map ⁻¹ᵁ B.map.opensRange)

def AmbientModel.commonOpens : (A.scheme (e := e) (n := n)).Opens :=
  ⨆ c : {c : PolyModule.Pol K A.a × PolyModule.Pol K B.a //
      A.principal c.1 = B.principal c.2}, principalSupportOpen A.J c.val.1

private theorem AmbientModel.principal_preimage_le {g : PolyModule.Pol K A.a}
    {h : PolyModule.Pol K B.a} (H : A.principal g = B.principal h) :
    PrimeSpectrum.basicOpen (A.denominator g) ≤ A.map ⁻¹ᵁ B.map.opensRange := by
  intro x hx
  change A.map x ∈ B.map.opensRange
  have hm : A.map x ∈ A.principal g := by
    rw [A.principal_eq]
    exact ⟨x,hx,rfl⟩
  rw [H,B.principal_eq] at hm
  obtain ⟨y,_,hy⟩ := hm
  exact ⟨y,hy⟩

/-- The overlap is covered by the support opens coming from
neighborhoods that are principal in both ambient affine models. -/
theorem AmbientModel.commonOpens_eq_overlap :
    A.commonOpens (e := e) (n := n) B = A.overlap B := by
  apply le_antisymm
  · apply iSup_le
    intro c
    exact le_iSup_of_le ⟨c.val.1,A.principal_preimage_le B c.property⟩ le_rfl
  intro y hy
  let Y := A.scheme (e := e) (n := n)
  let base := (presentedConditions (e := e) (n := n) A.J).cutBase
  let k := Y.residueField y
  let a := Y.fromSpecResidueField y
  let : Algebra K k := (Spec.homEquivRingHom (a ≫ base)).toAlgebra
  let p : FieldPointDimension.Points base k := ⟨a,(Spec.map_preimage (a ≫ base)).symm⟩
  let G := AlgebraicClosure k
  let j := IsScalarTower.toAlgHom K k G
  let t := changeField j p
  have ht : t.val (default : affine G) = y := by
    change a (spec j.toRingHom (default : affine G)) = y
    exact Y.fromSpecResidueField_apply y _
  obtain ⟨I,_,z,len,hz,hpos,_,N,hLen,hglue,hN⟩ := exists_supportOverlapOpen_iff A.J t
  have hy' : t.val (default : affine G) ∈ supportOverlapOpen A.J (A.map ⁻¹ᵁ B.map.opensRange) := by
    rw [ht]
    exact hy
  obtain ⟨g,h,hgh,hx⟩ := A.common_principal B
    (fun i => A.map (ambientSupportPoint A.J (z i))) (fun i =>
      ⟨⟨_,rfl⟩,(hN (A.map ⁻¹ᵁ B.map.opensRange)).mp hy' i⟩)
  have hpoints (i : I) : ambientSupportPoint A.J (z i) ∈ PrimeSpectrum.basicOpen (A.denominator g) := by
    have hxi := hx i
    rw [A.principal_eq] at hxi
    obtain ⟨u,hu,he⟩ := hxi
    exact A.map.isOpenEmbedding.injective he ▸ hu
  have hq : t.val (default : affine G) ∈ principalSupportOpen A.J g := by
    let W := (presentedFieldPoints A.J t).val
    let : Module.Finite G ((Fin e → fiberRing (F := G) A.J) ⧸ W) :=
      (presentedFieldPoints A.J t).property.1
    rw [principalSupportOpen_iff_det,quotientAction_det_ne_zero_iff_support W z len N hz hglue
      (fun i => (hpos i).trans_eq (hLen i).2.symm)]
    exact fun i => (ambientSupportPoint_mem_basic A.J (z i) g).mp (hpoints i)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(g,h),hgh⟩, ht ▸ hq⟩

end HilbertQuarter.QuotScheme
