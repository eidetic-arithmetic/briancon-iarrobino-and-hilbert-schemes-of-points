import RelativeQuotSupport

/-! # Common principal neighborhoods for three whole-support charts -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace HilbertQuarter

/-- Three affine opens containing a finite set have a common principal
neighborhood containing that set. -/
theorem exists_common_principal_three_finite {X : Scheme} {U V W : X.Opens}
    {I : Type*} [Fintype I] (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (x : I → X) (hx : ∀ i, x i ∈ (U ⊓ V) ⊓ W) :
    ∃ (f : Γ(X,U)) (g : Γ(X,V)) (h : Γ(X,W)),
      X.basicOpen f = X.basicOpen g ∧ X.basicOpen f = X.basicOpen h ∧
        ∀ i, x i ∈ X.basicOpen f := by
  obtain ⟨f,g,hfg,hx₁⟩ := exists_common_principal_finite hU hV x (fun i => (hx i).1)
  obtain ⟨s,h,hsh,hx₂⟩ := exists_common_principal_finite (hU.basicOpen f) hW x
    (fun i => ⟨hx₁ i,(hx i).2⟩)
  let sg : Γ(X,X.basicOpen g) := X.presheaf.map (eqToHom hfg.symm).op s
  have hs : X.basicOpen sg = X.basicOpen s := by
    change X.basicOpen (X.presheaf.map (eqToHom hfg.symm).op s) = X.basicOpen s
    rw [Scheme.basicOpen_res]
    exact inf_eq_right.mpr ((X.basicOpen_le s).trans hfg.le)
  obtain ⟨f',hf'⟩ := hU.basicOpen_basicOpen_is_basicOpen f s
  obtain ⟨g',hg'⟩ := hV.basicOpen_basicOpen_is_basicOpen g sg
  exact ⟨f',g',h,hf'.trans (hs.symm.trans hg'.symm),hf'.trans hsh,
    fun i => hf'.symm ▸ hx₂ i⟩

namespace QuotScheme
open AffineTest PolyModule FieldPointDimension SmoothJets

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e n : ℕ} (A B C : AmbientModel q r)

/-- The neighborhood can be taken principal in each polynomial presentation. -/
theorem AmbientModel.common_principal_three {I : Type} [Fintype I] (x : I → X)
    (hx : ∀ i, x i ∈ (A.map.opensRange ⊓ B.map.opensRange) ⊓ C.map.opensRange) :
    ∃ g h k, A.principal g = B.principal h ∧ A.principal g = C.principal k ∧
      ∀ i, x i ∈ A.principal g := by
  obtain ⟨f,g,h,hfg,hfh,hs⟩ := exists_common_principal_three_finite
    (isAffineOpen_opensRange A.map) (isAffineOpen_opensRange B.map)
    (isAffineOpen_opensRange C.map) x hx
  obtain ⟨a,ha⟩ := A.exists_principal_of_section f
  obtain ⟨b,hb⟩ := B.exists_principal_of_section g
  obtain ⟨c,hc⟩ := C.exists_principal_of_section h
  exact ⟨a,b,c,ha.trans (hfg.trans hb.symm),ha.trans (hfh.trans hc.symm),fun i => ha.symm ▸ hs i⟩

/-- The principal tests common to all three presentations cover the whole
triple overlap. -/
theorem AmbientModel.commonOpens_three_eq_overlap :
    (⨆ c : {c : Pol K A.a × Pol K B.a × Pol K C.a //
      A.principal c.1 = B.principal c.2.1 ∧ A.principal c.1 = C.principal c.2.2},
      principalSupportOpen (e := e) (n := n) A.J c.val.1) = A.overlap B ⊓ A.overlap C := by
  apply le_antisymm
  · apply iSup_le
    intro c
    apply le_inf
    · rw [← A.commonOpens_eq_overlap B]
      exact le_iSup_of_le ⟨(c.val.1,c.val.2.1),c.property.1⟩ le_rfl
    · rw [← A.commonOpens_eq_overlap C]
      exact le_iSup_of_le ⟨(c.val.1,c.val.2.2),c.property.2⟩ le_rfl
  intro y hy
  let Y := A.scheme (e := e) (n := n)
  let base := (presentedConditions (e := e) (n := n) A.J).cutBase
  let k := Y.residueField y
  let a := Y.fromSpecResidueField y
  let : Algebra K k := (Spec.homEquivRingHom (a ≫ base)).toAlgebra
  let p : FieldPointDimension.Points base k := ⟨a,(Spec.map_preimage (a ≫ base)).symm⟩
  let G := AlgebraicClosure k
  let t := changeField (IsScalarTower.toAlgHom K k G) p
  have ht : t.val (default : affine G) = y := Y.fromSpecResidueField_apply y _
  obtain ⟨I,_,z,len,hz,hpos,_,N,hLen,hglue,hN⟩ := exists_supportOverlapOpen_iff A.J t
  have hyB : t.val (default : affine G) ∈ supportOverlapOpen A.J (A.map ⁻¹ᵁ B.map.opensRange) :=
    ht.symm ▸ hy.1
  have hyC : t.val (default : affine G) ∈ supportOverlapOpen A.J (A.map ⁻¹ᵁ C.map.opensRange) :=
    ht.symm ▸ hy.2
  obtain ⟨g,h,l,hgh,hgl,hx⟩ := A.common_principal_three B C
    (fun i => A.map (ambientSupportPoint A.J (z i))) (fun i =>
      ⟨⟨⟨_,rfl⟩,(hN _).mp hyB i⟩,(hN _).mp hyC i⟩)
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
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(g,h,l),hgh,hgl⟩,ht ▸ hq⟩

end QuotScheme
end HilbertQuarter
