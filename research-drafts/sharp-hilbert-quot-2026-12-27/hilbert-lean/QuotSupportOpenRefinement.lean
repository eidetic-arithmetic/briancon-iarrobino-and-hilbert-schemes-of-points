import QuotSupportMembership

/-! # Refinements and intersections of whole-support opens -/

noncomputable section
open AlgebraicGeometry CategoryTheory
set_option maxRecDepth 2048

namespace HilbertQuarter.QuotScheme
open AffineTest FieldPointDimension ChartRing Monomial Overlap PolyModule SmoothJets

variable {K : Type} [Field K] {m e n : ℕ} (J : Ideal (Pol K m))

local notation "D" => presentedConditions (e := e) (n := n) J

private theorem opens_le_of_geometric_points (U V : (D).cutScheme.Opens)
    (h : ∀ (G : Type) [Field G] [Algebra K G] [IsAlgClosed G]
      (t : FieldPointDimension.Points (D).cutBase G),
      t.val (default : affine G) ∈ U → t.val (default : affine G) ∈ V) : U ≤ V := by
  intro y hy
  let Y := (D).cutScheme
  let k := Y.residueField y
  let a := Y.fromSpecResidueField y
  let : Algebra K k := (Spec.homEquivRingHom (a ≫ (D).cutBase)).toAlgebra
  let p : FieldPointDimension.Points (D).cutBase k :=
    ⟨a, (Spec.map_preimage (a ≫ (D).cutBase)).symm⟩
  let G := AlgebraicClosure k
  let j := IsScalarTower.toAlgHom K k G
  let t := changeField j p
  have ht : t.val (default : affine G) = y := by
    change a (spec j.toRingHom (default : affine G)) = y
    exact Y.fromSpecResidueField_apply y _
  exact ht ▸ h G t (ht.symm ▸ hy)

/-- For a principal ambient open, the union in `supportOverlapOpen` is
already given by its own support determinant. -/
theorem supportOverlapOpen_basic (g : Pol K m) :
    supportOverlapOpen (e := e) (n := n) J (PrimeSpectrum.basicOpen (Ideal.Quotient.mk J g)) =
      principalSupportOpen J g := by
  apply le_antisymm
  · apply opens_le_of_geometric_points J
    intro G _ _ _ t ht
    obtain ⟨I, _, x, len, hx, hlen, _, N, hN, hglue, hopen⟩ :=
      exists_supportOverlapOpen_iff J t
    have hpoints := (hopen (PrimeSpectrum.basicOpen (Ideal.Quotient.mk J g))).mp ht
    let W := (presentedFieldPoints J t).val
    let : Module.Finite G ((Fin e → fiberRing (F := G) J) ⧸ W) :=
      (presentedFieldPoints J t).property.1
    rw [principalSupportOpen_iff_det, quotientAction_det_ne_zero_iff_support W x len N hx hglue
      (fun i => (hlen i).trans_eq (hN i).2.symm)]
    exact fun i => (ambientSupportPoint_mem_basic J (x i) g).mp (hpoints i)
  · exact le_iSup_of_le ⟨g, le_rfl⟩ le_rfl

/-- A quotient has support in an intersection precisely when its entire
support lies in each of the two opens. -/
theorem supportOverlapOpen_inf (U V : (affine (Pol K m ⧸ J)).Opens) :
    supportOverlapOpen (e := e) (n := n) J (U ⊓ V) =
      supportOverlapOpen J U ⊓ supportOverlapOpen J V := by
  apply le_antisymm <;> apply opens_le_of_geometric_points J
  · intro G _ _ _ t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hopen⟩ := exists_supportOverlapOpen_iff J t
    have h := (hopen (U ⊓ V)).mp ht
    exact ⟨(hopen U).mpr (fun i => (h i).1), (hopen V).mpr (fun i => (h i).2)⟩
  · intro G _ _ _ t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hopen⟩ := exists_supportOverlapOpen_iff J t
    exact (hopen (U ⊓ V)).mpr (fun i => ⟨(hopen U).mp ht.1 i, (hopen V).mp ht.2 i⟩)

/-- Intersecting two principal support opens uses the product of the
ambient denominators. -/
theorem principalSupportOpen_mul (g h : Pol K m) :
    principalSupportOpen (e := e) (n := n) J (g * h) =
      principalSupportOpen J g ⊓ principalSupportOpen J h := by
  let U : (affine (Pol K m ⧸ J)).Opens := PrimeSpectrum.basicOpen (Ideal.Quotient.mk J g)
  let V : (affine (Pol K m ⧸ J)).Opens := PrimeSpectrum.basicOpen (Ideal.Quotient.mk J h)
  calc
    _ = supportOverlapOpen J (U ⊓ V) := by
      rw [← supportOverlapOpen_basic J (g * h)]
      apply congrArg (supportOverlapOpen (e := e) (n := n) J)
      change PrimeSpectrum.basicOpen (Ideal.Quotient.mk J (g * h)) = _
      rw [map_mul]
      exact PrimeSpectrum.basicOpen_mul _ _
    _ = supportOverlapOpen J U ⊓ supportOverlapOpen J V := supportOverlapOpen_inf J U V
    _ = _ := congrArg₂ (· ⊓ ·) (supportOverlapOpen_basic J g) (supportOverlapOpen_basic J h)

theorem principalSupportOpen_mono {g h : Pol K m}
    (H : PrimeSpectrum.basicOpen (Ideal.Quotient.mk J g) ≤
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk J h)) :
    principalSupportOpen (e := e) (n := n) J g ≤ principalSupportOpen J h := by
  rw [← supportOverlapOpen_basic J g, ← supportOverlapOpen_basic J h]
  exact iSup_le fun a => le_iSup_of_le ⟨a.val, a.property.trans H⟩ le_rfl

end HilbertQuarter.QuotScheme
