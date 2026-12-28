import FieldPointDimension
import FieldQuotients
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Restricting the Quot atlas by compatible closed equations -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HilbertQuarter.QuotScheme
open AffineTest Overlap

variable {K : Type} [Field K] {m e n : ℕ}

/-- Closed equations on the normalized charts must agree on the common
polynomial quotient, over every affine ring of sections. -/
structure ClosedConditions (K : Type) [Field K] (m e n : ℕ) where
  ideal : ∀ i : Index m e n, Ideal (R i K false)
  agrees : ∀ {T : Scheme.{0}} {i j : Index m e n}
    (a : T ⟶ patch K false i) (b : T ⟶ patch K false j),
    data K false i a = data K false j b →
    (ideal i ≤ RingHom.ker (hom _ T a) ↔ ideal j ≤ RingHom.ker (hom _ T b))

namespace ClosedConditions

variable (D : ClosedConditions K m e n) (i j : Index m e n)

abbrev A := R i K false ⧸ D.ideal i
abbrev cut := affine (D.A i)

def includeCut : D.cut i ⟶ patch K false i :=
  spec (Ideal.Quotient.mk (D.ideal i))

theorem factor_iff {T : Scheme.{0}} (a : T ⟶ patch K false i) :
    (∃ b : T ⟶ D.cut i, b ≫ D.includeCut i = a) ↔
      D.ideal i ≤ RingHom.ker (hom _ T a) := by
  constructor
  · rintro ⟨b,rfl⟩ x hx
    change (hom _ T (b ≫ D.includeCut i)) x = 0
    rw [includeCut,hom_post,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  · intro h
    let f := Ideal.Quotient.lift (D.ideal i) (hom _ T a) (show ∀ x ∈ D.ideal i, _ from h)
    refine ⟨(hom _ T).symm f,(hom _ T).injective ?_⟩
    rw [includeCut,hom_post,Equiv.apply_symm_apply]
    exact RingHom.ext (fun _ => rfl)

theorem includeCut_injective {T : Scheme.{0}} :
    Function.Injective (fun a : T ⟶ D.cut i => a ≫ D.includeCut i) := by
  intro a b h
  apply (hom _ T).injective
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy := congrArg (fun f : T ⟶ patch K false i => hom _ T f y) h
  simp only [includeCut,hom_post,RingHom.comp_apply] at hy
  exact hy

abbrev cutDet : D.A i := Ideal.Quotient.mk _ (det i j K false)
abbrev cutOverlap := basic (D.cutDet i j)
abbrev cutInc : D.cutOverlap i j ⟶ D.cut i := inclusion (D.cutDet i j)

theorem cut_other :
    ∃ b : D.cutOverlap i j ⟶ D.cut j,
      data K false i (D.cutInc i j ≫ D.includeCut i) =
      data K false j (b ≫ D.includeCut j) := by
  let a := D.cutInc i j ≫ D.includeCut i
  have hu : IsUnit (hom _ _ a (det i j K false)) := by
    dsimp only [a]
    rw [includeCut,hom_post,RingHom.comp_apply]
    exact (mem_basic (D.cutDet i j) (D.cutInc i j)).mpr ⟨𝟙 _,Category.id_comp _⟩
  obtain ⟨b,hb⟩ := (QuotScheme.meets K false i j a).mpr ((mem_basic _ _).mp hu)
  have ha := (D.factor_iff i a).mp ⟨D.cutInc i j,rfl⟩
  obtain ⟨c,hc⟩ := (D.factor_iff j b).mpr ((D.agrees a b hb).mp ha)
  exact ⟨c,hc ▸ hb⟩

theorem cut_lift {T : Scheme.{0}} (a : T ⟶ D.cut i) (b : T ⟶ D.cut j)
    (h : data K false i (a ≫ D.includeCut i) = data K false j (b ≫ D.includeCut j)) :
    ∃ z : T ⟶ D.cutOverlap i j, z ≫ D.cutInc i j = a := by
  have hu := (mem_basic (det i j K false) (a ≫ D.includeCut i)).mpr
    ((QuotScheme.meets K false i j _).mp ⟨_,h⟩)
  rw [includeCut,hom_post,RingHom.comp_apply] at hu
  exact (mem_basic (D.cutDet i j) a).mp hu

abbrev cutAtlas : OpenAtlas.{0} where
  I := Index m e n
  U := D.cut
  value T := Value K (global T) m e
  point i a := data K false i (a ≫ D.includeCut i)
  injective i := (data_injective K false i).comp (D.includeCut_injective i)
  stable a b h g := by simpa only [Category.assoc] using
    (data_stable K false (a ≫ D.includeCut _) (b ≫ D.includeCut _) h g)
  V := D.cutOverlap
  ι := D.cutInc
  isOpen i j := inclusion_open (D.cutDet i j)
  other := D.cut_other
  lift {_ i j} a b h := D.cut_lift i j a b h

def cutScheme : Scheme.{0} := D.cutAtlas.glue.glued

def cutPatch (i : Index m e n) : D.cut i ⟶ D.cutScheme :=
  D.cutAtlas.glue.ι i

instance cutPatch_open (i : Index m e n) : IsOpenImmersion (D.cutPatch i) :=
  D.cutAtlas.glue.ι_isOpenImmersion i

theorem cut_equal_iff {T : Scheme.{0}} (a : T ⟶ D.cut i) (b : T ⟶ D.cut j) :
    a ≫ D.cutPatch i = b ≫ D.cutPatch j ↔
    data K false i (a ≫ D.includeCut i) = data K false j (b ≫ D.includeCut j) :=
  D.cutAtlas.glue_iff i j a b

def cutForget : D.cutScheme ⟶ scheme K false m e n :=
  D.cutAtlas.glue.openCover.glueMorphisms
    (fun i => D.includeCut i ≫ QuotScheme.ι K false i)
    (fun (i j : Index m e n) => by
      let a := pullback.fst (D.cutPatch i) (D.cutPatch j)
      let b := pullback.snd (D.cutPatch i) (D.cutPatch j)
      change a ≫ (D.includeCut i ≫ QuotScheme.ι K false i) =
        b ≫ (D.includeCut j ≫ QuotScheme.ι K false j)
      simp only [← Category.assoc]
      apply (QuotScheme.equal_iff K false i j _ _).mpr
      exact (D.cut_equal_iff i j a b).mp pullback.condition)

@[reassoc] theorem cutPatch_forget :
    D.cutPatch i ≫ D.cutForget = D.includeCut i ≫ QuotScheme.ι K false i :=
  D.cutAtlas.glue.openCover.ι_glueMorphisms _ _ i

def cutBase : D.cutScheme ⟶ affine K :=
  D.cutForget ≫ base K false m e n

@[reassoc] theorem cutPatch_base :
    D.cutPatch i ≫ D.cutBase = spec (algebraMap K (D.A i)) := by
  rw [cutBase, ← Category.assoc,cutPatch_forget,Category.assoc,patch_base,basePatch,includeCut]
  unfold spec
  rw [← Spec.map_comp]
  congr 1

noncomputable def cutPresentation : FieldPointDimension.AffinePresentation D.cutBase where
  I := Index m e n
  ring i := CommRingCat.of (D.A i)
  scalar i := algebraMap K (D.A i)
  finiteType i := by
    let _ := ChartRing.varType m
    let f := Ideal.Quotient.mkₐ K (D.ideal i)
    let _ : Algebra.FiniteType K (R i K false) := Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ K (ChartRing.defining K i.L n false)) Ideal.Quotient.mk_surjective
    let _ : Algebra.FiniteType K (D.A i) := Algebra.FiniteType.of_surjective f Ideal.Quotient.mk_surjective
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  map := D.cutPatch
  isOpen := D.cutPatch_open
  over := D.cutPatch_base
  cover := D.cutAtlas.glue.ι_jointly_surjective

section Field
variable {F : Type} [Field F] [Algebra K F]

def forgetPoint (a : FieldPointDimension.Points D.cutBase F) :
    QuotScheme.Points K false F m e n :=
  ⟨a.val ≫ D.cutForget, by rw [Category.assoc, ← cutBase, a.property]⟩

def InCut (a : QuotScheme.Points K false F m e n) : Prop :=
  ∃ (i : Index m e n) (f : R i K false →ₐ[K] F),
    D.ideal i ≤ RingHom.ker f.toRingHom ∧ realize K false i f = a.val

def cutRealize (f : D.A i →ₐ[K] F) : FieldPointDimension.Points D.cutBase F :=
  ⟨spec f.toRingHom ≫ D.cutPatch i, by
    rw [Category.assoc, cutPatch_base]
    unfold spec
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a => f.commutes a)⟩

theorem cut_factor (a : FieldPointDimension.Points D.cutBase F) :
    ∃ (i : Index m e n) (f : D.A i →ₐ[K] F), D.cutRealize i f = a := by
  obtain ⟨i,g,hg⟩ := D.cutPresentation.factor a
  let : Algebra K (D.cutPresentation.ring i) := D.cutPresentation.chartAlgebra i
  let f : D.A i →ₐ[K] F := ⟨g.toRingHom,fun a => g.commutes a⟩
  exact ⟨i,f,Subtype.ext (congrArg Subtype.val hg)⟩

private theorem cutForget_realize (f : D.A i →ₐ[K] F) :
    (D.forgetPoint (D.cutRealize i f)).val =
      realize K false i (f.comp (Ideal.Quotient.mkₐ K (D.ideal i))) := by
  change (spec f.toRingHom ≫ D.cutPatch i) ≫ D.cutForget = _
  rw [Category.assoc,cutPatch_forget,← Category.assoc]
  unfold includeCut realize spec
  rw [← Spec.map_comp]
  rfl

theorem cut_points_condition (a : FieldPointDimension.Points D.cutBase F) :
    D.InCut (D.forgetPoint a) := by
  obtain ⟨i,g,rfl⟩ := D.cut_factor a
  exact ⟨i,g.comp (Ideal.Quotient.mkₐ K (D.ideal i)),
    fun y hy => by change g (Ideal.Quotient.mk _ y) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy,map_zero],
    (D.cutForget_realize i g).symm⟩

/-- The field-valued points of the cut are exactly the points satisfying
the closed equations in a normalized chart. -/
def cutFieldEquiv :
    FieldPointDimension.Points D.cutBase F ≃
      {a : QuotScheme.Points K false F m e n // D.InCut a} := by
  apply Equiv.ofBijective (fun a => ⟨D.forgetPoint a,D.cut_points_condition a⟩)
  constructor
  · intro a b he
    obtain ⟨i,f,rfl⟩ := D.cut_factor a
    obtain ⟨j,g,rfl⟩ := D.cut_factor b
    have h := congrArg (fun p => p.val.val) he
    change (spec f.toRingHom ≫ D.cutPatch i) ≫ D.cutForget =
      (spec g.toRingHom ≫ D.cutPatch j) ≫ D.cutForget at h
    simp only [Category.assoc,cutPatch_forget] at h
    simp only [← Category.assoc] at h
    exact Subtype.ext ((D.cut_equal_iff i j _ _).mpr
      ((QuotScheme.equal_iff K false i j _ _).mp h))
  · rintro ⟨a,i,f,hf,ha⟩
    let g : D.A i →ₐ[K] F :=
      Ideal.Quotient.liftₐ (D.ideal i) f (fun _ h => hf h)
    refine ⟨D.cutRealize i g,Subtype.ext (Subtype.ext ?_)⟩
    rw [D.cutForget_realize,← ha]
    congr 1

end Field

end ClosedConditions
end HilbertQuarter.QuotScheme
