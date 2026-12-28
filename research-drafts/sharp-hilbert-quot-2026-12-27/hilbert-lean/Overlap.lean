import BaseChange
import Mathlib.LinearAlgebra.Determinant

/-!
# A change of monomial basis is a principal open condition

The determinant is an element of the first chart ring.  Its image in an
arbitrary coefficient algebra is a unit precisely when the new terms form
a basis for the same polynomial module quotient.
-/
noncomputable section
namespace HilbertQuarter.Overlap
open MatrixChart Jets ChartRing ChartPoints PolyModule QuotFunctor MvPolynomial KrullChart

structure Index (m e n : ℕ) where
  L : Frame m e
  h : Valid L n

variable {m e n : ℕ} (i j : Index m e n)

instance cols : Fintype (Col i.L) := colType _ i.h

def change : Col i.L ≃ Col j.L :=
  Fintype.equivOfCardEq ((col_card _ i.h).trans (col_card _ j.h).symm)

abbrev R (K : Type) [Field K] (p : Bool) := ChartRing.Ring K i.L n p

variable {K : Type} [Field K] {A : Type*} [CommRing A] {p : Bool}

variable (K p) in
def mat : Matrix (Col i.L) (Col i.L) (R i K p) :=
  fun a b => Ideal.Quotient.mkₐ K _
    (poly (evalTerm i.L (change i j b).val a))

variable (K p) in
def det : R i K p := by
  classical
  exact (mat i j K p).det

section OverK
variable [Algebra K A] (f : R i K p →ₐ[K] A)

abbrev obj : Kernel A m e := (represents i.L K A i.h p f).val

def reindex (A : Type*) [CommRing A] : Space i.L A ≃ₗ[A] Space j.L A :=
  (basis i.L A).equiv (basis j.L A) (change i j)

def comparison : Module.End A (Space i.L A) :=
  let x := points K A i.L i.h p f
  (PolyModule.read _ x.property.1 (generators i.L x.val)).comp
    ((sectionMap j.L A).comp (reindex i j A).toLinearMap)

theorem factorization :
    (basisMap i.L (obj i f)).comp (comparison i j f) =
      (basisMap j.L (obj i f)).comp (reindex i j A).toLinearMap := by
  apply LinearMap.ext
  intro u
  exact modulo i.L _ _ (points K A i.L i.h p f).property (sectionMap j.L A (reindex i j A u))

theorem matrix_eq [DecidableEq (Col i.L)] :
    f.toRingHom.mapMatrix (mat i j K p) =
      LinearMap.toMatrix (basis i.L A) (basis i.L A) (comparison i j f) := by
  ext a b
  change f (Ideal.Quotient.mkₐ K _
    (poly (evalTerm i.L (change i j b).val a))) = _
  refine (DFunLike.congr_fun (from_entries (relations K i.L n p) f)
    (poly (evalTerm i.L (change i j b).val a))).symm.trans ?_
  rw [evalTerm,eval_vec i.L i.h,
    LinearMap.toMatrix_apply,Pi.basisFun_repr]
  rw [comparison,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    reindex,Module.Basis.equiv_apply,sectionMap_basis,term,read_vector]
  rfl

theorem isUnit_iff :
    IsUnit (f (det i j K p)) ↔ InChart j.L n p (obj i f) := by
  classical
  have h := (represents i.L K A i.h p f).property
  change IsUnit (f.toRingHom (mat i j K p).det) ↔ _
  rw [RingHom.map_det,matrix_eq,LinearMap.det_toMatrix,← LinearMap.isUnit_iff_isUnit_det,
    Module.End.isUnit_iff]
  have hb : Function.Bijective (basisMap i.L (obj i f)) := h.1
  have ht : Function.Bijective (comparison i j f) ↔
      Function.Bijective (basisMap j.L (obj i f)) := by
    rw [← hb.of_comp_iff' (comparison i j f)]
    change Function.Bijective ((basisMap i.L (obj i f)).comp (comparison i j f)) ↔ _
    rw [factorization]
    exact Function.Bijective.of_comp_iff (basisMap j.L (obj i f)) (reindex i j A).bijective
  exact ⟨fun hu => ⟨ht.mp hu,h.2⟩, fun h' => ht.mpr h'.1⟩

theorem exists_point_iff :
    IsUnit (f (det i j K p)) ↔ ∃ g : R j K p →ₐ[K] A, obj i f = obj j g := by
  rw [isUnit_iff]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (represents j.L K A j.h p).surjective ⟨_,h⟩
    exact ⟨g,(congrArg Subtype.val hg).symm⟩
  · rintro ⟨g,hg⟩
    rw [hg]
    exact (represents j.L K A j.h p g).property

end OverK
end HilbertQuarter.Overlap
