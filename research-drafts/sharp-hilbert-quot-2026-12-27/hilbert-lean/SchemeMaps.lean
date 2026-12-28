import QuotScheme

/-!
# The base morphism and maps from affine test schemes

Every normalized chart is a scheme over the ground field, and its inclusion
in the glued scheme is a morphism over that field. Comparison of two
normalized quotients on an affine test scheme is exactly equality of their
polynomial kernels.
-/
noncomputable section
namespace HilbertQuarter.QuotScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Overlap AffineTest

variable (K : Type) [Field K] {m e n : ℕ} (p : Bool)

def basePatch (i : Index m e n) : patch K p i ⟶ affine K :=
  spec (algebraMap K _)

theorem over_base {T : Scheme.{0}} (i j : Index m e n)
    (a : T ⟶ patch K p i) (b : T ⟶ patch K p j)
    (h : a ≫ ι K p i = b ≫ ι K p j) :
    a ≫ basePatch K p i = b ≫ basePatch K p j := by
  apply (hom K T).injective
  rw [basePatch,basePatch,hom_post,hom_post]
  exact congrArg Prod.fst ((equal_iff K p i j a b).mp h)

def base (m e n : ℕ) : scheme K p m e n ⟶ affine K :=
  (atlas K p m e n).glue.openCover.glueMorphisms (basePatch K p)
    (fun i j => over_base K p i j _ _ pullback.condition)

@[reassoc] theorem patch_base (i : Index m e n) :
    ι K p i ≫ base K p m e n = basePatch K p i :=
  (atlas K p m e n).glue.openCover.ι_glueMorphisms _ _ i

section Affine
variable {A B : Type} [CommRing A] [CommRing B]

theorem hom_id : hom A (affine A) (𝟙 _) = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by
  change ((ΓSpec.adjunction.homEquiv _ (op (CommRingCat.of A))).symm (𝟙 _)).unop.hom = _
  rw [ΓSpec.adjunction.homEquiv_symm_id]
  rfl

theorem hom_spec (f : A →+* B) :
    hom A (affine B) (spec f) = (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp f := by
  have h := hom_post (𝟙 (affine B)) f
  rw [Category.id_comp,hom_id] at h
  exact h

theorem retract (i : Index m e n) (f : R i K p →+* A) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.comp
      (hom (R i K p) (affine A) (spec f)) = f := by
  rw [hom_spec,← RingHom.comp_assoc]
  have he : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom = RingHom.id A :=
    congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  rw [he,RingHom.id_comp]

theorem affine_eq (i j : Index m e n) (f : R i K p →+* A) (g : R j K p →+* A) :
    spec f ≫ ι K p i = spec g ≫ ι K p j ↔ Overlap.image i f = Overlap.image j g := by
  rw [equal_iff]
  unfold data
  constructor
  · intro h
    have hi := image_comp i (hom _ _ (spec f)) (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
    have hj := image_comp j (hom _ _ (spec g)) (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
    rw [retract,h] at hi
    rw [retract] at hj
    exact hi.trans hj.symm
  · intro h
    rw [hom_spec,hom_spec,image_comp,image_comp,h]

variable [Algebra K A]

def realize (i : Index m e n) (f : R i K p →ₐ[K] A) :
    affine A ⟶ scheme K p m e n := spec f.toRingHom ≫ ι K p i

theorem realize_eq (i j : Index m e n) (f : R i K p →ₐ[K] A) (g : R j K p →ₐ[K] A) :
    realize K p i f = realize K p j g ↔ obj i f = obj j g := by
  rw [realize,realize,affine_eq,image_alg,image_alg,Prod.mk.injEq,and_iff_right rfl]

theorem realize_base (i : Index m e n) (f : R i K p →ₐ[K] A) :
    realize K p i f ≫ base K p m e n = spec (algebraMap K A) := by
  rw [realize,Category.assoc,patch_base,basePatch,spec,spec,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun r => f.commutes r)

end Affine

end HilbertQuarter.QuotScheme
