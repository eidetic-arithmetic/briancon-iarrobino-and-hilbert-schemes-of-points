import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Maps to an affine scheme on an arbitrary test scheme
-/
noncomputable section

namespace HilbertQuarter.AffineTest
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {A B : Type u} [CommRing A] [CommRing B] {S T : Scheme.{u}}

abbrev affine (A : Type u) [CommRing A] := Spec (CommRingCat.of A)
abbrev global (T : Scheme.{u}) := Γ(T, ⊤)

def spec (f : A →+* B) : affine B ⟶ affine A := Spec.map (CommRingCat.ofHom f)

def hom (A : Type u) [CommRing A] (T : Scheme.{u}) :
    (T ⟶ affine A) ≃ (A →+* global T) where
  toFun a := ((ΓSpec.adjunction.homEquiv T (op (CommRingCat.of A))).symm a).unop.hom
  invFun f := (ΓSpec.adjunction.homEquiv T (op (CommRingCat.of A))) (CommRingCat.ofHom f).op
  left_inv a := (ΓSpec.adjunction.homEquiv T (op (CommRingCat.of A))).apply_symm_apply a
  right_inv f := by
    exact congrArg (fun x : Scheme.Γ.rightOp.obj T ⟶ op (CommRingCat.of A) => x.unop.hom)
      ((ΓSpec.adjunction.homEquiv T (op (CommRingCat.of A))).symm_apply_apply
        (CommRingCat.ofHom f).op)

theorem hom_pre (a : T ⟶ affine A) (g : S ⟶ T) :
    hom A S (g ≫ a) = g.appTop.hom.comp (hom A T a) := by
  change ((ΓSpec.adjunction.homEquiv S (op (CommRingCat.of A))).symm (g ≫ a)).unop.hom = _
  rw [ΓSpec.adjunction.homEquiv_naturality_left_symm]
  rfl

theorem hom_post (b : T ⟶ affine B) (f : A →+* B) :
    hom A T (b ≫ spec f) = (hom B T b).comp f := by
  change ((ΓSpec.adjunction.homEquiv T (op (CommRingCat.of A))).symm
    (b ≫ Scheme.Spec.map (CommRingCat.ofHom f).op)).unop.hom = _
  rw [ΓSpec.adjunction.homEquiv_naturality_right_symm]
  rfl

abbrev basic (d : A) := affine (Localization.Away d)

def inclusion (d : A) : basic d ⟶ affine A :=
  spec (algebraMap A (Localization.Away d))

instance inclusion_open (d : A) : IsOpenImmersion (inclusion d) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of A) d

theorem mem_basic (d : A) (a : T ⟶ affine A) :
    IsUnit (hom A T a d) ↔ ∃ b : T ⟶ basic d, b ≫ inclusion d = a := by
  constructor
  · intro h
    let g : Localization.Away d →+* global T := IsLocalization.Away.lift d h
    refine ⟨(hom _ T).symm g,(hom _ _).injective ?_⟩
    rw [inclusion,hom_post,Equiv.apply_symm_apply]
    exact RingHom.ext fun x => IsLocalization.Away.lift_eq d h x
  · rintro ⟨b,rfl⟩
    rw [inclusion,hom_post]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).map (hom _ T b)

end HilbertQuarter.AffineTest
