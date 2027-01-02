import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Associativity of pullback comparisons on sheaves of modules -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.SmoothJets

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)

/-- The comparison for three successive pullbacks, in the direction
that first splits off the two inner maps. -/
theorem pullbackComp_reassociate (M : Z.Modules) :
    (pullbackComp f g).inv.app ((pullback h).obj M) ≫
        (pullback f).map ((pullbackComp g h).hom.app M) ≫
        (pullbackComp f (g ≫ h)).hom.app M =
      (pullbackComp (f ≫ g) h).hom.app M ≫ (pullbackCongr (Category.assoc f g h)).hom.app M := by
  let A := (pullbackComp f (g ≫ h)).app M
  let B := (pullback f).mapIso ((pullbackComp g h).app M)
  let C := (pullbackComp f g).app ((pullback h).obj M)
  let D := (pullbackComp (f ≫ g) h).app M
  let E := (pullbackCongr (Category.assoc f g h)).app M
  have e : A.inv ≫ B.inv ≫ C.hom ≫ D.hom = E.inv := by
    have e' := congrArg (fun (η : pullback (f ≫ (g ≫ h)) ⟶ pullback ((f ≫ g) ≫ h)) => η.app M)
      (pseudofunctor_associativity f g h)
    change A.inv ≫ B.inv ≫ 𝟙 _ ≫ C.hom ≫ D.hom = E.inv at e'
    simpa only [Category.id_comp] using e'
  change C.inv ≫ B.hom ≫ A.hom = D.hom ≫ E.hom
  apply (cancel_epi C.hom).mp
  apply (cancel_mono E.inv).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    (congrArg (fun u => B.hom ≫ A.hom ≫ u) e).symm

/-- Splitting off two successive pullbacks commutes with changing
the association of the underlying scheme morphisms. -/
theorem pullbackComp_reassociate_inv (M : Z.Modules) :
    (pullbackComp f (g ≫ h)).inv.app M ≫
        (pullback f).map ((pullbackComp g h).inv.app M) ≫
        (pullbackComp f g).hom.app ((pullback h).obj M) =
      (pullbackCongr (Category.assoc f g h)).inv.app M ≫ (pullbackComp (f ≫ g) h).inv.app M := by
  let A := (pullbackComp f (g ≫ h)).app M
  let B := (pullback f).mapIso ((pullbackComp g h).app M)
  let C := (pullbackComp f g).app ((pullback h).obj M)
  let D := (pullbackComp (f ≫ g) h).app M
  let E := (pullbackCongr (Category.assoc f g h)).app M
  have e : C.inv ≫ B.hom ≫ A.hom = D.hom ≫ E.hom :=
    pullbackComp_reassociate f g h M
  change A.inv ≫ B.inv ≫ C.hom = E.inv ≫ D.inv
  apply (cancel_epi (B.hom ≫ A.hom)).mp
  apply (cancel_mono (D.hom ≫ E.hom)).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp] using (congrArg (fun u => C.hom ≫ u) e).symm

/-- Splitting the outside factor after a change of association
agrees with splitting the right-associated composite. -/
theorem pullbackComp_reassociate_inv_right (M : Z.Modules) :
    (pullbackComp (f ≫ g) h).inv.app M ≫
        (pullbackComp f g).inv.app ((pullback h).obj M) =
      (pullbackCongr (Category.assoc f g h)).hom.app M ≫
        (pullbackComp f (g ≫ h)).inv.app M ≫
          (pullback f).map ((pullbackComp g h).inv.app M) := by
  let A := (pullbackComp f (g ≫ h)).app M
  let B := (pullback f).mapIso ((pullbackComp g h).app M)
  let C := (pullbackComp f g).app ((pullback h).obj M)
  let D := (pullbackComp (f ≫ g) h).app M
  let E := (pullbackCongr (Category.assoc f g h)).app M
  have e : A.inv ≫ B.inv ≫ C.hom = E.inv ≫ D.inv :=
    pullbackComp_reassociate_inv f g h M
  change D.inv ≫ C.inv = E.hom ≫ A.inv ≫ B.inv
  apply (cancel_epi E.inv).mp
  apply (cancel_mono C.hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp] using e.symm

@[reassoc]
theorem pullbackComp_inv_change_right {X Y Z : Scheme.{0}} (i : X ⟶ Y) {j k : Y ⟶ Z}
    (h : j = k) (M : Z.Modules) :
    (pullbackComp i j).inv.app M ≫ (pullback i).map ((pullbackCongr h).hom.app M) =
      (pullbackCongr (congrArg (i ≫ ·) h)).hom.app M ≫ (pullbackComp i k).inv.app M := by
  subst k
  simp [pullbackCongr]

@[reassoc]
theorem pullbackComp_inv_change_left {X Y Z : Scheme.{0}} {i j : X ⟶ Y} (k : Y ⟶ Z)
    (h : i = j) (M : Z.Modules) :
    (pullbackComp i k).inv.app M ≫ (pullbackCongr h).hom.app ((pullback k).obj M) =
      (pullbackCongr (congrArg (· ≫ k) h)).hom.app M ≫ (pullbackComp j k).inv.app M := by
  subst j
  simp [pullbackCongr]

@[reassoc]
theorem pullbackCongr_trans_app {X Y : Scheme.{0}} {i j k : X ⟶ Y}
    (h : i = j) (h' : j = k) (M : Y.Modules) :
    (pullbackCongr h).hom.app M ≫ (pullbackCongr h').hom.app M =
      (pullbackCongr (h.trans h')).hom.app M := by
  subst j
  subst k
  simp [pullbackCongr]

/-- The inverse-image comparison for two pasted scheme triangles
can be taken through the intermediate affine scheme or directly. -/
theorem pullbackComp_paste {P Q T U V X : Scheme.{0}}
    (i : P ⟶ Q) (j : Q ⟶ T) (π : T ⟶ X) (v : Q ⟶ U) (a : U ⟶ X)
    (w : P ⟶ V) (d : V ⟶ U) (e₁ : j ≫ π = v ≫ a) (e₂ : i ≫ v = w ≫ d)
    (e : (i ≫ j) ≫ π = w ≫ (d ≫ a)) (M : X.Modules) :
    (pullbackComp i j).inv.app ((pullback π).obj M) ≫
      (pullback i).map ((pullbackComp j π).hom.app M) ≫
      (pullback i).map ((pullbackCongr e₁).hom.app M) ≫
      (pullback i).map ((pullbackComp v a).inv.app M) ≫
      (pullbackComp i v).hom.app ((pullback a).obj M) ≫
      (pullbackCongr e₂).hom.app ((pullback a).obj M) ≫
      (pullbackComp w d).inv.app ((pullback a).obj M) =
    (pullbackComp (i ≫ j) π).hom.app M ≫
      (pullbackCongr e).hom.app M ≫
      (pullbackComp w (d ≫ a)).inv.app M ≫
      (pullback w).map ((pullbackComp d a).inv.app M) := by
  have h₀ : (pullbackComp i j).inv.app ((pullback π).obj M) ≫
      (pullback i).map ((pullbackComp j π).hom.app M) =
    (pullbackComp (i ≫ j) π).hom.app M ≫
      (pullbackCongr (Category.assoc i j π)).hom.app M ≫ (pullbackComp i (j ≫ π)).inv.app M := by
    let A := (pullbackComp i (j ≫ π)).app M
    let D := (pullbackComp (i ≫ j) π).app M
    let E := (pullbackCongr (Category.assoc i j π)).app M
    let C := (pullbackComp i j).app ((pullback π).obj M)
    let B := (pullback i).mapIso ((pullbackComp j π).app M)
    change C.inv ≫ B.hom = D.hom ≫ E.hom ≫ A.inv
    apply (cancel_mono A.hom).mp
    calc
      _ = D.hom ≫ E.hom :=
        (Category.assoc C.inv B.hom A.hom).trans (pullbackComp_reassociate i j π M)
      _ = _ := by simp only [Category.assoc D.hom, Category.assoc E.hom, Iso.inv_hom_id,
        Category.comp_id]
  rw [reassoc_of% h₀, pullbackComp_inv_change_right_assoc,
    reassoc_of% (pullbackComp_reassociate_inv i v a M), pullbackComp_inv_change_left_assoc,
    pullbackComp_reassociate_inv_right]
  rw [show (pullbackCongr (Category.assoc i v a)).inv.app M =
    (pullbackCongr (Category.assoc i v a).symm).hom.app M from rfl]
  simp only [pullbackCongr_trans_app_assoc]

end HilbertQuarter.SmoothJets
