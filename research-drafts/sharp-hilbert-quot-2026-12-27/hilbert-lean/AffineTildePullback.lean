import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Base change of the sheaf associated to a module -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HilbertQuarter.AffineSheaves
set_option backward.isDefEq.respectTransparency false

private def sections (X : TopCat) (R : Type) [CommRing R] :
    TopCat.Sheaf (ModuleCat R) X ⥤ ModuleCat R :=
  TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤)

private def pushforwardSections {X Y : TopCat} (f : X ⟶ Y) (R : Type) [CommRing R] :
    TopCat.Sheaf.pushforward (ModuleCat R) f ⋙ sections Y R ≅ sections X R :=
  NatIso.ofComponents (fun M => M.obj.mapIso (eqToIso
    (show (⊤ : Opens X) = (Opens.map f).obj ⊤ by simp)).op) (fun u => by
      exact (u.hom.naturality _).symm)

/-- For a map of affine schemes, taking sections of a pushforward is restriction of scalars. -/
def moduleSectionsPushforward {R S : CommRingCat} (f : R ⟶ S) :
    Scheme.Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars f.hom := by
  let F := Scheme.Modules.pushforward (Spec.map f)
  let B := TopCat.Sheaf.pushforward (ModuleCat S) (Spec.map f).base
  let L := ModuleCat.restrictScalars f.hom
  let C := sheafCompose (Opens.grothendieckTopology (Spec R : TopCat)) L
  let G := modulesSpecToSheaf (R := S)
  change F ⋙ (modulesSpecToSheaf (R := R) ⋙ sections (Spec R) R) ≅ (G ⋙ sections (Spec S) S) ⋙ L
  calc
    _ ≅ (F ⋙ modulesSpecToSheaf (R := R)) ⋙ sections (Spec R) R := (Functor.associator _ _ _).symm
    _ ≅ (G ⋙ B ⋙ C) ⋙ sections (Spec R) R :=
      Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso f) _
    _ ≅ (G ⋙ B ⋙ sections (Spec R) S) ⋙ L := Iso.refl _
    _ ≅ _ := Functor.isoWhiskerRight (Functor.isoWhiskerLeft G (pushforwardSections _ S)) L

/-- The scheme-theoretic pullback of the sheaf of a module on an affine scheme
is the sheaf of its extension of scalars, naturally on module homomorphisms. -/
def tildePullback {R S : CommRingCat} (f : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ tilde.functor S :=
  (((tilde.adjunction (R := R)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).ofNatIsoRight
    (moduleSectionsPushforward f)).leftAdjointUniq
      ((ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := S)))

end HilbertQuarter.AffineSheaves
