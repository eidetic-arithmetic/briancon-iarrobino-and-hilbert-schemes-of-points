import AffineFreeKernelPullback
import AffineSheafFramePullback
import AffineTildeSectionPullback

/-! # Compatibility of coordinate and free-sheaf pullback frames -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

open AffineSheafQuotient AffineSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R S : Type} [CommRing R] [CommRing S] (f : CommRingCat.of R ⟶ CommRingCat.of S)
    (e : ℕ)

local notation "RS" => CommRingCat.of R
local notation "SS" => CommRingCat.of S
local notation "M" => ModuleCat.of RS (Fin e → R)
local notation "M'" => ModuleCat.of SS (Fin e → S)
local notation "L" => moduleSpecΓFunctor (R := SS)

/-- The affine free-module comparison carries pulled-back sections to
coordinatewise images under the coordinate ring map. -/
theorem freeTildePullback_affineSections (x : Fin e → R) :
    (L).map (freeTildePullback f e).hom
        (pullbackAffineSections f (tilde M) ((tilde.isoTop M).hom x)) =
      (tilde.isoTop M').hom (f.hom ∘ x) := by
  let := f.hom.toAlgebra
  let N := (ModuleCat.extendScalars f.hom).obj M
  let E : N ≅ M' := (TensorProduct.piScalarRight R S S (Fin e)).toModuleIso
  let Γ := moduleSpecΓFunctor (R := SS)
  let r := pullbackAffineSections f (tilde M) ((tilde.isoTop M).hom x)
  have h : Γ.map ((tildePullback f).hom.app M) r = (tilde.isoTop N).hom ((1 : S) ⊗ₜ[R] x) :=
    tildePullback_sections_one_tmul f M x
  have he : E.hom ((1 : S) ⊗ₜ[R] x) = f.hom ∘ x := by
    funext j
    change TensorProduct.piScalarRight R S S (Fin e) ((1 : S) ⊗ₜ[R] x) j = f.hom (x j)
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    exact mul_one _
  change Γ.map ((tildePullback f).hom.app M ≫ (tilde.functor SS).map E.hom) r = _
  rw [Functor.map_comp, ModuleCat.comp_apply, h]
  have hn := (tilde.toTildeΓNatIso (R := SS)).hom.naturality E.hom
  exact (ConcreteCategory.congr_hom hn.symm _).trans (congrArg (tilde.isoTop M').hom he)

/-- Identify the coordinatewise free module with the free sheaf whose
generators use the same index. -/
def piTildeFrame (R : Type) [CommRing R] (e : ℕ) :
    tilde (ModuleCat.of (CommRingCat.of R) (Fin e → R)) ≅ SheafOfModules.free (Fin e) :=
  ((tilde.functor (CommRingCat.of R)).mapIso
    (Finsupp.linearEquivFunOnFinite R R (Fin e)).symm.toModuleIso) ≪≫ tildeFinsupp (Fin e)

/-- The standard vector generator is the corresponding section of the
affine tilde frame. -/
theorem sectionsFrame_piTildeFrame (j : Fin e) :
    sectionsFrame (piTildeFrame R e) j = (tilde.isoTop M).hom (Pi.single j 1) := by
  let Γ := moduleSpecΓFunctor (R := RS)
  let N := ModuleCat.of RS (Fin e →₀ R)
  let B := tildeFinsupp (R := RS) (Fin e)
  let E := (Finsupp.linearEquivFunOnFinite R R (Fin e)).toModuleIso
  let u := (tilde.isoTop N).hom
  let x : N := Finsupp.single j 1
  unfold sectionsFrame
  rw [Basis.map_apply]
  change Γ.map (B.inv ≫ (tilde.functor RS).map E.hom) (Γ.map B.hom (u x)) = _
  rw [Functor.map_comp, ModuleCat.comp_apply]
  change Γ.map ((tilde.functor RS).map E.hom) ((Γ.mapIso B).inv ((Γ.mapIso B).hom (u x))) = _
  rw [Iso.hom_inv_id_apply]
  have hn := (tilde.toTildeΓNatIso (R := RS)).hom.naturality E.hom
  have hx : E.hom x = Pi.single j 1 := by
    funext i
    change Finsupp.single j (1 : R) i = (Pi.single j (1 : R) : Fin e → R) i
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  exact (ConcreteCategory.congr_hom hn.symm x).trans (congrArg (tilde.isoTop M).hom hx)

/-- The pullback isomorphism written in affine module coordinates is the
same marking as the canonical pullback of the free sheaf frame. -/
theorem freeTildePullback_eq_pullbackTrivialization :
    freeTildePullback f e ≪≫ piTildeFrame S e = pullbackTrivialization f (piTildeFrame R e) := by
  let a := freeTildePullback f e ≪≫ piTildeFrame S e
  let b := pullbackTrivialization f (piTildeFrame R e)
  have hab (j : Fin e) : sectionsFrame a j = sectionsFrame b j := by
    let C := (L).mapIso (freeTildePullback f e)
    apply C.toLinearEquiv.injective
    change C.hom (sectionsFrame a j) = C.hom (sectionsFrame b j)
    have hleft : C.hom (sectionsFrame a j) = sectionsFrame (piTildeFrame S e) j := by
      let w := freeSectionsBasis (S := S) (e := e) j
      change C.hom ((L).map ((piTildeFrame S e).inv ≫ (freeTildePullback f e).inv)
        w) = (L).map (piTildeFrame S e).inv w
      rw [Functor.map_comp, ModuleCat.comp_apply]
      exact Iso.inv_hom_id_apply C _
    calc
      _ = sectionsFrame (piTildeFrame S e) j := hleft
      _ = (tilde.isoTop M').hom (Pi.single j 1) := sectionsFrame_piTildeFrame (R := S) e j
      _ = C.hom (pullbackAffineSections f (tilde M) ((tilde.isoTop M).hom (Pi.single j 1))) := by
        change _ = (L).map (freeTildePullback f e).hom
          (pullbackAffineSections f (tilde M) ((tilde.isoTop M).hom (Pi.single j 1)))
        rw [freeTildePullback_affineSections]
        apply congrArg (tilde.isoTop M').hom
        funext i
        by_cases hij : i = j <;> simp [Function.comp, hij]
      _ = C.hom (sectionsFrame b j) := by
        apply congrArg C.hom
        trans pullbackAffineSections f (tilde M) (sectionsFrame (piTildeFrame R e) j)
        · rw [sectionsFrame_piTildeFrame]
        · exact sectionsFrame_pullback f (piTildeFrame R e) j
  apply Iso.ext_inv
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin e))
  intro j
  rw [SheafOfModules.freeCofan_inj]
  apply ((tilde.adjunction (R := SS)).homEquiv (ModuleCat.of SS S) _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  change (L).map a.inv ((L).map (SheafOfModules.ιFree j)
      ((tilde.isoTop (ModuleCat.of SS S)).hom 1)) =
    (L).map b.inv ((L).map (SheafOfModules.ιFree j)
      ((tilde.isoTop (ModuleCat.of SS S)).hom 1))
  have hone : (tilde.isoTop (ModuleCat.of SS S)).hom (1 : S) =
      (1 : Γ(Spec SS, ⊤)) := by
    change StructureSheaf.toOpenₗ S S (⊤ : (Spec SS).Opens) (1 : S) = _
    rw [StructureSheaf.toOpenₗ_eq_const, StructureSheaf.const_one]
  rw [hone]
  change (L).map a.inv ((SheafOfModules.ιFree j).val.app (Opposite.op ⊤) (1 : Γ(Spec SS, ⊤))) =
    (L).map b.inv ((SheafOfModules.ιFree j).val.app (Opposite.op ⊤) (1 : Γ(Spec SS, ⊤)))
  rw [← freeSectionsBasis_apply]
  exact hab j

end HilbertQuarter.SmoothJets
