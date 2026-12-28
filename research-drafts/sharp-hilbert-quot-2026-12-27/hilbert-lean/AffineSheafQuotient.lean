import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Quasi-coherent quotients on an affine test scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.AffineSheafQuotient

universe u
variable {R : CommRingCat.{u}} (M : ModuleCat R)

/-- A quasi-coherent quotient sheaf with its marked map out of the source. -/
structure Presentation where
  target : (Spec R).Modules
  quasiCoherent : target.IsQuasicoherent
  hom : tilde M ⟶ target
  epi : Epi hom

variable {M}

/-- Global sections of the quotient map, with the source identified by the
unit of the affine tilde–global sections adjunction. -/
def sectionMap (P : Presentation M) : M ⟶ moduleSpecΓFunctor.obj P.target :=
  tilde.adjunction.homEquiv _ _ P.hom

theorem realizes_sectionMap (P : Presentation M) :
    (tilde.functor R).map (sectionMap P) ≫ tilde.adjunction.counit.app P.target = P.hom :=
  (tilde.adjunction.homEquiv M P.target).symm_apply_apply P.hom

theorem sectionMap_surjective (P : Presentation M) :
    Function.Surjective (sectionMap P) := by
  let : Epi P.hom := P.epi
  let : IsIso ((tilde.adjunction (R := R)).counit.app P.target) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ _).mp P.quasiCoherent
  have h : (tilde.functor R).map (sectionMap P) =
      P.hom ≫ inv (tilde.adjunction.counit.app P.target) := by
    rw [← realizes_sectionMap P, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have : Epi ((tilde.functor R).map (sectionMap P)) := by rw [h]; infer_instance
  exact (ModuleCat.epi_iff_surjective _).mp ((tilde.functor R).epi_of_epi_map inferInstance)

def sectionKernel (P : Presentation M) : Submodule R M :=
  LinearMap.ker (sectionMap P).hom

/-- The sections of the target are the actual module quotient by the section kernel. -/
def quotientSectionsEquiv (P : Presentation M) :
    (M ⧸ sectionKernel P) ≃ₗ[R] moduleSpecΓFunctor.obj P.target :=
  (sectionMap P).hom.quotKerEquivOfSurjective (sectionMap_surjective P)

@[simp] theorem quotientSectionsEquiv_mkQ (P : Presentation M) (x : M) :
    quotientSectionsEquiv P ((sectionKernel P).mkQ x) = sectionMap P x :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

/-- The quasi-coherent sheaf quotient attached to a submodule of the source. -/
def ofKernel (N : Submodule R M) : Presentation M where
  target := tilde (ModuleCat.of R (M ⧸ N))
  quasiCoherent := inferInstance
  hom := (tilde.functor R).map (ModuleCat.ofHom N.mkQ)
  epi := by
    have : Epi (ModuleCat.ofHom N.mkQ) :=
      (ModuleCat.epi_iff_surjective _).mpr N.mkQ_surjective
    exact (Functor.preservesEpimorphisms_of_adjunction (tilde.adjunction (R := R))).preserves _

@[simp] theorem sectionKernel_ofKernel (N : Submodule R M) :
    sectionKernel (ofKernel N) = N := by
  let Q := ModuleCat.of R (M ⧸ N)
  have h : sectionMap (ofKernel N) = ModuleCat.ofHom N.mkQ ≫
      (tilde.toTildeΓNatIso (R := R)).hom.app Q := by
    rw [sectionMap, tilde.adjunction.homEquiv_unit]
    exact ((tilde.toTildeΓNatIso (R := R)).hom.naturality (ModuleCat.ofHom N.mkQ)).symm
  let E := tilde.isoTop Q
  ext x
  change sectionMap (ofKernel N) x = 0 ↔ x ∈ N
  rw [h]
  change E.toLinearEquiv (N.mkQ x) = 0 ↔ x ∈ N
  rw [← map_zero E.toLinearEquiv]
  exact E.toLinearEquiv.injective.eq_iff.trans (Submodule.Quotient.mk_eq_zero N)

/-- Two affine quotient sheaves are equivalent when an isomorphism of their
targets commutes with the marked maps. -/
def Same (P Q : Presentation M) : Prop :=
  ∃ E : P.target ≅ Q.target, P.hom ≫ E.hom = Q.hom

/-- Equality of section kernels is precisely equivalence of the actual
quasi-coherent sheaf quotients. -/
theorem same_iff_kernel_eq (P Q : Presentation M) : Same P Q ↔ sectionKernel P = sectionKernel Q := by
  constructor
  · rintro ⟨E,hE⟩
    have hc : sectionMap P ≫ moduleSpecΓFunctor.map E.hom = sectionMap Q := by
      simp only [sectionMap, ← hE, tilde.adjunction.homEquiv_naturality_right]
    ext x
    change sectionMap P x = 0 ↔ sectionMap Q x = 0
    have hx := congrArg (fun f : M ⟶ moduleSpecΓFunctor.obj Q.target => f x) hc
    rw [← hx]
    let G := moduleSpecΓFunctor.mapIso E
    change sectionMap P x = 0 ↔ G.hom.hom (sectionMap P x) = 0
    rw [← map_zero G.hom.hom]
    exact G.toLinearEquiv.injective.eq_iff.symm
  · intro h
    let cP := (tilde.adjunction (R := R)).counit.app P.target
    let cQ := (tilde.adjunction (R := R)).counit.app Q.target
    let : IsIso cP := (isQuasicoherent_iff_isIso_fromTildeΓ _).mp P.quasiCoherent
    let : IsIso cQ := (isQuasicoherent_iff_isIso_fromTildeΓ _).mp Q.quasiCoherent
    let EP := quotientSectionsEquiv P
    let EQ := quotientSectionsEquiv Q
    let F := (EP.symm.trans (Submodule.quotEquivOfEq _ _ h)).trans EQ
    have hF : sectionMap P ≫ F.toModuleIso.hom = sectionMap Q := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change EQ (Submodule.quotEquivOfEq _ _ h (EP.symm (sectionMap P x))) = sectionMap Q x
      have hx : EP.symm (sectionMap P x) = (sectionKernel P).mkQ x :=
        LinearMap.quotKerEquivOfSurjective_symm_apply _ _ _
      rw [hx]
      change EQ (Submodule.quotEquivOfEq _ _ h (Submodule.Quotient.mk x)) = sectionMap Q x
      rw [Submodule.quotEquivOfEq_mk]
      exact quotientSectionsEquiv_mkQ Q x
    let E := (asIso cP).symm ≪≫
      (tilde.functor R).mapIso F.toModuleIso ≪≫ asIso cQ
    refine ⟨E,?_⟩
    rw [← realizes_sectionMap P, ← realizes_sectionMap Q]
    change ((tilde.functor R).map (sectionMap P) ≫ cP) ≫
      inv cP ≫ (tilde.functor R).map F.toModuleIso.hom ≫ cQ =
      (tilde.functor R).map (sectionMap Q) ≫ cQ
    rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc, hF]

private def presentationSetoid (M : ModuleCat R) : Setoid (Presentation M) where
  r := Same
  iseqv := ⟨fun P => (same_iff_kernel_eq P P).mpr rfl,
    fun h => (same_iff_kernel_eq _ _).mpr ((same_iff_kernel_eq _ _).mp h).symm,
    fun h h' => (same_iff_kernel_eq _ _).mpr
      (((same_iff_kernel_eq _ _).mp h).trans ((same_iff_kernel_eq _ _).mp h'))⟩

/-- Isomorphism classes of actual marked quasi-coherent quotients. -/
def Quotients (M : ModuleCat R) := Quotient (presentationSetoid M)

def classOf (P : Presentation M) : Quotients M :=
  Quotient.mk (presentationSetoid M) P

/-- The affine sheaf quotient is classified by its section kernel. -/
def kernelEquiv (M : ModuleCat R) : Quotients M ≃ Submodule R M where
  toFun := Quotient.lift sectionKernel fun _ _ h => (same_iff_kernel_eq _ _).mp h
  invFun := fun N => classOf (ofKernel N)
  left_inv P := Quotient.inductionOn P fun P => Quotient.sound
    ((same_iff_kernel_eq (ofKernel (sectionKernel P)) P).mpr (sectionKernel_ofKernel _))
  right_inv := sectionKernel_ofKernel

@[simp] theorem kernelEquiv_classOf (P : Presentation M) :
    kernelEquiv M (classOf P) = sectionKernel P := rfl

end HilbertQuarter.AffineSheafQuotient
