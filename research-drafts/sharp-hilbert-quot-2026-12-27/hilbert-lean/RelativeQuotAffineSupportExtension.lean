import AffineTildePullback
import AffineSheafAnnihilatorSupport
import AffineSheafFiniteSupport
import RelativeQuotExtension
import Mathlib.Algebra.Module.Torsion.Basic

/-! # A finite affine module is carried by its annihilator subscheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 15000

namespace HilbertQuarter.RelativeQuotRestriction

/-- The sheaf of a restricted module is the pushforward of the sheaf
of the original module along the corresponding morphism of affine schemes. -/
def tildeRestrictScalarsIso {R S : CommRingCat.{0}} (f : R ⟶ S) (M : ModuleCat.{0} S) :
    tilde ((ModuleCat.restrictScalars f.hom).obj M) ≅
      (Scheme.Modules.pushforward (Spec.map f)).obj (tilde M) := by
  let F : ModuleCat.{0} S ⥤ ModuleCat.{0} R := ModuleCat.restrictScalars f.hom
  let N := (Scheme.Modules.pushforward (Spec.map f)).obj (tilde M)
  let e : (moduleSpecΓFunctor (R := R)).obj N ≅ F.obj M :=
    (AffineSheaves.moduleSectionsPushforward f).app (tilde M) ≪≫
      F.mapIso ((tilde.toTildeΓNatIso (R := S)).app M).symm
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := S) (tilde M)) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ (tilde M)).mp inferInstance
  letI : IsIso N.fromTildeΓ := isIso_fromTildeΓ_pushforward f (tilde M)
  exact (tilde.functor R).mapIso e.symm ≪≫ asIso N.fromTildeΓ

variable {R : CommRingCat.{0}} (M : ModuleCat.{0} R)

/-- The ring of the affine annihilator support. -/
abbrev annihilatorSupportRing : CommRingCat.{0} :=
  CommRingCat.of (R ⧸ Module.annihilator R M)

/-- The module over its annihilator quotient with the original underlying abelian group. -/
def annihilatorSupportModule : ModuleCat.{0} (annihilatorSupportRing M) :=
  letI := Module.quotientAnnihilator (R := R) (M := M)
  ModuleCat.of _ M

/-- The immersion defined by the annihilator ideal. -/
abbrev annihilatorSupportι : Spec (annihilatorSupportRing M) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Module.annihilator R M)))

instance : IsClosedImmersion (annihilatorSupportι M) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- A module sheaf on an affine scheme is the pushforward of the
associated sheaf on its scheme-theoretic annihilator support. -/
def affineAnnihilatorPushforwardIso : tilde M ≅
    (Scheme.Modules.pushforward (annihilatorSupportι M)).obj (tilde (annihilatorSupportModule M)) := by
  let f : R ⟶ annihilatorSupportRing M :=
    CommRingCat.ofHom (Ideal.Quotient.mk (Module.annihilator R M))
  let N := (ModuleCat.restrictScalars f.hom).obj (annihilatorSupportModule M)
  let e : M ≃ₗ[R] N :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (tilde.functor R).mapIso e.toModuleIso ≪≫
    tildeRestrictScalarsIso f (annihilatorSupportModule M)

/-- A quasicoherent sheaf on an affine scheme is carried by the annihilator
subscheme of its module of global sections. -/
def affineQuasicoherentAnnihilatorPushforwardIso (N : (Spec R).Modules) [N.IsQuasicoherent] :
    N ≅ (Scheme.Modules.pushforward (annihilatorSupportι (moduleSpecΓFunctor.obj N))).obj
      (tilde (annihilatorSupportModule (moduleSpecΓFunctor.obj N))) := by
  letI : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ _).mp inferInstance
  exact (asIso N.fromTildeΓ).symm ≪≫ affineAnnihilatorPushforwardIso _

/-- An affine open quotient with finite coefficient module extends to the
separated ambient scheme on a closed subscheme finite over the coefficient
scheme, and the extension recovers the marked quotient on the affine open. -/
theorem exists_marked_affine_annihilator_extension {A : Type} [CommRing A]
    [Algebra A R] [Module A M] [IsScalarTower A R M] [Module.Finite A M] [Algebra.FiniteType A R]
    {X : Scheme.{0}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A)) [IsSeparated f]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    {E : X.Modules} (p : E.restrict j ⟶ tilde M) [Epi p] :
    IsClosedImmersion (annihilatorSupportι M ≫ j) ∧
      IsFinite ((annihilatorSupportι M ≫ j) ≫ f) ∧
      ∃ q : E ⟶ (Scheme.Modules.pushforward (annihilatorSupportι M ≫ j)).obj
          (tilde (annihilatorSupportModule M)),
        Epi q ∧
          ∃ e : ((Scheme.Modules.pushforward (annihilatorSupportι M ≫ j)).obj
              (tilde (annihilatorSupportModule M))).restrict j ≅ tilde M,
            (Scheme.Modules.restrictFunctor j).map q ≫ e.hom = p := by
  let i := annihilatorSupportι M
  let N := tilde (annihilatorSupportModule M)
  let a := affineAnnihilatorPushforwardIso M
  have hfinite : IsFinite ((i ≫ j) ≫ f) := by
    rw [Category.assoc, hj]
    change IsFinite (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ Spec.map _)
    rw [← Spec.map_comp]
    exact AffineSheafQuotient.finite_annihilator_support A R M
  let hC := isClosed_range_of_finite_relative_support (i ≫ j) f
  let p' := p ≫ a.hom
  let : Epi p' := inferInstanceAs (Epi (p ≫ a.hom))
  obtain ⟨q, hq, e, he⟩ := exists_marked_epi_extension_closed_image j i hC E N p'
  refine ⟨IsClosedImmersion.of_isPreimmersion (i ≫ j) hC, hfinite, q, hq, e ≪≫ a.symm, ?_⟩
  change (Scheme.Modules.restrictFunctor j).map q ≫ e.hom ≫ a.inv = p
  rw [← Category.assoc, he, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HilbertQuarter.RelativeQuotRestriction
