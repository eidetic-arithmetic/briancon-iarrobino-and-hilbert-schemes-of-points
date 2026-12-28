import AffineSheafQuotient
import PresentedQuotPrincipalRepresented
import PresentedQuotientTensor

/-! # Normalized affine Quot charts as quotients of quasi-coherent sheaves -/

noncomputable section
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 5000

namespace HilbertQuarter.QuotScheme

open AffineSheafQuotient ChartPoints ChartRing Jets Monomial Overlap PolyModule

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {m e n : ℕ} (i : Index m e n) (J : Ideal (Pol K m)) (g : Pol K m)

local notation "T" => LocalizedTest J g A
local notation "M" => ModuleCat.of (CommRingCat.of T) (Fin e → T)

/-- The source of the affine test quotients is the actual rank-`e` free sheaf. -/
def affineSourceFrame :
    tilde M ≅ SheafOfModules.free (R := (AffineTest.affine T).ringCatSheaf) (Fin e) :=
  (tilde.functor (CommRingCat.of T)).mapIso
    (Finsupp.linearEquivFunOnFinite T T (Fin e)).symm.toModuleIso ≪≫ tildeFinsupp (Fin e)

/-- The retained words are tested on the sections of the marked sheaf quotient. -/
def normalizedSheafQuotient (P : Presentation M) : Prop :=
  Function.Bijective fun u : Space i.L A =>
    sectionMap P (QuotPrincipal.vectors (localizedPolynomialMap J g)
      (QuotFunctor.sectionMap i.L A u))

theorem normalizedSheafQuotient_iff (P : Presentation M) :
    normalizedSheafQuotient i J g P ↔
      Function.Bijective (localizedBasisMap i J g (sectionKernel P)) := by
  rw [normalizedSheafQuotient]
  let E := quotientSectionsEquiv P
  have h : (fun u : Space i.L A =>
      sectionMap P (QuotPrincipal.vectors (localizedPolynomialMap J g)
        (QuotFunctor.sectionMap i.L A u))) = E ∘ localizedBasisMap i J g (sectionKernel P) := by
    funext u
    rw [Function.comp_apply, localizedBasisMap_apply]
    exact (quotientSectionsEquiv_mkQ P _).symm
  rw [h]
  exact E.bijective.of_comp_iff' _

/-- On a principal support chart, points over an arbitrary commutative test
algebra classify normalized quasi-coherent quotients of the free sheaf. -/
def principalSheafQuotientPoints :
    (Localization.Away (principalSupportDet i J g) →ₐ[K] A) ≃
      {P : Quotients M //
        Function.Bijective (localizedBasisMap i J g (kernelEquiv M P))} :=
  (principalSupportKernels i J g).trans
    ((kernelEquiv M).subtypeEquiv fun _ => Iff.rfl).symm

/-- The same classification as an equivalence of actual affine test maps
over the ground field. -/
def principalSheafQuotientAffinePoints :
    {a : AffineTest.affine A ⟶ principalSupportPatch i J g //
      a ≫ Spec.algebraMap K (Localization.Away (principalSupportDet i J g)) = Spec.algebraMap K A} ≃
      {P : Quotients M //
        Function.Bijective (localizedBasisMap i J g (kernelEquiv M P))} :=
  Spec.homEquivAlgHom.trans (principalSheafQuotientPoints i J g)

theorem principalSheafQuotientPoints_kernel
    (p : Localization.Away (principalSupportDet i J g) →ₐ[K] A) :
    kernelEquiv M (principalSheafQuotientPoints (A := A) i J g p).val =
      (principalSupportKernels (A := A) i J g p).val :=
  (kernelEquiv M).apply_symm_apply _

theorem principalSheafQuotientPoints_classOf_iff
    (p : Localization.Away (principalSupportDet i J g) →ₐ[K] A) (P : Presentation M) :
    (principalSheafQuotientPoints (A := A) i J g p).val = classOf P ↔
      (principalSupportKernels (A := A) i J g p).val = sectionKernel P := by
  rw [← (kernelEquiv M).injective.eq_iff, kernelEquiv_classOf,
    principalSheafQuotientPoints_kernel]

theorem principalSheafQuotientPoints_natural
    (p : Localization.Away (principalSupportDet i J g) →ₐ[K] A) (j : A →ₐ[K] B) :
    kernelEquiv _ (principalSheafQuotientPoints (A := B) i J g (j.comp p)).val =
      Submodule.span (LocalizedTest J g B) (localizedCoefficientVector J g j ''
        ((kernelEquiv M (principalSheafQuotientPoints (A := A) i J g p).val) : Set (Fin e → T))) := by
  rw [principalSheafQuotientPoints_kernel, principalSheafQuotientPoints_kernel]
  exact principalSupportKernels_natural i J g p j

section FieldPoints

open FieldPointDimension
open scoped TensorProduct

variable {F : Type} [Field F] [Algebra K F]

local notation "S" => F ⊗[K] (Pol K m ⧸ J)
local notation "L" => ModuleCat.of (CommRingCat.of S) (Fin e → S)

/-- Length for an affine sheaf quotient is the dimension of its section module
over the coefficient field. -/
def affineSheafLength (P : Quotients L) : Prop :=
  Module.Finite F ((Fin e → S) ⧸ kernelEquiv L P) ∧
    Module.finrank F ((Fin e → S) ⧸ kernelEquiv L P) = n

/-- All field-valued points of the presented affine Quot scheme are exactly
the affine sheaf quotients with section length `n`. -/
def presentedSheafFieldPoints :
    FieldPointDimension.Points (presentedConditions (e := e) (n := n) J).cutBase F ≃
      {P : Quotients L // affineSheafLength (n := n) J P} :=
  (presentedTensorPoints J).trans
    ((kernelEquiv L).subtypeEquiv fun _ => Iff.rfl).symm

end FieldPoints
end HilbertQuarter.QuotScheme
