import RelativeQuotAmbient
import QuotSheafFrames

/-! # Whole-support polynomial models with genuine bundle frames -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule SmoothJets

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}

structure FramedModel (N : X.Modules) (r e : ℕ) extends AmbientModel q r where
  nontrivial : Nontrivial (Pol K a ⧸ J)
  frame : N.restrict map ≅ SheafOfModules.free (Fin e)

theorem exists_framed_model {A : Type} [CommRing A] [Infinite K] [Algebra K A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (f : X ⟶ Proj 𝒜) [IsImmersion f] (q : X ⟶ affine K) {r : ℕ} [SmoothOfRelativeDimension r q]
    (N : X.Modules) [N.IsQuasicoherent] (e : ℕ)
    (hN : ∀ (a : ℕ) (J : Ideal (Pol K a)) (i : affine (Pol K a ⧸ J) ⟶ X)
      [IsOpenImmersion i], let M := moduleSpecΓFunctor.obj (N.restrict i)
      Module.Finite (Pol K a ⧸ J) M ∧ Module.Projective (Pol K a ⧸ J) M ∧
      ∀ y : PrimeSpectrum (Pol K a ⧸ J), Module.finrank y.asIdeal.ResidueField
        (y.asIdeal.ResidueField ⊗[Pol K a ⧸ J] M) = e)
    {I : Type} [Fintype I] [Nonempty I] (x : I → X)
    (hK : ∀ c : K, algebraMap K A c ∈ 𝒜 0) :
    ∃ M : FramedModel (q := q) N r e, ∀ i, x i ∈ M.map.opensRange := by
  obtain ⟨a,J,_,hJ,i,hi,hx,hover,hsm,⟨frame⟩⟩ :=
    smooth_projective_finite_support_sheaf_model 𝒜 f q (r := r) N e hN x hK
  exact ⟨⟨⟨a,J,i,hi,hover,hsm⟩,hJ,frame⟩,hx⟩

namespace FramedModel

variable {r e : ℕ} {N : X.Modules} (A : FramedModel (q := q) N r e)

private theorem restrict_eq {U : Scheme.{0}} (i j : U ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (h : i = j) : N.restrict i = N.restrict j := by
  subst j
  rfl

def principalFrame (g : Pol K A.a) :
    N.restrict (A.toAmbientModel.principalMap g) ≅ SheafOfModules.free (Fin e) := by
  let i := inclusion (A.toAmbientModel.denominator g)
  let F : SheafOfModules (affine (Pol K A.a ⧸ A.J)).ringCatSheaf ⥤
      SheafOfModules (basic (A.toAmbientModel.denominator g)).ringCatSheaf :=
    Scheme.Modules.restrictFunctor i
  let : Limits.PreservesColimitsOfShape (Discrete (Fin e)) F :=
    inferInstanceAs (Limits.PreservesColimitsOfShape (Discrete (Fin e))
      (Scheme.Modules.restrictFunctor i))
  exact (Scheme.Modules.restrictFunctorComp i A.map).app N ≪≫
    F.mapIso A.frame ≪≫
    (SheafOfModules.mapFreeIso F (Fin e) (Scheme.Modules.restrictUnitIso i).symm).symm

/-- The frame of the other ambient chart, pulled to the same open. -/
def otherPrincipalFrame (B : FramedModel (q := q) N r e)
    {g : Pol K A.a} {h : Pol K B.a}
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h) :
    N.restrict (A.toAmbientModel.principalMap g) ≅ SheafOfModules.free (Fin e) := by
  let i := (A.toAmbientModel.principalIso B.toAmbientModel H).hom
  let F : SheafOfModules (basic (B.toAmbientModel.denominator h)).ringCatSheaf ⥤
      SheafOfModules (basic (A.toAmbientModel.denominator g)).ringCatSheaf :=
    Scheme.Modules.restrictFunctor i
  let : Limits.PreservesColimitsOfShape (Discrete (Fin e)) F :=
    inferInstanceAs (Limits.PreservesColimitsOfShape (Discrete (Fin e))
      (Scheme.Modules.restrictFunctor i))
  have hi : i ≫ B.toAmbientModel.principalMap h = A.toAmbientModel.principalMap g :=
    A.toAmbientModel.principalIso_hom_fac B.toAmbientModel H
  exact eqToIso (restrict_eq _ _ hi.symm) ≪≫
    (Scheme.Modules.restrictFunctorComp i (B.toAmbientModel.principalMap h)).app N ≪≫
    F.mapIso (B.principalFrame h) ≪≫
    (SheafOfModules.mapFreeIso F (Fin e) (Scheme.Modules.restrictUnitIso i).symm).symm

def principalFrameTransition (B : FramedModel (q := q) N r e)
    {g : Pol K A.a} {h : Pol K B.a}
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h) :
    (Matrix (Fin e) (Fin e) (Localization.Away (A.toAmbientModel.denominator g)))ˣ :=
  sheafFrameTransition (A.principalFrame g) (A.otherPrincipalFrame B H)

end FramedModel
end HilbertQuarter.QuotScheme
