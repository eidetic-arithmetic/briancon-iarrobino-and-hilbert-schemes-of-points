import PresentedQuotPrincipalOverlap

/-! # The principal basis cut for a framed transition -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory
namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotFunctor QuotPrincipal SmoothJets

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {m m' e n : ℕ} {J : Ideal (Pol K m)} {g : Pol K m} {I : Ideal (Pol K m')} {t : Pol K m'}

private abbrev wordVector (i : Index m e n) (J : Ideal (Pol K m)) (g : Pol K m) (u : Space i.L A) :
    Fin e → LocalizedTest J g A :=
  QuotPrincipal.vectors (localizedPolynomialMap J g) (sectionMap i.L A u)

private theorem wordVector_natural (i : Index m e n) (J : Ideal (Pol K m)) (g : Pol K m)
    (f : A →ₐ[K] B) (u : Space i.L A) :
    localizedCoefficientVector J g f (wordVector i J g u) = wordVector i J g (f ∘ u) := by
  have h := Change.coeff_section f.toRingHom i.L u
  funext k
  change localizedTestCoefficient J g f (localizedPolynomialMap J g (sectionMap i.L A u k)) =
    localizedPolynomialMap J g (sectionMap i.L B (f ∘ u) k)
  rw [localizedTestCoefficient_polynomial]
  exact congrArg (fun x : Free B m e => localizedPolynomialMap J g (x k)) h

variable (i : Index m e n) (j : Index m' e n)
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)

abbrev SupportedChart (i : Index m e n) (J : Ideal (Pol K m)) (g : Pol K m) :=
  Localization.Away (principalSupportDet i J g)

private def transitionReindex : Col i.L ≃ Col j.L :=
  Fintype.equivOfCardEq ((col_card i.L i.h).trans (col_card j.L j.h).symm)

private def transitionReindexLinear (A : Type) [CommRing A] : Space i.L A ≃ₗ[A] Space j.L A :=
  (basis i.L A).equiv (basis j.L A) (transitionReindex i j)

private abbrev pointKernel (p : SupportedChart i J g →ₐ[K] A) :=
  (principalSupportKernels i J g p).val

private def pointBasis (p : SupportedChart i J g →ₐ[K] A) :
    Space i.L A ≃ₗ[A] ((Fin e → LocalizedTest J g A) ⧸ pointKernel i p) :=
  LinearEquiv.ofBijective _ (principalSupportKernels i J g p).property

private theorem pointBasis_apply (p : SupportedChart i J g →ₐ[K] A) (u : Space i.L A) :
    pointBasis i p u = (pointKernel i p).mkQ (wordVector i J g u) :=
  localizedBasisMap_apply i J g _ u

private abbrev readPoint (p : SupportedChart i J g →ₐ[K] A) (x : Fin e → LocalizedTest J g A) :
    Space i.L A :=
  (pointBasis i p).symm ((pointKernel i p).mkQ x)

set_option maxHeartbeats 700000 in
private theorem readPoint_natural (p : SupportedChart i J g →ₐ[K] A) (f : A →ₐ[K] B)
    (x : Fin e → LocalizedTest J g A) :
    f ∘ readPoint i p x = readPoint i (f.comp p) (localizedCoefficientVector J g f x) := by
  let u := readPoint i p x
  let w := wordVector i J g u
  have hx : (pointKernel i p).mkQ w = (pointKernel i p).mkQ x := by
    rw [← pointBasis_apply]
    exact (pointBasis i p).apply_symm_apply _
  have hker : x-w ∈ pointKernel i p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hx, sub_self]
  have hm : localizedCoefficientVector J g f x - localizedCoefficientVector J g f w =
      localizedCoefficientVector J g f (x-w) := funext fun k =>
    (map_sub (localizedTestCoefficient J g f) (x k) (w k)).symm
  have hker' : localizedCoefficientVector J g f x - localizedCoefficientVector J g f w ∈
      pointKernel i (f.comp p) := by
    rw [hm, show pointKernel i (f.comp p) = _ from principalSupportKernels_natural i J g p f]
    exact Submodule.subset_span ⟨x-w,hker,rfl⟩
  apply (pointBasis i (f.comp p)).injective
  rw [show f ∘ readPoint i p x = f ∘ u from rfl, pointBasis_apply]
  change (pointKernel i (f.comp p)).mkQ (wordVector i J g (f ∘ u)) =
    pointBasis i (f.comp p) ((pointBasis i (f.comp p)).symm
      ((pointKernel i (f.comp p)).mkQ (localizedCoefficientVector J g f x)))
  rw [← wordVector_natural, LinearEquiv.apply_symm_apply]
  have hz := (Submodule.Quotient.mk_eq_zero (pointKernel i (f.comp p))).mpr hker'
  rw [← Submodule.mkQ_apply, map_sub, sub_eq_zero] at hz
  exact hz.symm

private abbrev transitionVector :=
  markedTransitionVector (principalAmbientTransition (A := A) F) (principalFrameTransition G)

set_option maxRecDepth 1500 in
set_option maxHeartbeats 700000 in
private theorem inverseTransitionVector_natural (f : A →ₐ[K] B) (x : Fin e → LocalizedTest I t A) :
    localizedCoefficientVector J g f ((transitionVector F G).symm x) =
      (transitionVector F G).symm (localizedCoefficientVector I t f x) := by
  apply (transitionVector F G).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := markedTransitionVector_natural
    (principalAmbientTransition (A := A) F) (principalAmbientTransition (A := B) F)
    (principalFrameTransition G) (principalFrameTransition G) (localizedTestCoefficient J g f).toRingHom
    (localizedTestCoefficient I t f).toRingHom (principalAmbientTransition_natural F f)
    (principalFrameTransition_natural G f) ((transitionVector F G).symm x)
  change localizedCoefficientVector I t f ((transitionVector F G) ((transitionVector F G).symm x)) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Read the transported target word basis in the normalized source basis. -/
private def transitionEnd (p : SupportedChart i J g →ₐ[K] A) : Module.End A (Space i.L A) :=
  let W := pointKernel i p
  let Q := markedTransitionQuotient (principalAmbientTransition F) (principalFrameTransition G) W
  (pointBasis i p).symm.toLinearMap.comp (Q.symm.toLinearMap.comp
    ((localizedBasisMap j I t (principalTransitionKernel F G W)).comp (transitionReindexLinear i j A).toLinearMap))

set_option maxRecDepth 1500 in
set_option maxHeartbeats 700000 in
private theorem transitionEnd_apply (p : SupportedChart i J g →ₐ[K] A) (u : Space i.L A) :
    transitionEnd i j F G p u = readPoint i p ((transitionVector F G).symm
      (wordVector j I t (transitionReindexLinear i j A u))) := by
  let Q := markedTransitionQuotient (principalAmbientTransition F) (principalFrameTransition G) (pointKernel i p)
  let x := wordVector j I t (transitionReindexLinear i j A u)
  change (pointBasis i p).symm (Q.symm (localizedBasisMap j I t _ (transitionReindexLinear i j A u))) = _
  rw [localizedBasisMap_apply]
  apply congrArg (pointBasis i p).symm
  apply Q.injective
  rw [LinearEquiv.apply_symm_apply, markedTransitionQuotient_mk]
  change (principalTransitionKernel F G (pointKernel i p)).mkQ x =
    (principalTransitionKernel F G (pointKernel i p)).mkQ ((transitionVector F G) ((transitionVector F G).symm x))
  rw [LinearEquiv.apply_symm_apply]

private theorem transitionEnd_natural_basis (p : SupportedChart i J g →ₐ[K] A) (f : A →ₐ[K] B)
    (b : Col i.L) :
    f ∘ transitionEnd i j F G p (basis i.L A b) =
      transitionEnd i j F G (f.comp p) (basis i.L B b) := by
  have hb : f ∘ basis j.L A (transitionReindex i j b) = basis j.L B (transitionReindex i j b) := by
    funext c
    by_cases hc : c = transitionReindex i j b <;> simp [basis,hc]
  rw [transitionEnd_apply, transitionEnd_apply, readPoint_natural, inverseTransitionVector_natural,
    wordVector_natural]
  simp only [transitionReindexLinear, Module.Basis.equiv_apply, hb]

/-- The universal determinant cutting out the locus where the target
chart's words form a basis after the ambient and frame transitions. -/
def principalTransitionDet : SupportedChart i J g :=
  (transitionEnd i j F G (AlgHom.id K (SupportedChart i J g))).det

set_option maxRecDepth 1500 in
set_option maxHeartbeats 900000 in
/-- The determinant specializes over every commutative test algebra. -/
theorem principalTransitionDet_eval (p : SupportedChart i J g →ₐ[K] A) :
    p (principalTransitionDet i j F G) = (transitionEnd i j F G p).det := by
  let C := SupportedChart i J g
  let L := transitionEnd i j F G (AlgHom.id K C)
  let M := transitionEnd i j F G p
  have he : p.toRingHom.mapMatrix (LinearMap.toMatrix (basis i.L C) (basis i.L C) L) =
      LinearMap.toMatrix (basis i.L A) (basis i.L A) M := by
    ext a b
    have h := congrFun (transitionEnd_natural_basis i j F G (AlgHom.id K C) p b) a
    rw [show p.comp (AlgHom.id K C) = p from rfl] at h
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, L, M]
    have hp (x : C) : p.toRingHom x = p x := rfl
    rw [hp]
    exact h
  change p L.det = M.det
  rw [← LinearMap.det_toMatrix (basis i.L C), ← LinearMap.det_toMatrix (basis i.L A)]
  let N := LinearMap.toMatrix (basis i.L C) (basis i.L C) L
  change p.toRingHom N.det = _
  exact (p.toRingHom.map_det N).trans (congrArg Matrix.det he)

/-- Invertibility of the universal determinant is exactly the actual
transported kernel's target basis condition. -/
theorem principalTransitionDet_iff (p : SupportedChart i J g →ₐ[K] A) :
    IsUnit (p (principalTransitionDet i j F G)) ↔
      Function.Bijective (localizedBasisMap j I t
        (principalTransitionKernel F G (principalSupportKernels i J g p).val)) := by
  rw [principalTransitionDet_eval, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  let W := pointKernel i p
  let Q := markedTransitionQuotient (principalAmbientTransition F) (principalFrameTransition G) W
  let E := Q.symm.trans (pointBasis i p).symm
  let L := localizedBasisMap j I t (principalTransitionKernel F G W)
  change Function.Bijective (E ∘ L ∘ transitionReindexLinear i j A) ↔ Function.Bijective L
  exact (E.bijective.of_comp_iff' _).trans (Function.Bijective.of_comp_iff L (transitionReindexLinear i j A).bijective)

set_option maxHeartbeats 750000 in
abbrev principalTransitionUniversalPoint :
    PrincipalTransitionSource i j F G (Localization.Away (principalTransitionDet i j F G)) :=
  let d := principalTransitionDet i j F G
  let p := IsScalarTower.toAlgHom K (SupportedChart i J g) (Localization.Away d)
  ⟨p,(principalTransitionDet_iff i j F G p).mp (IsLocalization.Away.algebraMap_isUnit d)⟩

/-- The actual coordinate-ring morphism from the first basis cut to the
second supported chart. -/
def principalTransitionRingHom :
    SupportedChart j I t →ₐ[K] Localization.Away (principalTransitionDet i j F G) :=
  (principalTransitionPoints i j F G (principalTransitionUniversalPoint i j F G)).val

/-- Changing to the second normalized chart gives a scheme morphism on
the first supported chart's principal basis cut. -/
def principalTransitionMorphism :
    AffineTest.basic (principalTransitionDet i j F G) ⟶ principalSupportPatch j I t :=
  AffineTest.spec (principalTransitionRingHom i j F G).toRingHom

/-- Evaluating the affine transition morphism gives the normalized
transition on every test algebra. -/
theorem principalTransitionRingHom_eval
    (q : Localization.Away (principalTransitionDet i j F G) →ₐ[K] A) :
    q.comp (principalTransitionRingHom i j F G) =
      (principalTransitionPoints i j F G
        (principalTransitionSource_baseChange i j F G (principalTransitionUniversalPoint i j F G) q)).val :=
  (principalTransitionPoints_natural i j F G (principalTransitionUniversalPoint i j F G) q).symm

end HilbertQuarter.QuotScheme
