import QuotPrincipalRefinement
import QuotPrincipalUnitOpen
import QuotSupportKernelCompare
import LocalizedQuotBasisCover
import PresentedQuotPrincipalCut
import PresentedQuotPrincipalCocycle

/-! # The glued transition between two actual principal support opens -/

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing ChartPoints MatrixChart Monomial Overlap PolyModule QuotFunctor SmoothJets

variable {K : Type} [Field K] {m m' e n : ℕ}
    {J : Ideal (Pol K m)} {g : Pol K m} {I : Ideal (Pol K m')} {t : Pol K m'}
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)

local notation "U" => principalSupportOpen (e := e) (n := n) J g
local notation "V" => principalSupportOpen (e := e) (n := n) I t

private theorem transitionDet_field_cover (i : Index m e n)
    (A : Type) [Field A] [Algebra K A] (p : SupportedChart i J g →ₐ[K] A) :
    ∃ j : Index m' e n, IsUnit (p (principalTransitionDet i j F G)) := by
  obtain ⟨j,_,hj⟩ := exists_localizedTransitionBasis J g F G i p
  exact ⟨j,(principalTransitionDet_iff i j F G p).mpr hj⟩

/-- The supported source is actually covered by the cuts where a
normalized target basis exists. -/
def principalTransitionCover : (U : Scheme).OpenCover.{0} :=
  principalSupportRefinement J g (fun i j => principalTransitionDet i j F G)
    (transitionDet_field_cover F G)

private abbrev TransitionCutRing (i : Index m e n) (j : Index m' e n) :=
  Localization.Away (principalTransitionDet i j F G)

private def sourceCutInclusion (i : Index m e n) (j : Index m' e n) :
    affine (TransitionCutRing F G i j) ⟶ (U : Scheme) :=
  inclusion (principalTransitionDet i j F G) ≫ toPrincipalSupportOpen J g i

private def targetCutTransition (i : Index m e n) (j : Index m' e n) :
    affine (TransitionCutRing F G i j) ⟶ (V : Scheme) :=
  principalTransitionMorphism i j F G ≫ toPrincipalSupportOpen I t j

private theorem spec_algComp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] (u : A →ₐ[K] B) (v : B →ₐ[K] C) :
    spec v.toRingHom ≫ spec u.toRingHom = spec (v.comp u).toRingHom := by
  unfold spec
  rw [← Spec.map_comp]
  rfl

private theorem sourceCutInclusion_base (i : Index m e n) (j : Index m' e n) :
    sourceCutInclusion F G i j ≫ principalSupportBase (e := e) (n := n) J g =
      spec (algebraMap K (TransitionCutRing F G i j)) := by
  rw [sourceCutInclusion,Category.assoc,toPrincipalSupportOpen_base]
  unfold inclusion spec
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K
    (SupportedChart i J g) (TransitionCutRing F G i j)).symm)

private theorem sourceCutInclusion_spec {A : Type} [CommRing A] [Algebra K A]
    (i : Index m e n) (j : Index m' e n) (p : TransitionCutRing F G i j →ₐ[K] A) :
    spec p.toRingHom ≫ sourceCutInclusion F G i j =
      principalSupportRealize J g i (p.comp (principalTransitionUniversalPoint i j F G).val) := by
  change spec p.toRingHom ≫ (_ ≫ toPrincipalSupportOpen J g i) = _ ≫ toPrincipalSupportOpen J g i
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun z => z ≫ toPrincipalSupportOpen J g i)
    (spec_algComp (principalTransitionUniversalPoint i j F G).val p)

private theorem targetCutTransition_spec {A : Type} [CommRing A] [Algebra K A]
    (i : Index m e n) (j : Index m' e n) (p : TransitionCutRing F G i j →ₐ[K] A) :
    spec p.toRingHom ≫ targetCutTransition F G i j =
      principalSupportRealize I t j (p.comp (principalTransitionRingHom i j F G)) := by
  change spec p.toRingHom ≫ (_ ≫ toPrincipalSupportOpen I t j) = _ ≫ toPrincipalSupportOpen I t j
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun z => z ≫ toPrincipalSupportOpen I t j)
    (spec_algComp (principalTransitionRingHom i j F G) p)

private theorem specializedCutKernel {A : Type} [CommRing A] [Algebra K A]
    (i : Index m e n) (j : Index m' e n) (p : TransitionCutRing F G i j →ₐ[K] A) :
    (principalSupportKernels j I t (p.comp (principalTransitionRingHom i j F G))).val =
      principalTransitionKernel F G
        (principalSupportKernels i J g (p.comp (principalTransitionUniversalPoint i j F G).val)).val := by
  exact (congrArg (fun f => (principalSupportKernels j I t f).val)
    (principalTransitionRingHom_eval i j F G p)).trans
    (principalTransitionPoints_kernel i j F G
      (principalTransitionSource_baseChange i j F G (principalTransitionUniversalPoint i j F G) p))

private theorem transitionCut_compatible (A : CommRingCat.{0})
    (i i' : Index m e n) (j j' : Index m' e n)
    (a : Spec A ⟶ affine (TransitionCutRing F G i j))
    (b : Spec A ⟶ affine (TransitionCutRing F G i' j'))
    (h : a ≫ sourceCutInclusion F G i j = b ≫ sourceCutInclusion F G i' j') :
    a ≫ targetCutTransition F G i j = b ≫ targetCutTransition F G i' j' := by
  let a₀ := (Spec.preimage a).hom
  let b₀ := (Spec.preimage b).hom
  have ha : spec a₀ = a := Spec.map_preimage a
  have hb : spec b₀ = b := Spec.map_preimage b
  have hbase := congrArg (fun z => z ≫ principalSupportBase (e := e) (n := n) J g) h
  simp only [Category.assoc,sourceCutInclusion_base,← ha,← hb] at hbase
  unfold spec at hbase
  rw [← Spec.map_comp,← Spec.map_comp] at hbase
  have hscalar : a₀.comp (algebraMap K (TransitionCutRing F G i j)) =
      b₀.comp (algebraMap K (TransitionCutRing F G i' j')) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hbase)
  let : Algebra K A := (a₀.comp (algebraMap K (TransitionCutRing F G i j))).toAlgebra
  let p : TransitionCutRing F G i j →ₐ[K] A := ⟨a₀,fun _ => rfl⟩
  let q : TransitionCutRing F G i' j' →ₐ[K] A := ⟨b₀,fun r => (DFunLike.congr_fun hscalar r).symm⟩
  change spec p.toRingHom = a at ha
  change spec q.toRingHom = b at hb
  have hs₁ := (congrArg (fun z => z ≫ sourceCutInclusion F G i j) ha.symm).trans
    (sourceCutInclusion_spec F G i j p)
  have hs₂ := (congrArg (fun z => z ≫ sourceCutInclusion F G i' j') hb.symm).trans
    (sourceCutInclusion_spec F G i' j' q)
  have hk := (principalSupportRealize_eq_iff_kernel J g _ _).mp (hs₁.symm.trans (h.trans hs₂))
  have ht := (specializedCutKernel F G i j p).trans
    ((congrArg (principalTransitionKernel F G) hk).trans (specializedCutKernel F G i' j' q).symm)
  have ht₁ := (congrArg (fun z => z ≫ targetCutTransition F G i j) ha.symm).trans
    (targetCutTransition_spec F G i j p)
  have ht₂ := (congrArg (fun z => z ≫ targetCutTransition F G i' j') hb.symm).trans
    (targetCutTransition_spec F G i' j' q)
  exact ht₁.trans ((principalSupportRealize_eq_iff_kernel I t _ _).mpr ht |>.trans ht₂.symm)

/-- Changing the ambient principal presentation and frame gives an actual
scheme morphism between the glued principal support opens. -/
def principalSupportTransition : (U : Scheme) ⟶ (V : Scheme) :=
  glueOnAffineTests (principalTransitionCover F G)
    (fun k => targetCutTransition F G k.1 k.2) fun A k l a b h => by
      exact transitionCut_compatible F G A k.1 l.1 k.2 l.2 a b h

/-- The global morphism restricts to the actual normalized transition on
each principal basis cut. -/
@[reassoc]
theorem principalSupportTransition_chart (i : Index m e n) (j : Index m' e n) :
    sourceCutInclusion F G i j ≫ principalSupportTransition F G =
      targetCutTransition F G i j :=
  comp_glueOnAffineTests (principalTransitionCover F G) _ _ ⟨i,j⟩

/-- On an affine test point for which a target word basis is fixed, the
glued morphism performs the actual marked-kernel transition. -/
theorem principalSupportTransition_realize {A : Type} [CommRing A] [Algebra K A]
    (i : Index m e n) (j : Index m' e n)
    (p : PrincipalTransitionSource i j F G A) :
    principalSupportRealize J g i p.val ≫ principalSupportTransition F G =
      principalSupportRealize I t j (principalTransitionPoints i j F G p).val := by
  let d := principalTransitionDet i j F G
  have hd : IsUnit (p.val d) := (principalTransitionDet_iff i j F G p.val).mpr p.property
  let q : TransitionCutRing F G i j →ₐ[K] A := awaySection d p.val hd
  have hq : q.comp (principalTransitionUniversalPoint i j F G).val = p.val :=
    AlgHom.ext (awaySection_algebraMap d p.val hd)
  have hQ : principalTransitionSource_baseChange i j F G
      (principalTransitionUniversalPoint i j F G) q = p := Subtype.ext hq
  have hs := (sourceCutInclusion_spec F G i j q).trans (congrArg (principalSupportRealize J g i) hq)
  have ht := (targetCutTransition_spec F G i j q).trans
    (congrArg (principalSupportRealize I t j) ((principalTransitionRingHom_eval i j F G q).trans
      (congrArg (fun p' => (principalTransitionPoints i j F G p').val) hQ)))
  rw [← hs,Category.assoc,principalSupportTransition_chart]
  exact ht

private theorem targetCutTransition_base (i : Index m e n) (j : Index m' e n) :
    targetCutTransition F G i j ≫ principalSupportBase (e := e) (n := n) I t =
      spec (algebraMap K (TransitionCutRing F G i j)) := by
  rw [targetCutTransition,Category.assoc,toPrincipalSupportOpen_base]
  unfold principalTransitionMorphism spec
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (principalTransitionRingHom i j F G).comp_algebraMap)

/-- The principal transition is a morphism over the common ground field. -/
@[reassoc]
theorem principalSupportTransition_base :
    principalSupportTransition F G ≫ principalSupportBase (e := e) (n := n) I t = principalSupportBase (e := e) (n := n) J g := by
  apply (principalTransitionCover F G).hom_ext
  rintro ⟨i,j⟩
  change Index m e n at i
  change Index m' e n at j
  change sourceCutInclusion F G i j ≫ (principalSupportTransition F G ≫ principalSupportBase (e := e) (n := n) I t) =
    sourceCutInclusion F G i j ≫ principalSupportBase (e := e) (n := n) J g
  rw [← Category.assoc,principalSupportTransition_chart,targetCutTransition_base,sourceCutInclusion_base]

private theorem inverse_on_realized_transition {A : Type} [CommRing A] [Algebra K A]
    (F' : PrincipalAmbient I t ≃ₐ[K] PrincipalAmbient J g)
    (G' : (Matrix (Fin e) (Fin e) (PrincipalAmbient J g))ˣ)
    (hInv : principalTransitionKernel (A := A) F' G' =
      (principalTransitionKernel (A := A) F G).symm)
    (i : Index m e n) (j : Index m' e n) (p : PrincipalTransitionSource i j F G A) :
    principalSupportRealize J g i p.val ≫ (principalSupportTransition F G ≫
      principalSupportTransition F' G') = principalSupportRealize J g i p.val := by
  let q := principalTransitionPoints i j F G p
  let W := (principalSupportKernels j I t q.val).val
  have hInvK : principalTransitionKernel F' G' W = (principalTransitionKernel F G).symm W :=
    DFunLike.congr_fun hInv W
  have hBasis : Function.Bijective (localizedBasisMap i J g (principalTransitionKernel F' G' W)) :=
    (congrArg (fun N => Function.Bijective (localizedBasisMap i J g N)) hInvK).mpr q.property
  let q' : PrincipalTransitionSource j i F' G' A := ⟨q.val,hBasis⟩
  have hforward : W = principalTransitionKernel F G (principalSupportKernels i J g p.val).val :=
    principalTransitionPoints_kernel i j F G p
  have hback := (principalTransitionPoints_kernel j i F' G' q').trans
    (hInvK.trans ((congrArg (principalTransitionKernel F G).symm hforward).trans
      (OrderIso.symm_apply_apply _ _)))
  have hrestore := (principalSupportRealize_eq_iff_kernel J g
    (principalTransitionPoints j i F' G' q').val p.val).mpr hback
  rw [← Category.assoc]
  exact (congrArg (fun z => z ≫ principalSupportTransition F' G')
    (principalSupportTransition_realize F G i j p)).trans
    ((principalSupportTransition_realize F' G' j i q').trans hrestore)

private theorem sourceCutInclusion_realize_id (i : Index m e n) (j : Index m' e n) :
    sourceCutInclusion F G i j =
      principalSupportRealize J g i (principalTransitionUniversalPoint i j F G).val := by
  let A := TransitionCutRing F G i j
  have hid : spec (AlgHom.id K A).toRingHom = 𝟙 (affine A) := by
    change Spec.map (𝟙 (CommRingCat.of A)) = _
    exact Spec.map_id _
  have h := sourceCutInclusion_spec F G i j (AlgHom.id K A)
  have hidp : (AlgHom.id K A).comp (principalTransitionUniversalPoint i j F G).val =
      (principalTransitionUniversalPoint i j F G).val := rfl
  exact ((Category.id_comp _).symm.trans
    ((congrArg (fun z => z ≫ sourceCutInclusion F G i j) hid.symm).trans h)).trans
    (congrArg (principalSupportRealize J g i) hidp)

private theorem principalSupportTransition_comp_eq_id
    (F' : PrincipalAmbient I t ≃ₐ[K] PrincipalAmbient J g)
    (G' : (Matrix (Fin e) (Fin e) (PrincipalAmbient J g))ˣ)
    (hInv : ∀ (A : Type) [CommRing A] [Algebra K A],
      principalTransitionKernel (A := A) F' G' = (principalTransitionKernel (A := A) F G).symm) :
    principalSupportTransition F G ≫ principalSupportTransition F' G' = 𝟙 (U : Scheme) := by
  apply (principalTransitionCover F G).hom_ext
  rintro ⟨i,j⟩
  change Index m e n at i
  change Index m' e n at j
  have h := inverse_on_realized_transition F G F' G' (hInv (TransitionCutRing F G i j))
    i j (principalTransitionUniversalPoint i j F G)
  have hs := sourceCutInclusion_realize_id F G i j
  exact (congrArg (fun z => z ≫ (principalSupportTransition F G ≫ principalSupportTransition F' G'))
    hs).trans (h.trans (hs.symm.trans (Category.comp_id _).symm))

/-- The concrete principal support opens associated to two coordinate
presentations of a common affine open are isomorphic, including the
specified change of frame. -/
def principalSupportTransitionIso : (U : Scheme) ≅ (V : Scheme) := by
  let F' := F.symm
  let G' := principalInverseFrame F G
  have hInv (A : Type) [CommRing A] [Algebra K A] :
      principalTransitionKernel (A := A) F' G' = (principalTransitionKernel (A := A) F G).symm := by
    ext1
    funext W
    exact (principalTransitionKernel_symm F G W).symm
  refine ⟨principalSupportTransition F G,principalSupportTransition F' G',
    principalSupportTransition_comp_eq_id F G F' G' hInv,?_⟩
  apply principalSupportTransition_comp_eq_id F' G' F G
  intro A _ _
  rw [hInv A,OrderIso.symm_symm]

/-- An actual polynomial presentation of the ambient localization yields
an isomorphism from the principal support open to its presented Quot scheme. -/
def principalSupportIsoOfPresentation
    (P : PrincipalAmbient J g ≃ₐ[K] (Pol K m' ⧸ I)) :
    (U : Scheme) ≅ (presentedConditions (e := e) (n := n) I).cutScheme := by
  let R := Pol K m' ⧸ I
  let L := PrincipalAmbient I (1 : Pol K m')
  let : IsLocalization.Away (1 : R) L := by
    change IsLocalization.Away (1 : R) (Localization.Away (Ideal.Quotient.mk I 1))
    rw [map_one]
    infer_instance
  let E : R ≃ₐ[K] L := (IsLocalization.atOne R L).restrictScalars K
  exact principalSupportTransitionIso (P.trans E) 1 ≪≫ principalSupportOpenOneIso I

end HilbertQuarter.QuotScheme
