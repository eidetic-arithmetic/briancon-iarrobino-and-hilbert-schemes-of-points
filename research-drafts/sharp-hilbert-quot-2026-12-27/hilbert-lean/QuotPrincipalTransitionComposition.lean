import QuotPrincipalTransition

/-! # Composition of the actual principal support transition morphisms -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing ChartPoints MatrixChart Monomial Overlap PolyModule QuotFunctor SmoothJets

variable {K : Type} [Field K] {m m' m'' e n : ℕ}
    {J : Ideal (Pol K m)} {g : Pol K m}
    {I : Ideal (Pol K m')} {t : Pol K m'}
    {H : Ideal (Pol K m'')} {u : Pol K m''}
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (L : PrincipalAmbient I t ≃ₐ[K] PrincipalAmbient H u)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)
    (D : (Matrix (Fin e) (Fin e) (PrincipalAmbient H u))ˣ)

private theorem transition_comp_on_affine_test {A : Type} [CommRing A] [Algebra K A]
    (i : Index m e n) (j : Index m' e n) (k : Index m'' e n)
    (p : PrincipalTransitionSource i j F G A) (q : PrincipalTransitionSource j k L D A)
    (hq : q.val = (principalTransitionPoints i j F G p).val) :
    principalSupportRealize J g i p.val ≫ (principalSupportTransition F G ≫
      principalSupportTransition L D) =
      principalSupportRealize J g i p.val ≫
        principalSupportTransition (F.trans L) (mapFrame L.toAlgHom G * D) := by
  let v := principalTransitionSource_comp i j k F L G D p q hq
  have h₁ := (principalSupportTransition_realize F G i j p).trans
    (congrArg (principalSupportRealize I t j) hq.symm)
  have h₂ := principalSupportTransition_realize L D j k q
  have hc := congrArg (principalSupportRealize H u k)
    (principalTransitionPoints_comp i j k F L G D p q hq)
  have h₃ := principalSupportTransition_realize (F.trans L) (mapFrame L.toAlgHom G * D) i k v
  rw [← Category.assoc]
  exact (congrArg (fun z => z ≫ principalSupportTransition L D) h₁).trans
    (h₂.trans (hc.trans h₃.symm))

private abbrev FirstCutRing (i : Index m e n) (j : Index m' e n) :=
  Localization.Away (principalTransitionDet i j F G)

private def secondCutDet (i : Index m e n) (j : Index m' e n) (k : Index m'' e n) :
    FirstCutRing F G i j :=
  principalTransitionRingHom i j F G (principalTransitionDet j k L D)

private theorem secondCut_covers (i : Index m e n) (j : Index m' e n)
    (A : Type) [Field A] [Algebra K A] (p : FirstCutRing F G i j →ₐ[K] A) :
    ∃ k, IsUnit (p (secondCutDet F L G D i j k)) := by
  let q := p.comp (principalTransitionRingHom i j F G)
  obtain ⟨k,_,hk⟩ := exists_localizedTransitionBasis I t L D j q
  exact ⟨k,(principalTransitionDet_iff j k L D q).mpr hk⟩

private theorem spec_comp_alg {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] (a : A →ₐ[K] B) (b : B →ₐ[K] C) :
    spec b.toRingHom ≫ spec a.toRingHom = spec (b.comp a).toRingHom := by
  unfold spec
  rw [← Spec.map_comp]
  rfl

private theorem principalRealize_precompose {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (i : Index m e n)
    (p : PrincipalSupportRing J g i →ₐ[K] A) (q : A →ₐ[K] B) :
    spec q.toRingHom ≫ principalSupportRealize J g i p =
      principalSupportRealize J g i (q.comp p) := by
  unfold principalSupportRealize
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun z => z ≫ toPrincipalSupportOpen J g i) (spec_comp_alg p q))

private theorem firstCut_realize (i : Index m e n) (j : Index m' e n) :
    (principalTransitionCover F G).f ⟨i,j⟩ =
      principalSupportRealize J g i (principalTransitionUniversalPoint i j F G).val := rfl

private theorem transition_comp_on_test_firstCut {A : Type} [CommRing A] [Algebra K A]
    (i : Index m e n) (j : Index m' e n) (k : Index m'' e n)
    (ω : FirstCutRing F G i j →ₐ[K] A) (hω : IsUnit (ω (secondCutDet F L G D i j k))) :
    spec ω.toRingHom ≫ ((principalTransitionCover F G).f ⟨i,j⟩ ≫
      (principalSupportTransition F G ≫ principalSupportTransition L D)) =
    spec ω.toRingHom ≫ ((principalTransitionCover F G).f ⟨i,j⟩ ≫
      principalSupportTransition (F.trans L) (mapFrame L.toAlgHom G * D)) := by
  let p : PrincipalTransitionSource i j F G A :=
    principalTransitionSource_baseChange i j F G (principalTransitionUniversalPoint i j F G) ω
  let q₀ : SupportedChart j I t →ₐ[K] A := ω.comp (principalTransitionRingHom i j F G)
  have hq₀ : IsUnit (q₀ (principalTransitionDet j k L D)) := hω
  let q : PrincipalTransitionSource j k L D A :=
    ⟨q₀,(principalTransitionDet_iff j k L D q₀).mp hq₀⟩
  have hq : q.val = (principalTransitionPoints i j F G p).val :=
    principalTransitionRingHom_eval (A := A) i j F G ω
  have hsrc : spec ω.toRingHom ≫ (principalTransitionCover F G).f ⟨i,j⟩ =
      principalSupportRealize J g i p.val :=
    (congrArg (fun z => spec ω.toRingHom ≫ z) (firstCut_realize F G i j)).trans
      (principalRealize_precompose i (principalTransitionUniversalPoint i j F G).val ω)
  let T₁ := principalSupportTransition (n := n) F G ≫ principalSupportTransition L D
  let T₂ := principalSupportTransition (n := n) (F.trans L) (mapFrame L.toAlgHom G * D)
  change spec ω.toRingHom ≫ ((principalTransitionCover F G).f ⟨i,j⟩ ≫ T₁) =
    spec ω.toRingHom ≫ ((principalTransitionCover F G).f ⟨i,j⟩ ≫ T₂)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ T₁) hsrc).trans
    ((transition_comp_on_affine_test F L G D i j k p q hq).trans
      ((congrArg (fun z => z ≫ T₂) hsrc.symm).trans (Category.assoc _ _ _))))

private theorem equal_on_cut_of_test {R : Type} [CommRing R] [Algebra K R]
    {Y : Scheme.{0}} (d : R) (f h : affine R ⟶ Y)
    (hh : ∀ (A : Type) [CommRing A] [Algebra K A] (p : R →ₐ[K] A),
      IsUnit (p d) → spec p.toRingHom ≫ f = spec p.toRingHom ≫ h) :
    inclusion d ≫ f = inclusion d ≫ h :=
  hh (Localization.Away d) (IsScalarTower.toAlgHom K R (Localization.Away d))
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d)

private theorem transition_comp_on_double_cut (i : Index m e n) (j : Index m' e n)
    (k : Index m'' e n) :
    inclusion (secondCutDet F L G D i j k) ≫ ((principalTransitionCover F G).f ⟨i,j⟩ ≫
      (principalSupportTransition F G ≫ principalSupportTransition L D)) =
    inclusion (secondCutDet F L G D i j k) ≫ ((principalTransitionCover F G).f ⟨i,j⟩ ≫
      principalSupportTransition (F.trans L) (mapFrame L.toAlgHom G * D)) := by
  apply equal_on_cut_of_test (K := K)
  intro A _ _ ω hω
  exact transition_comp_on_test_firstCut F L G D i j k ω hω

/-- The glued principal support transitions compose with the product of
the transported first frame matrix and the second frame matrix. -/
theorem principalSupportTransition_trans :
    principalSupportTransition (n := n) F G ≫ principalSupportTransition L D =
      principalSupportTransition (F.trans L) (mapFrame L.toAlgHom G * D) := by
  apply (principalTransitionCover F G).hom_ext
  rintro ⟨i,j⟩
  change Index m e n at i
  change Index m' e n at j
  let d := secondCutDet F L G D i j
  let W := principalCoverOfFieldUnits (K := K) d (secondCut_covers F L G D i j)
  exact W.hom_ext _ _ fun k => transition_comp_on_double_cut F L G D i j k

end HilbertQuarter.QuotScheme
