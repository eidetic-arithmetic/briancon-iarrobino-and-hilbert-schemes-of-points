import QuotPrincipalAction
import PresentedQuotientCharts
import PresentedQuotientBaseChange
import SmoothAwayJets

/-! # The principal support open in a normalized presented Quot chart -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical BigOperators

namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotFunctor
open QuotPrincipal

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {m e n : ℕ} (i : Index m e n) (J : Ideal (Pol K m))

abbrev PresentedChart := (presentedConditions (e := e) (n := n) J).A i
abbrev PresentedTest := Pol A m ⧸ SmoothJets.presentedIdeal (A := A) J

/-- Forget the ambient polynomial relations from a test point in the
presented chart. -/
def presentedUnderlying (p : PresentedChart i J →ₐ[K] A) : R i K false →ₐ[K] A :=
  p.comp (Ideal.Quotient.mkₐ K (relationIdeal i J))

abbrev presentedEntries (p : PresentedChart i J →ₐ[K] A) :=
  morphEntries i (presentedUnderlying i J p)

abbrev presentedGenerators (p : PresentedChart i J →ₐ[K] A) :=
  generators i.L (presentedEntries i J p)

/-- The original polynomial action in the specified monomial basis. -/
def presentedPolynomialAction (p : PresentedChart i J →ₐ[K] A) :
    Pol A m →ₐ[A] Module.End A (Space i.L A) :=
  PolyModule.rep _ (points K A i.L i.h false (presentedUnderlying i J p)).property.1

private theorem presented_relations_killed (p : PresentedChart i J →ₐ[K] A) :
    SmoothJets.presentedIdeal (A := A) J ≤ RingHom.ker (presentedPolynomialAction i J p).toRingHom := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  let P := presentedUnderlying i J p
  let x := morphEntries i P
  let h := (points K A i.L i.h false P).property
  let ρ := presentedPolynomialAction i J p
  let g := MvPolynomial.map (algebraMap K A) r
  change ρ g = 0
  have hrel : relationIdeal i J ≤ RingHom.ker P.toRingHom := by
    intro a ha
    have hz : Ideal.Quotient.mk (relationIdeal i J) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    exact (congrArg p hz).trans (map_zero p)
  have hg (j : Fin e) : ρ g (generators i.L x j) = 0 :=
    (relationIdeal_alg i J P).mp hrel r hr j
  apply LinearMap.ext
  intro a
  let w := sectionMap i.L A a
  have he := QuotFunctor.split i.L _ _ h a
  change (∑ j, ρ (w j) (generators i.L x j)) = a at he
  rw [← he,LinearMap.zero_apply,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← mul_apply_eq_comp,← map_mul,mul_comm, map_mul,mul_apply_eq_comp,hg,map_zero]

/-- The normalized action factors through the base-changed ambient
presented algebra, with its original generators. -/
def presentedAction (p : PresentedChart i J →ₐ[K] A) :
    PresentedTest (A := A) J →ₐ[A] Module.End A (Space i.L A) :=
  Ideal.Quotient.liftₐ _ (presentedPolynomialAction i J p)
    (fun _ ha => RingHom.mem_ker.mp (presented_relations_killed i J p ha))

@[simp] theorem presentedAction_mk (p : PresentedChart i J →ₐ[K] A) (a : Pol A m) :
    presentedAction i J p (Ideal.Quotient.mk _ a) = presentedPolynomialAction i J p a := rfl

/-- Reduce the specified principal denominator in the test algebra. -/
def presentedDenominator (g : Pol K m) : PresentedTest (A := A) J :=
  Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K A) g)

private theorem map_presented_op (p : PresentedChart i J →ₐ[K] A) (j : A →ₐ[K] B)
    (t : Var m) (v : Space i.L A) :
    j ∘ ops i.L (presentedEntries i J p) t v =
      ops i.L (presentedEntries i J (j.comp p)) t (j ∘ v) := by
  funext c
  simp only [Function.comp_apply,apply_ops i.L i.h,map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  exact map_mul j _ _

theorem presentedPolynomialAction_natural (p : PresentedChart i J →ₐ[K] A) (j : A →ₐ[K] B)
    (a : Pol A m) (v : Space i.L A) :
    j ∘ presentedPolynomialAction i J p a v =
      presentedPolynomialAction i J (j.comp p) (MvPolynomial.map j.toRingHom a) (j ∘ v) := by
  let ρ := presentedPolynomialAction i J p
  let σ := presentedPolynomialAction i J (j.comp p)
  change j ∘ ρ a v = σ (MvPolynomial.map j.toRingHom a) (j ∘ v)
  induction a using MvPolynomial.induction_on generalizing v with
  | C a =>
    funext c
    rw [MvPolynomial.map_C,← MvPolynomial.algebraMap_eq,← MvPolynomial.algebraMap_eq,
      AlgHom.commutes,AlgHom.commutes]
    exact map_mul j a (v c)
  | add a b ha hb =>
    funext c
    simp only [map_add,Function.comp_apply,LinearMap.add_apply,Pi.add_apply]
    exact congrArg₂ (· + ·) (congrFun (ha v) c) (congrFun (hb v) c)
  | mul_X a t ha =>
    simp only [map_mul,MvPolynomial.map_X,mul_apply_eq_comp]
    rw [ha]
    congr 1
    simpa only [ρ,σ,presentedPolynomialAction,PolyModule.rep_X] using map_presented_op i J p j t v

/-- The universal determinant whose principal open imposes support in the
specified principal neighborhood of the original presented affine scheme. -/
def principalSupportDet (g : Pol K m) : PresentedChart i J :=
  (presentedAction i J (AlgHom.id K _) (presentedDenominator J g)).det

theorem principalSupportDet_eval (p : PresentedChart i J →ₐ[K] A) (g : Pol K m) :
    p (principalSupportDet i J g) = (presentedAction i J p (presentedDenominator J g)).det := by
  let C := PresentedChart i J
  let ρ := presentedAction (A := C) i J (AlgHom.id K C) (presentedDenominator J g)
  let σ := presentedAction i J p (presentedDenominator J g)
  have hM : p.toRingHom.mapMatrix (LinearMap.toMatrix (basis i.L C) (basis i.L C) ρ) =
      LinearMap.toMatrix (basis i.L A) (basis i.L A) σ := by
    ext a b
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr]
    have h := congrFun (presentedPolynomialAction_natural i J (AlgHom.id K C) p
      (MvPolynomial.map (algebraMap K C) g) (basis i.L C b)) a
    have hp : p ∘ (basis i.L C b) = basis i.L A b := by
      funext c
      by_cases he : c = b <;> simp [basis,he]
    rw [hp,AlgHom.comp_id,MvPolynomial.map_map] at h
    have hc := p.comp_algebraMap
    change p.toRingHom.comp (algebraMap K C) = algebraMap K A at hc
    rw [hc] at h
    exact h
  change p ρ.det = σ.det
  rw [← LinearMap.det_toMatrix (basis i.L C),← LinearMap.det_toMatrix (basis i.L A)]
  let f : C →+* A := p.toRingHom
  let M : Matrix (Col i.L) (Col i.L) C := LinearMap.toMatrix (basis i.L C) (basis i.L C) ρ
  change f M.det = _
  exact (f.map_det M).trans (congrArg (fun M : Matrix (Col i.L) (Col i.L) A => M.det) hM)


/-- The classical support condition stays a determinant condition over
arbitrary coefficient rings, and is equivalent to a localized action. -/
theorem principalSupport_extends_iff (p : PresentedChart i J →ₐ[K] A) (g : Pol K m) :
    IsUnit (p (principalSupportDet i J g)) ↔
      ∃ f : Localization.Away (presentedDenominator (A := A) J g) →ₐ[A]
          Module.End A (Space i.L A),
        ∀ a, f (algebraMap (PresentedTest (A := A) J) _ a) = presentedAction i J p a := by
  rw [principalSupportDet_eval]
  exact QuotPrincipal.action_extends_iff _ _

/-- The support-open patch is a principal open immersion of schemes. -/
abbrev principalSupportPatch (g : Pol K m) := AffineTest.basic (principalSupportDet i J g)

def principalSupportInclusion (g : Pol K m) :
    principalSupportPatch i J g ⟶ affine (PresentedChart i J) :=
  AffineTest.inclusion (principalSupportDet i J g)

instance (g : Pol K m) : IsOpenImmersion (principalSupportInclusion i J g) :=
  AffineTest.inclusion_open _

private theorem restrictAway_injective {C : Type} [CommRing C] [Algebra K C] (d : C) :
    Function.Injective (fun f : Localization.Away d →ₐ[K] A =>
      f.comp (IsScalarTower.toAlgHom K C (Localization.Away d))) := by
  intro f h he
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply RingHom.ext
  intro a
  exact AlgHom.congr_fun he a

/-- Test algebra points of the principal support open, with the restriction
map to the specified normalized Quot chart. -/
def principalSupportPoints (g : Pol K m) :
    (Localization.Away (principalSupportDet i J g) →ₐ[K] A) ≃
      {p : PresentedChart i J →ₐ[K] A // IsUnit (p (principalSupportDet i J g))} := by
  let d := principalSupportDet i J g
  let r : (Localization.Away d →ₐ[K] A) → {p : PresentedChart i J →ₐ[K] A // IsUnit (p d)} :=
    fun f => ⟨f.comp (IsScalarTower.toAlgHom K (PresentedChart i J) (Localization.Away d)),
      (IsLocalization.Away.algebraMap_isUnit d).map f⟩
  refine Equiv.ofBijective r ⟨fun f h he => restrictAway_injective d (congrArg Subtype.val he),?_⟩
  intro p
  refine ⟨SmoothJets.awaySection d p.val p.property,?_⟩
  apply Subtype.ext
  apply AlgHom.ext
  intro a
  exact SmoothJets.awaySection_algebraMap d p.val p.property a

/-- The principal open test is natural in the entire affine test algebra. -/
theorem principalSupportPoints_natural (g : Pol K m)
    (p : Localization.Away (principalSupportDet i J g) →ₐ[K] A) (j : A →ₐ[K] B) :
    (principalSupportPoints i J g (j.comp p)).val =
      j.comp (principalSupportPoints i J g p).val := rfl

/-- The principal-open factorization test on actual test-scheme morphisms,
for the coefficient algebra on their global sections. -/
theorem principalSupport_factor_iff {T : Scheme.{0}} [Algebra K (AffineTest.global T)]
    (p : PresentedChart i J →ₐ[K] AffineTest.global T) (g : Pol K m) :
    (∃ b : T ⟶ principalSupportPatch i J g,
      b ≫ principalSupportInclusion i J g = (AffineTest.hom _ T).symm p.toRingHom) ↔
      ∃ f : Localization.Away (presentedDenominator (A := AffineTest.global T) J g) →ₐ[AffineTest.global T]
          Module.End (AffineTest.global T) (Space i.L (AffineTest.global T)),
        ∀ a, f (algebraMap (PresentedTest (A := AffineTest.global T) J) _ a) = presentedAction i J p a := by
  change (∃ b, b ≫ AffineTest.inclusion (principalSupportDet i J g) =
      (AffineTest.hom _ T).symm p.toRingHom) ↔ _
  rw [← AffineTest.mem_basic, Equiv.apply_symm_apply]
  exact principalSupport_extends_iff i J p g

end HilbertQuarter.QuotScheme
