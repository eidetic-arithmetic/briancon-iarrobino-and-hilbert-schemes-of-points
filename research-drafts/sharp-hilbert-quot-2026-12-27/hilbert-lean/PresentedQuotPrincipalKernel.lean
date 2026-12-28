import PresentedQuotPrincipal

/-! # Actual localized kernels on the principal Quot patch -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotFunctor QuotPrincipal

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {m e n : ℕ} (i : Index m e n) (J : Ideal (Pol K m)) (g : Pol K m)

abbrev LocalizedTest (A : Type) [CommRing A] [Algebra K A] :=
  Localization.Away (presentedDenominator (A := A) J g)

def presentedPolynomialMap : Pol A m →ₐ[A] PresentedTest (A := A) J :=
  Ideal.Quotient.mkₐ _ _

def localizedPolynomialMap : Pol A m →ₐ[A] LocalizedTest J g A :=
  (IsScalarTower.toAlgHom A (PresentedTest (A := A) J) _).comp (presentedPolynomialMap J)

section Localized

variable (p : PresentedChart i J →ₐ[K] A) (hp : IsUnit (p (principalSupportDet i J g)))

/-- The extended action on the same coefficient module and the same
monomial basis. -/
def supportedAction : LocalizedTest J g A →ₐ[A] Module.End A (Space i.L A) :=
  QuotPrincipal.extendAction (presentedAction i J p) _
    (principalSupportDet_eval i J p g ▸ hp)

theorem supportedAction_polynomial :
    (supportedAction i J g p hp).comp (localizedPolynomialMap (A := A) J g) =
      presentedPolynomialAction i J p := by
  apply AlgHom.ext
  intro a
  exact (QuotPrincipal.extendAction_algebraMap (presentedAction i J p) _
    (principalSupportDet_eval i J p g ▸ hp) _).trans
    (presentedAction_mk i J p a)

@[simp] theorem supportedAction_algebraMap (a : PresentedTest (A := A) J) :
    supportedAction i J g p hp (algebraMap (PresentedTest (A := A) J) (LocalizedTest J g A) a) =
      presentedAction i J p a :=
  QuotPrincipal.extendAction_algebraMap _ _ _ _

/-- The actual stable kernel over the base-changed principal localization. -/
def supportedKernel : Submodule (LocalizedTest J g A) (Fin e → LocalizedTest J g A) :=
  QuotPrincipal.actionKernel (supportedAction i J g p hp) (presentedGenerators i J p)

abbrev presentedPolynomialKernel :=
  (presentedBasisChart (A := A) J i p).val.val

/-- Restricting the localized kernel recovers the original normalized
polynomial kernel, with no new relations. -/
theorem supportedKernel_polynomial_mem (w : Free A m e) :
    QuotPrincipal.vectors (localizedPolynomialMap J g) w ∈ supportedKernel i J g p hp ↔
      w ∈ presentedPolynomialKernel i J p :=
  QuotPrincipal.kernel_vectors _ _ _ _ (supportedAction_polynomial i J g p hp) w

/-- The original polynomial vectors generate the localized kernel as a
module. -/
theorem supportedKernel_span :
    supportedKernel i J g p hp = Submodule.span (LocalizedTest J g A)
      (QuotPrincipal.vectors (localizedPolynomialMap J g) '' (presentedPolynomialKernel i J p : Set (Free A m e))) := by
  let f := IsScalarTower.toAlgHom A (PresentedTest (A := A) J) (LocalizedTest J g A)
  let v := presentedGenerators i J p
  rw [supportedKernel, supportedAction, QuotPrincipal.away_actionKernel]
  congr 1
  ext w
  constructor
  · rintro ⟨a,ha,rfl⟩
    choose b hb using fun j : Fin e => Ideal.Quotient.mk_surjective (a j)
    have he : QuotPrincipal.vectors (localizedPolynomialMap J g) b = QuotPrincipal.vectors f a :=
      funext fun j => congrArg f (hb j)
    exact ⟨b,(supportedKernel_polynomial_mem i J g p hp b).mp
      (he.symm ▸ (QuotPrincipal.kernel_vectors _ _ _ _
        (AlgHom.ext (supportedAction_algebraMap i J g p hp)) a).mpr ha),he⟩
  · rintro ⟨a,ha,rfl⟩
    let b := QuotPrincipal.vectors (presentedPolynomialMap J) a
    have he : QuotPrincipal.vectors (localizedPolynomialMap J g) a = QuotPrincipal.vectors f b := rfl
    exact ⟨b,(QuotPrincipal.kernel_vectors _ _ _ _
      (AlgHom.ext (presentedAction_mk i J p)) a).mpr ha,he.symm⟩

private theorem localizedRead_surj :
    Function.Surjective (QuotPrincipal.read (supportedAction i J g p hp) (presentedGenerators i J p)) := by
  apply QuotPrincipal.read_surjective_of_extension _ _ _ _ (supportedAction_polynomial i J g p hp)
  intro a
  exact ⟨sectionMap i.L A a,QuotFunctor.split i.L _ _
    (points K A i.L i.h false (presentedUnderlying i J p)).property a⟩

/-- The localized quotient is literally the original coefficient-space
module in the given basis. -/
def supportedQuotientEquiv :
    ((Fin e → LocalizedTest J g A) ⧸ supportedKernel i J g p hp) ≃ₗ[A] Space i.L A := by
  let R := QuotPrincipal.read (supportedAction i J g p hp) (presentedGenerators i J p)
  let N := supportedKernel i J g p hp
  have hker : N.restrictScalars A = LinearMap.ker R := rfl
  exact ((Submodule.Quotient.restrictScalarsEquiv A N).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)).trans (R.quotKerEquivOfSurjective (localizedRead_surj i J g p hp))

@[simp] theorem supportedQuotientEquiv_basis (u : Space i.L A) :
    supportedQuotientEquiv i J g p hp ((supportedKernel i J g p hp).mkQ
      (QuotPrincipal.vectors (localizedPolynomialMap J g) (sectionMap i.L A u))) = u := by
  change QuotPrincipal.read (supportedAction i J g p hp) (presentedGenerators i J p)
    (QuotPrincipal.vectors (localizedPolynomialMap J g) (sectionMap i.L A u)) = u
  rw [QuotPrincipal.read_vectors _ _ _ _ (supportedAction_polynomial i J g p hp)]
  exact QuotFunctor.split i.L _ _
    (points K A i.L i.h false (presentedUnderlying i J p)).property u

end Localized

section Coefficients

/-- The induced map of presented test algebras under arbitrary change of
coefficients. -/
def presentedTestCoefficient (j : A →ₐ[K] B) : PresentedTest (A := A) J →ₐ[K] PresentedTest (A := B) J :=
  Ideal.quotientMapₐ _ (MvPolynomial.mapAlgHom j) (by
    apply Ideal.map_le_iff_le_comap.mp
    change Ideal.map (MvPolynomial.mapAlgHom j).toRingHom (Ideal.map (MvPolynomial.map (algebraMap K A)) J) ≤
      Ideal.map (MvPolynomial.map (algebraMap K B)) J
    rw [Ideal.map_map]
    have he : (MvPolynomial.mapAlgHom (σ := Var m) j).toRingHom.comp
        (MvPolynomial.map (algebraMap K A)) = MvPolynomial.map (algebraMap K B) := by
      ext a
      · simp [j.commutes]
      · simp
    rw [he])

@[simp] theorem presentedTestCoefficient_mk (j : A →ₐ[K] B) (a : Pol A m) :
    presentedTestCoefficient J j (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (MvPolynomial.map j.toRingHom a) := rfl

private theorem presentedTestCoefficient_denom (j : A →ₐ[K] B) :
    presentedTestCoefficient J j (presentedDenominator (A := A) J g) =
      presentedDenominator (A := B) J g := by
  simp only [presentedDenominator,presentedTestCoefficient_mk,MvPolynomial.map_map]
  exact congrArg (fun f : K →+* B => Ideal.Quotient.mk _ (MvPolynomial.map f g)) j.comp_algebraMap

private theorem localizedTestCoefficient_unit (j : A →ₐ[K] B) :
    IsUnit (algebraMap (PresentedTest (A := B) J) (LocalizedTest J g B)
      (presentedTestCoefficient J j (presentedDenominator (A := A) J g))) := by
  rw [presentedTestCoefficient_denom J g j]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The same principal localization after extension of the test algebra. -/
def localizedTestCoefficient (j : A →ₐ[K] B) : LocalizedTest J g A →ₐ[K] LocalizedTest J g B :=
  let f := (IsScalarTower.toAlgHom K (PresentedTest (A := B) J) (LocalizedTest J g B)).comp
    (presentedTestCoefficient J j)
  IsLocalization.Away.liftAlgHom (presentedDenominator (A := A) J g) (f := f)
    (localizedTestCoefficient_unit J g j)

theorem localizedTestCoefficient_polynomial (j : A →ₐ[K] B) (a : Pol A m) :
    localizedTestCoefficient J g j (localizedPolynomialMap J g a) =
      localizedPolynomialMap J g (MvPolynomial.map j.toRingHom a) := by
  exact IsLocalization.Away.lift_eq (presentedDenominator (A := A) J g)
    (localizedTestCoefficient_unit J g j) (presentedPolynomialMap J a)

def localizedCoefficientVector (j : A →ₐ[K] B) (w : Fin e → LocalizedTest J g A) :
    Fin e → LocalizedTest J g B := fun k => localizedTestCoefficient J g j (w k)

/-- Changing arbitrary test coefficients extends the actual localized
kernel by the span of its coefficient images. -/
theorem supportedKernel_natural (p : PresentedChart i J →ₐ[K] A)
    (hp : IsUnit (p (principalSupportDet i J g))) (j : A →ₐ[K] B) :
    supportedKernel i J g (j.comp p) (hp.map j) =
      Submodule.span (LocalizedTest J g B) (localizedCoefficientVector (e := e) J g j ''
        (supportedKernel i J g p hp : Set (Fin e → LocalizedTest J g A))) := by
  let U := supportedKernel i J g p hp
  let V := supportedKernel i J g (j.comp p) (hp.map j)
  let W := Submodule.span (LocalizedTest J g B) (localizedCoefficientVector (e := e) J g j '' (U : Set (Fin e → LocalizedTest J g A)))
  let π := QuotPrincipal.vectors (e := e) (localizedPolynomialMap (A := A) J g)
  let π' := QuotPrincipal.vectors (e := e) (localizedPolynomialMap (A := B) J g)
  let c := Change.coeff (m := m) (e := e) j.toRingHom
  let N := presentedPolynomialKernel i J p
  let N' := presentedPolynomialKernel i J (j.comp p)
  have hN : N' = Change.extend j.toRingHom N :=
    Change.natural i.L i.h false j (presentedUnderlying i J p)
  have hv (a : Free A m e) : localizedCoefficientVector J g j (π a) = π' (c a) :=
    funext fun k => localizedTestCoefficient_polynomial J g j (a k)
  change V = W
  apply le_antisymm
  · rw [show V = _ from supportedKernel_span i J g (j.comp p) (hp.map j)]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change a ∈ N' at ha
    rw [hN] at ha
    change π' a ∈ W
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,hb,rfl⟩ := ha
      rw [← hv]
      exact Submodule.subset_span ⟨π b,(supportedKernel_polynomial_mem i J g p hp b).mpr hb,rfl⟩
    | zero =>
      change (fun _ : Fin e => localizedPolynomialMap J g 0) ∈ W
      simp only [map_zero]
      exact W.zero_mem
    | add a b _ _ ha hb =>
      change (fun k => localizedPolynomialMap J g (a k + b k)) ∈ W
      simp only [map_add]
      exact W.add_mem ha hb
    | smul r a _ ha =>
      change (fun k => localizedPolynomialMap J g (r * a k)) ∈ W
      simp only [map_mul]
      exact W.smul_mem _ ha
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change a ∈ U at ha
    rw [show U = _ from supportedKernel_span i J g p hp] at ha
    change localizedCoefficientVector J g j a ∈ V
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,hb,rfl⟩ := ha
      rw [hv]
      apply (supportedKernel_polynomial_mem i J g (j.comp p) (hp.map j) _).mpr
      change c b ∈ N'
      rw [hN]
      exact Submodule.subset_span ⟨b,hb,rfl⟩
    | zero =>
      change (fun _ : Fin e => localizedTestCoefficient J g j 0) ∈ V
      simp only [map_zero]
      exact V.zero_mem
    | add a b _ _ ha hb =>
      change (fun k => localizedTestCoefficient J g j (a k + b k)) ∈ V
      simp only [map_add]
      exact V.add_mem ha hb
    | smul r a _ ha =>
      change (fun k => localizedTestCoefficient J g j (r * a k)) ∈ V
      simp only [map_mul]
      exact V.smul_mem _ ha

end Coefficients

end HilbertQuarter.QuotScheme
