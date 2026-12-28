import SmoothJetCoordinates
import Mathlib.RingTheory.Localization.BaseChange

/-! # Pointed finite jets on principal neighborhoods -/

open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

universe u

variable {K S A B : Type u} [CommRing K] [CommRing S] [CommRing A] [CommRing B]
    [Algebra K S] [Algebra K A] [Algebra K B]

/-- A section whose value at the denominator is a unit restricts to the
principal neighborhood. -/
noncomputable def awaySection (g : S) (x : S →ₐ[K] A) (hx : IsUnit (x g)) :
    Localization.Away g →ₐ[K] A :=
  IsLocalization.Away.liftAlgHom g hx

@[simp] theorem awaySection_algebraMap (g : S) (x : S →ₐ[K] A) (hx : IsUnit (x g)) (s : S) :
    awaySection g x hx (algebraMap S (Localization.Away g) s) = x s :=
  IsLocalization.Away.lift_eq g hx s

theorem awaySection_natural (g : S) (x : S →ₐ[K] A) (hx : IsUnit (x g)) (j : A →ₐ[K] B) :
    j.comp (awaySection g x hx) = awaySection g (j.comp x) (hx.map j) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers g)
  ext s
  change j (awaySection g x hx (algebraMap S (Localization.Away g) s)) =
    awaySection g (j.comp x) (hx.map j) (algebraMap S (Localization.Away g) s)
  exact (congrArg j (awaySection_algebraMap g x hx s)).trans
    (awaySection_algebraMap g (j.comp x) (hx.map j) s).symm

/-- The ordinary algebra localization map after extending test coefficients. -/
def awayCoefficientMap (g : S) :
    A ⊗[K] S →ₐ[A] A ⊗[K] Localization.Away g :=
  Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom K S _)

@[simp] theorem awayCoefficientMap_tmul (g : S) (a : A) (s : S) :
    awayCoefficientMap g (a ⊗ₜ[K] s) = a ⊗ₜ[K] algebraMap S (Localization.Away g) s := by
  simp [awayCoefficientMap]

theorem awayCoefficientMap_augmentation (g : S) (x : S →ₐ[K] A) (hx : IsUnit (x g)) :
    (relativeAugmentation (awaySection g x hx)).comp (awayCoefficientMap g) =
      relativeAugmentation x := by
  apply Algebra.TensorProduct.ext'
  intro a s
  simp

/-- The map on finite neighborhoods induced by a principal open restriction
is an isomorphism when the section lies in that open. -/
noncomputable def awayJetEquiv (g : S) (x : S →ₐ[K] A) (hx : IsUnit (x g))
    {n : ℕ} (hn : 0 < n) :
    Jet (relativeAugmentation x) n ≃ₐ[A] Jet (relativeAugmentation (awaySection g x hx)) n := by
  let R := A ⊗[K] S
  let T := A ⊗[K] Localization.Away g
  let z := relativeAugmentation (awaySection g x hx)
  let c := IsScalarTower.toAlgHom K S (Localization.Away g)
  have hc : c.Etale := RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway g)
  let f : R →ₐ[A] T := awayCoefficientMap g
  have hf : f.Etale := baseChange_etale (A := A) c hc
  let : Algebra R T := f.toRingHom.toAlgebra
  let : IsScalarTower A R T := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let : Algebra.Etale R T := hf.toAlgebra
  have ht : IsScalarTower.toAlgHom A R T = f := AlgHom.ext fun _ => rfl
  have he : RingHom.ker (relativeAugmentation x).toRingHom =
      RingHom.ker (z.comp (IsScalarTower.toAlgHom A R T)).toRingHom := by
    rw [ht]
    exact congrArg (fun x : R →ₐ[A] A => RingHom.ker x.toRingHom)
      (awayCoefficientMap_augmentation g x hx).symm
  exact (Ideal.quotientEquivAlgOfEq A (congrArg (fun I : Ideal R => I ^ n) he)).trans
    (etaleEquiv z hn)

@[simp] theorem awayJetEquiv_mk (g : S) (x : S →ₐ[K] A) (hx : IsUnit (x g))
    {n : ℕ} (hn : 0 < n) (a : A ⊗[K] S) :
    awayJetEquiv g x hx hn (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (awayCoefficientMap g a) :=
  rfl

/-- After changing coefficients, the pointed localization maps commute on
the actual jets. The point on the localization is the restricted section. -/
theorem awayJetEquiv_natural (g : S) (x : S →ₐ[K] A) (hx : IsUnit (x g))
    (j : A →ₐ[K] B) {n : ℕ} (hn : 0 < n) (a : Jet (relativeAugmentation x) n) :
    (Ideal.quotientEquivAlgOfEq K (by rw [awaySection_natural g x hx j]))
      (coefficientJetMap j (awaySection g x hx) n (awayJetEquiv g x hx hn a)) =
        awayJetEquiv g (j.comp x) (hx.map j) hn (coefficientJetMap j x n a) := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk _ (coefficientMap j (awayCoefficientMap g b)) =
    Ideal.Quotient.mk _ (awayCoefficientMap g (coefficientMap j b))
  have he : (coefficientMap (S := Localization.Away g) j).comp
      ((awayCoefficientMap (K := K) (A := A) g).restrictScalars K) =
      ((awayCoefficientMap (K := K) (A := B) g).restrictScalars K).comp (coefficientMap (S := S) j) := by
    apply Algebra.TensorProduct.ext'
    intro a s
    simp [coefficientMap]
  exact congrArg (Ideal.Quotient.mk _) (AlgHom.congr_fun he b)

end HilbertQuarter.SmoothJets
