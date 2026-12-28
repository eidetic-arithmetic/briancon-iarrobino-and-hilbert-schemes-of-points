import SmoothRelativeJets
import Mathlib.RingTheory.TensorProduct.MvPolynomial

open scoped TensorProduct
open Algebra TensorProduct

namespace HilbertQuarter.SmoothJets

universe u

variable {K P S A : Type u} [CommRing K] [CommRing P] [CommRing S] [CommRing A]
    [Algebra K P] [Algebra K S] [Algebra K A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Base change of a specified étale chart is étale, with the specified coefficient map. -/
theorem baseChange_etale (c : P →ₐ[K] S) (hc : c.Etale) :
    (Algebra.TensorProduct.map (AlgHom.id A A) c : A ⊗[K] P →ₐ[A] A ⊗[K] S).Etale := by
  let : Algebra P S := c.toRingHom.toAlgebra
  let : IsScalarTower K P S := IsScalarTower.of_algebraMap_eq fun a => (c.commutes a).symm
  let PA := A ⊗[K] P
  let SA := A ⊗[K] S
  let f : PA →ₐ[A] SA := Algebra.TensorProduct.map (AlgHom.id A A) c
  let : Algebra PA SA := f.toRingHom.toAlgebra
  let : Algebra P SA :=
    ((Algebra.TensorProduct.includeRight (A := A)).comp c).toRingHom.toAlgebra
  let : IsScalarTower P S SA := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower P PA SA := IsScalarTower.of_algebraMap_eq (by
    intro p
    change (1 : A) ⊗ₜ[K] c p = f (1 ⊗ₜ[K] p)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply])
  let : IsScalarTower A PA SA := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let : IsScalarTower K PA SA := IsScalarTower.of_algebraMap_eq (by
    intro a
    change algebraMap K SA a = f (algebraMap K PA a)
    exact ((f.restrictScalars K).commutes a).symm)
  let : Algebra.IsPushout P S PA SA :=
    (Algebra.IsPushout.comp_iff K P A PA (T := S) (T' := SA)).mp (inferInstance : Algebra.IsPushout K S A SA)
  exact RingHom.Etale.isStableUnderBaseChange P S PA SA hc

section Coordinate

variable {ι : Type u} (c : MvPolynomial ι K →ₐ[K] S) (x : S →ₐ[K] A)

/-- Coordinate functions centered at a specified point on the base change. -/
noncomputable def pointedCoordinates : MvPolynomial ι A →ₐ[A] A ⊗[K] S :=
  MvPolynomial.aeval (fun i => (1 : A) ⊗ₜ[K] c (MvPolynomial.X i) -
    algebraMap A (A ⊗[K] S) (x (c (MvPolynomial.X i))))

@[simp] theorem pointedCoordinates_X (i : ι) :
    pointedCoordinates c x (MvPolynomial.X i) = (1 : A) ⊗ₜ[K] c (MvPolynomial.X i) -
      algebraMap A (A ⊗[K] S) (x (c (MvPolynomial.X i))) :=
  MvPolynomial.aeval_X _ _

theorem pointedCoordinates_etale (hc : c.Etale) : (pointedCoordinates c x).Etale := by
  let t (i : ι) := x (c (MvPolynomial.X i))
  let E := (translation t).trans (MvPolynomial.algebraTensorAlgEquiv K A).symm
  let g : A ⊗[K] MvPolynomial ι K →ₐ[A] A ⊗[K] S :=
    Algebra.TensorProduct.map (AlgHom.id A A) c
  have hC (a : A) : (MvPolynomial.algebraTensorAlgEquiv (σ := ι) K A).symm
      (MvPolynomial.C a) = a ⊗ₜ[K] (1 : MvPolynomial ι K) :=
    (MvPolynomial.algebraTensorAlgEquiv K A).symm.commutes a
  have h : pointedCoordinates c x = g.comp E.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [E, g, translation, t, hC, Algebra.TensorProduct.map_tmul]
  rw [h]
  have hg : g.toRingHom.Etale := baseChange_etale (A := A) c hc
  exact RingHom.Etale.stableUnderComposition E.toRingHom g.toRingHom
    (RingHom.Etale.of_bijective E.bijective) hg

theorem augmentation_pointedCoordinates :
    (relativeAugmentation x).comp (pointedCoordinates c x) =
      MvPolynomial.aeval (fun _ : ι => (0 : A)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

/-- A specified étale chart gives coordinates for the jet of any section of its
base change, with the chosen variables centered at the section. -/
noncomputable def pointedJetEquiv (hc : c.Etale) {n : ℕ} (hn : 0 < n) :
    (MvPolynomial ι A ⧸ MvPolynomial.idealOfVars ι A ^ n) ≃ₐ[A]
      Jet (relativeAugmentation x) n := by
  let PA := MvPolynomial ι A
  let SA := A ⊗[K] S
  let g := pointedCoordinates c x
  let : Algebra PA SA := g.toRingHom.toAlgebra
  let : IsScalarTower A PA SA := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  let : Algebra.Etale PA SA := (pointedCoordinates_etale c x hc).toAlgebra
  have hker : RingHom.ker ((relativeAugmentation x).comp g).toRingHom =
      MvPolynomial.idealOfVars ι A := by
    rw [augmentation_pointedCoordinates, ker_aeval_zero]
  have hf : IsScalarTower.toAlgHom A PA SA = g := AlgHom.ext fun _ => rfl
  exact (Ideal.quotientEquivAlgOfEq A
    (congrArg (fun J : Ideal PA => J ^ n) hker.symm)).trans
    (hf ▸ etaleEquiv (relativeAugmentation x) hn)

@[simp] theorem pointedJetEquiv_mk (hc : c.Etale) {n : ℕ} (hn : 0 < n)
    (f : MvPolynomial ι A) :
    pointedJetEquiv c x hc hn (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (pointedCoordinates c x f) := by
  rfl

end Coordinate

section Naturality

variable {B : Type u} [CommRing B] [Algebra K B]

/-- Extending test coefficients in the ambient algebra. -/
def coefficientMap (j : A →ₐ[K] B) : A ⊗[K] S →ₐ[K] B ⊗[K] S :=
  Algebra.TensorProduct.map j (AlgHom.id K S)

theorem coefficientMap_augmentation (j : A →ₐ[K] B) (x : S →ₐ[K] A) :
    ((relativeAugmentation (j.comp x)).restrictScalars K).comp (coefficientMap j) =
      j.comp ((relativeAugmentation x).restrictScalars K) := by
  apply Algebra.TensorProduct.ext'
  intro a s
  simp [coefficientMap]

/-- The map of finite neighborhoods induced by changing test coefficients. -/
noncomputable def coefficientJetMap (j : A →ₐ[K] B) (x : S →ₐ[K] A) (n : ℕ) :
    Jet (relativeAugmentation x) n →ₐ[K] Jet (relativeAugmentation (j.comp x)) n :=
  Ideal.quotientMapₐ _ (coefficientMap j) (by
    have h : RingHom.ker (relativeAugmentation x).toRingHom ≤
        Ideal.comap (coefficientMap j).toRingHom
          (RingHom.ker (relativeAugmentation (j.comp x)).toRingHom) := by
      intro a ha
      change relativeAugmentation (j.comp x) (coefficientMap j a) = 0
      have he := AlgHom.congr_fun (coefficientMap_augmentation j x) a
      exact he.trans (by rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        show relativeAugmentation x a = 0 from RingHom.mem_ker.mp ha, map_zero])
    exact (pow_le_pow_left' h n).trans (Ideal.le_comap_pow (coefficientMap j).toRingHom n))

@[simp] theorem coefficientJetMap_mk (j : A →ₐ[K] B) (x : S →ₐ[K] A) (n : ℕ)
    (a : A ⊗[K] S) :
    coefficientJetMap j x n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (coefficientMap j a) :=
  rfl

/-- The coordinate polynomial is unchanged by extension of the coefficient ring. -/
theorem pointedCoordinates_natural {ι : Type u} (c : MvPolynomial ι K →ₐ[K] S)
    (j : A →ₐ[K] B) (x : S →ₐ[K] A) (p : MvPolynomial ι A) :
    coefficientMap j (pointedCoordinates c x p) =
      pointedCoordinates c (j.comp x) (MvPolynomial.map j.toRingHom p) := by
  have h : (coefficientMap j).toRingHom.comp (pointedCoordinates c x).toRingHom =
      (pointedCoordinates c (j.comp x)).toRingHom.comp (MvPolynomial.map j.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change coefficientMap j (pointedCoordinates c x (MvPolynomial.C a)) =
        pointedCoordinates c (j.comp x) (MvPolynomial.map j.toRingHom (MvPolynomial.C a))
      rw [MvPolynomial.map_C]
      simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      change coefficientMap j (a ⊗ₜ[K] (1 : S)) = j a ⊗ₜ[K] (1 : S)
      simp [coefficientMap]
    · intro i
      change coefficientMap j (pointedCoordinates c x (MvPolynomial.X i)) =
        pointedCoordinates c (j.comp x) (MvPolynomial.map j.toRingHom (MvPolynomial.X i))
      simp only [MvPolynomial.map_X, pointedCoordinates_X, map_sub]
      congr 1
      simp [coefficientMap]
  exact DFunLike.congr_fun h p

/-- Canonical pointed jet coordinates are compatible with changing coefficients. -/
theorem pointedJetEquiv_natural {ι : Type u} (c : MvPolynomial ι K →ₐ[K] S)
    (hc : c.Etale) (j : A →ₐ[K] B) (x : S →ₐ[K] A) {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial ι A) :
    coefficientJetMap j x n (pointedJetEquiv c x hc hn (Ideal.Quotient.mk _ p)) =
      pointedJetEquiv c (j.comp x) hc hn
        (Ideal.Quotient.mk _ (MvPolynomial.map j.toRingHom p)) := by
  change Ideal.Quotient.mk (RingHom.ker (relativeAugmentation (j.comp x)).toRingHom ^ n)
      (coefficientMap j (pointedCoordinates c x p)) =
    Ideal.Quotient.mk _ (pointedCoordinates c (j.comp x) (MvPolynomial.map j.toRingHom p))
  rw [pointedCoordinates_natural]

end Naturality

end HilbertQuarter.SmoothJets
