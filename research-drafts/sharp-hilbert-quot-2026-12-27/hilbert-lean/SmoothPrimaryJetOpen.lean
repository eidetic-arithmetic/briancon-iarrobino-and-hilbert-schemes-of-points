import PrimaryJetIntrinsicSpread
import PrimaryJetAmbient
import SmoothPrimaryJetDimension

/-! # Smooth intrinsic primary jets on a dense open of a matrix family -/

noncomputable section
open AlgebraicGeometry Matrix MvPolynomial
open scoped Classical TensorProduct

namespace HilbertQuarter.PrimaryCertificate
open SmoothJets AlgebraicSpread BasicOpenColumns

private theorem exists_relativeAugmentation {K F S : Type}
    [Field K] [Field F] [Algebra K F] [CommRing S] [Algebra K S]
    (x : F ⊗[K] S →ₐ[F] F) :
    ∃ p : S →ₐ[K] F, relativeAugmentation p = x := by
  let p := (x.restrictScalars K).comp Algebra.TensorProduct.includeRight
  refine ⟨p,?_⟩
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    change relativeAugmentation p (a ⊗ₜ[K] (1 : S)) =
      x (algebraMap F (F ⊗[K] S) a)
    simp only [relativeAugmentation_tmul,map_one,mul_one]
    exact (x.commutes a).symm
  · apply AlgHom.ext
    intro s
    change relativeAugmentation p ((1 : F) ⊗ₜ[K] s) = _
    rw [relativeAugmentation_tmul,one_mul]

variable {K S R Q G U I C V E J : Type}
    [Field K] [CommRing S] [Algebra K S] [CommRing R] [IsDomain R]
    [qField : Field Q] [rqAlg : Algebra R Q] [rqFrac : IsFractionRing R Q]
    [Field G] [Algebra K G] [qgAlg : Algebra Q G] [Algebra R G]
    [rqg : IsScalarTower R Q G] [qg : Algebra.IsAlgebraic Q G]
    [Finite U] [Fintype I] [Fintype C] [Fintype V] [Nonempty V] [Fintype J] [Nonempty J]

include qField rqAlg rqFrac qgAlg rqg qg in
/-- After spreading a generic primary certificate on a smooth affine
algebra, any presented ambient action in a fiber gives a genuine marked
support point and a free module in the intrinsic jet at that point. -/
theorem smooth_primary_free_on_basicOpen {r : ℕ}
    [SmoothOfRelativeDimension r (Spec.algebraMap K S)]
    (x : U → G) (T : I → Matrix C C (MvPolynomial U R))
    (u : E → C → MvPolynomial U R) (v : E → V → MvPolynomial U R)
    (D : Split I C V (MvPolynomial U R)) {d : ℕ} (hd : 0 < d)
    (hs : IsPrimary (fun i => (T i).map (eval₂Hom (algebraMap R G) x))
      (evalFamily (algebraMap R G) x u) (evalFamily (algebraMap R G) x v)
      (D.map (eval₂Hom (algebraMap R G) x)))
    [Module (G ⊗[K] S) (V → G)] [IsScalarTower G (G ⊗[K] S) (V → G)]
    (q : MvPolynomial I G →ₐ[G] G ⊗[K] S) (hq : Function.Surjective q) (p : S →ₐ[K] G)
    (ha : ∀ i z, (D.map (eval₂Hom (algebraMap R G) x)).centered i *ᵥ z =
      (q (X i) - algebraMap G (G ⊗[K] S) (relativeAugmentation p (q (X i)))) • z)
    [FiniteDimensional G (Jet (relativeAugmentation p) d)]
    (f : letI := depthQuotientModule (M := V → G) (relativeAugmentation p) d
         (J → Jet (relativeAugmentation p) d) →ₗ[Jet (relativeAugmentation p) d]
           depthQuotient (M := V → G) (relativeAugmentation p) d)
    (hf : Function.Injective f) :
    ∃ b : R, b ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)) ∧
      ∀ (F : Type) [Field F] [Algebra K F] (ψ : R →+* F), ψ b ≠ 0 →
        let F' := AlgebraicClosure F
        let ψ' := (algebraMap F F').comp ψ
        ∃ y : U → F',
          (∀ p : MvPolynomial U R, eval₂Hom (algebraMap R G) x p = 0 → eval₂Hom ψ' y p = 0) ∧
          IsPrimary (fun i => (T i).map (eval₂Hom ψ' y))
            (evalFamily ψ' y u) (evalFamily ψ' y v) (D.map (eval₂Hom ψ' y)) ∧
          ∀ [Module (F' ⊗[K] S) (C → F')] [IsScalarTower F' (F' ⊗[K] S) (C → F')]
            (q' : MvPolynomial I F' →ₐ[F'] F' ⊗[K] S), Function.Surjective q' →
            (∀ i z, (T i).map (eval₂Hom ψ' y) *ᵥ z = q' (X i) • z) →
            ∃ (p' : S →ₐ[K] F') (M : Module (F' ⊗[K] S) (V → F')),
              letI := M
              ∃ tower : IsScalarTower F' (F' ⊗[K] S) (V → F'),
              letI := tower
              (∀ i, relativeAugmentation p' (q' (X i)) = (D.map (eval₂Hom ψ' y)).atPoint i) ∧
              (∀ i z, (D.map (eval₂Hom ψ' y)).centered i *ᵥ z =
                (q' (X i) - algebraMap F' (F' ⊗[K] S) (relativeAugmentation p' (q' (X i)))) • z) ∧
              letI := depthQuotientModule (M := V → F') (relativeAugmentation p') d
              ∃ f' : (J → Jet (relativeAugmentation p') d) →ₗ[Jet (relativeAugmentation p') d]
                  depthQuotient (M := V → F') (relativeAugmentation p') d,
                Function.Injective f' := by
  obtain ⟨b,hb,hDense,H⟩ := primary_free_intrinsic_on_basicOpen (Q := Q)
    x T u v D d hs q hq (relativeAugmentation p) ha f hf
  refine ⟨b,hb,hDense,fun F _ _ ψ hb' => ?_⟩
  obtain ⟨y,hy,hP,hFree⟩ := H F ψ hb'
  refine ⟨y,hy,hP,?_⟩
  intro _ _ q' hq' hA
  obtain ⟨M,hTower,hC⟩ := hP.inherits_ambient_action _ _ _ _ q' hq' hA
  let _ := M
  let _ := hTower
  obtain ⟨p₀,hp₀⟩ := hP.marked_ambient_point _ _ _ _ q' hq' hC
  obtain ⟨p',rfl⟩ := exists_relativeAugmentation p₀
  have ha' (i : I) (z : V → AlgebraicClosure F) :
      (D.map (eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp ψ) y)).centered i *ᵥ z =
        (q' (X i) - algebraMap (AlgebraicClosure F) (AlgebraicClosure F ⊗[K] S)
          (relativeAugmentation p' (q' (X i)))) • z := by
    rw [hp₀]
    exact hC i z
  refine ⟨p',M,hTower,hp₀,ha',?_⟩
  let _ := smoothAffine_jet_finite_of_point (r := r) p p' hd
  exact hFree (AlgebraicClosure F ⊗[K] S) q' hq' (relativeAugmentation p') ha'
    (smoothAffine_jet_finrank_eq (r := r) p' p hd)

end HilbertQuarter.PrimaryCertificate
