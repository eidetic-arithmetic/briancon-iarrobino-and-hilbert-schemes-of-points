import PrimaryJetFiber
import PrimaryJetWordSpread

/-! # From a geometric generic free jet to intrinsic jets on a dense open -/

noncomputable section
open scoped Classical

namespace HilbertQuarter.PrimaryCertificate
open Matrix MvPolynomial AlgebraicSpread BasicOpenColumns SmoothJets

variable {R Q G U I C V E J : Type} [CommRing R] [IsDomain R] [qField : Field Q] [rqAlg : Algebra R Q]
    [rqFrac : IsFractionRing R Q] [Field G] [qgAlg : Algebra Q G] [Algebra R G]
    [rqg : IsScalarTower R Q G] [qg : Algebra.IsAlgebraic Q G]
    [Finite U] [Fintype I] [Fintype C] [Fintype V] [Fintype J] [Nonempty J]

include qField rqAlg rqFrac qgAlg rqg qg in
/-- A free intrinsic jet on a geometric generic primary block spreads to
one dense open. On a specialized block the conclusion uses its own
intrinsic depth filtration and truncated ring action. It suffices that
the actual presentation has the same jet dimension and realizes the
specialized centered action. -/
theorem primary_free_intrinsic_on_basicOpen
    (x : U → G) (T : I → Matrix C C (MvPolynomial U R))
    (u : E → C → MvPolynomial U R) (v : E → V → MvPolynomial U R)
    (D : Split I C V (MvPolynomial U R)) (d : ℕ)
    (hs : IsPrimary (fun i => (T i).map (eval₂Hom (algebraMap R G) x))
      (evalFamily (algebraMap R G) x u) (evalFamily (algebraMap R G) x v)
      (D.map (eval₂Hom (algebraMap R G) x)))
    {S : Type} [CommRing S] [Algebra G S] [Module S (V → G)] [IsScalarTower G S (V → G)]
    (q : MvPolynomial I G →ₐ[G] S) (hq : Function.Surjective q) (p : S →ₐ[G] G)
    (ha : ∀ i z, (D.map (eval₂Hom (algebraMap R G) x)).centered i *ᵥ z =
      (q (X i) - algebraMap G S (p (q (X i)))) • z)
    [FiniteDimensional G (Jet p d)]
    (f : letI := depthQuotientModule (M := V → G) p d
         (J → Jet p d) →ₗ[Jet p d] depthQuotient (M := V → G) p d)
    (hf : Function.Injective f) :
    ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F), ψ r ≠ 0 →
        let F' := AlgebraicClosure F
        let ψ' := (algebraMap F F').comp ψ
        ∃ y : U → F',
          (∀ p : MvPolynomial U R, eval₂Hom (algebraMap R G) x p = 0 → eval₂Hom ψ' y p = 0) ∧
          IsPrimary (fun i => (T i).map (eval₂Hom ψ' y))
            (evalFamily ψ' y u) (evalFamily ψ' y v) (D.map (eval₂Hom ψ' y)) ∧
          ∀ (S' : Type) [CommRing S'] [Algebra F' S']
            [Module S' (V → F')] [IsScalarTower F' S' (V → F')]
            (q' : MvPolynomial I F' →ₐ[F'] S'), Function.Surjective q' →
            ∀ (p' : S' →ₐ[F'] F'),
            (∀ i z, (D.map (eval₂Hom ψ' y)).centered i *ᵥ z =
              (q' (X i) - algebraMap F' S' (p' (q' (X i)))) • z) →
            ∀ [FiniteDimensional F' (Jet p' d)],
            Module.finrank F' (Jet p' d) = Module.finrank G (Jet p d) →
            letI := depthQuotientModule (M := V → F') p' d
            ∃ f' : (J → Jet p' d) →ₗ[Jet p' d] depthQuotient (M := V → F') p' d,
              Function.Injective f' := by
  obtain ⟨w,g,hg⟩ := retained_columns_of_free _ q hq p ha d f hf
  obtain ⟨r,hr,hd,H⟩ := primary_words_with_generators_on_basicOpen (Q := Q) x T u v D d w g hs hg
  refine ⟨r,hr,hd,fun F _ ψ hr' => ?_⟩
  obtain ⟨y,z,hy,hS,hI⟩ := H F ψ hr'
  refine ⟨y,hy,hS,?_⟩
  intro S' _ _ _ _ q' hq' p' ha' _ hdim
  exact free_intrinsic_of_retained_columns _ q' hq' p' ha' d w z (by simpa using hdim.symm) hI

end HilbertQuarter.PrimaryCertificate
