import SmoothPrimaryJet

/-! # Finite polynomial coordinates for a primary jet -/
noncomputable section
namespace HilbertQuarter.PrimaryCertificate
open SmoothJets PolyModule

variable {F R S U V : Type} [Field F] [CommRing R] [Algebra F R]
    [CommRing S] [Algebra F S]

/-- A map from a polynomial algebra to a presented ring can be read by
polynomial representatives of its generator images. -/
theorem lift_polynomial_coordinates
    (f : MvPolynomial U F →ₐ[F] S) (hf : Function.Surjective f)
    (c : MvPolynomial V F →ₐ[F] S) :
    ∃ b : V → MvPolynomial U F, f.comp (MvPolynomial.aeval b) = c := by
  choose b hb using fun i => hf (c (MvPolynomial.X i))
  exact ⟨b,MvPolynomial.algHom_ext (fun i => by
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact hb i)⟩

/-- Coordinates on the actual finite jet are polynomials in ambient
generators. Any surjective ambient presentation can be used. -/
theorem lift_primary_jet_coordinates {m v : ℕ}
    (x : R →ₐ[F] F) (E : PolynomialJet F m v ≃ₐ[F] Jet x v)
    (f : MvPolynomial U F →ₐ[F] R) (hf : Function.Surjective f) :
    ∃ b : Monomial.Var m → MvPolynomial U F,
      ((Ideal.Quotient.mkₐ F (RingHom.ker x.toRingHom ^ v)).comp f).comp (MvPolynomial.aeval b) =
        jetCoordinates x E := by
  apply lift_polynomial_coordinates
  exact Ideal.Quotient.mk_surjective.comp hf

open ChartRing ChartPoints MatrixChart Jets Monomial

/-- These polynomial representatives act on the original primary module
by precisely the chart coordinate operators. -/
theorem lift_primary_jet_action {E₀ : Type} [Field E₀] [Algebra E₀ F]
    {m e v : ℕ} {L : Frame m e} [Finite (Col L)] (hL : Valid L v)
    (a : Ring E₀ L v true →ₐ[E₀] F) (x : R →ₐ[F] F)
    (E : PolynomialJet F m v ≃ₐ[F] Jet x v)
    (f : MvPolynomial U F →ₐ[F] R) (hf : Function.Surjective f) :
    ∃ b : Var m → MvPolynomial U F, ∀ (p : Pol F m) (u : Space L F),
      coordinatePrimaryEquiv hL a x E
        (PolyModule.rep (ops L (record hL a).val) (record hL a).property.1 p u) =
          Ideal.Quotient.mk (RingHom.ker x.toRingHom ^ v) (f (MvPolynomial.aeval b p)) •
            coordinatePrimaryEquiv hL a x E u := by
  obtain ⟨b,hb⟩ := lift_primary_jet_coordinates x E f hf
  refine ⟨b,fun p u => ?_⟩
  rw [coordinatePrimaryEquiv_action]
  exact congrArg (fun z : Jet x v => z • coordinatePrimaryEquiv hL a x E u)
    (AlgHom.congr_fun hb p).symm
end HilbertQuarter.PrimaryCertificate
