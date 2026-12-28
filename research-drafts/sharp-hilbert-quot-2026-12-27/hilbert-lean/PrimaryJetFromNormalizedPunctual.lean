import PrimaryJetQuotientTransport
import SmoothPrimaryInjection

/-! # Transport from a normalized punctual chart to an actual primary quotient -/

noncomputable section
open scoped Classical

namespace HilbertQuarter.PrimaryCertificate
open SmoothJets ChartRing MatrixChart Monomial Jets PolyModule

variable {F R E : Type} [Field F] [CommRing R] [Algebra F R] [Field E] [Algebra E F]
    {m e v d : ℕ} {L : Frame m e} [Finite (Col L)] (hL : Valid L v)
    (a : Ring E L v true →ₐ[E] F) (x : R →ₐ[F] F)
    (c : PolynomialJet F m v ≃ₐ[F] Jet x v) (hv : 0 < v)
    (N : Submodule (Jet x v) (Fin e → Jet x v))

/-- The free jet from normalized punctual coordinates lies in the intrinsic
ideal-power quotient of the actual primary factor. -/
theorem exists_intrinsicJet_of_normalizedPunctual {A : Type}
    (hN : coordinateSupportKernel c hL a = N) (hd : d ≤ v)
    (f : letI := primaryJetModule hL a x c hv hd
      (A → Jet x d) →ₗ[Jet x d] primaryJet hL a x c hv d)
    (hf : Function.Injective f) :
    let M := (Fin e → Jet x v) ⧸ N
    letI := restrictJetModule (v := v) x M
    letI := restrictJetModule_baseTower (v := v) x M
    letI := depthQuotientModule (M := M) x d
    ∃ f' : (A → Jet x d) →ₗ[Jet x d] depthQuotient (M := M) x d, Function.Injective f' := by
  let M := (Fin e → Jet x v) ⧸ N
  let M₀ := primaryModule hL a x c
  let _ := restrictJetModule (v := v) x M
  let _ := restrictJetModule_tower (v := v) x M
  let _ := restrictJetModule_baseTower (v := v) x M
  let _ := restrictJetModule (v := v) x M₀
  let _ := restrictJetModule_tower (v := v) x M₀
  let _ := restrictJetModule_baseTower (v := v) x M₀
  let _ := primaryJetModule hL a x c hv hd
  let _ := depthQuotientModule (M := M₀) x d
  let _ := depthQuotientModule (M := M) x d
  let U : M₀ ≃ₗ[Jet x v] M := Submodule.quotEquivOfEq _ _ hN
  let U₀ := depthQuotientEquiv x d (U.restrictScalars R)
  let U₁ := depthQuotientEquiv_larger (M := M₀) x hv d (by
    intro b w
    change primaryJetAction hL a x c hv hd (Ideal.Quotient.mk _ b) w = _
    rw [← depthMap_mk x hd b,primaryJetAction_depthMap]
    rfl)
  exact ⟨U₀.toLinearMap.comp (U₁.symm.toLinearMap.comp f),
    U₀.injective.comp (U₁.symm.injective.comp hf)⟩

end HilbertQuarter.PrimaryCertificate
