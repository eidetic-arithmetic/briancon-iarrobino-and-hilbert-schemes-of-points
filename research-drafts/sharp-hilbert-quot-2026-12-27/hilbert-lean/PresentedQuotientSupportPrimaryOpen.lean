import PresentedQuotientPrimaryOpen
import PrimaryJetCRTIntertwining

/-! # Dense-open rigidity from the actual geometric generic support -/

noncomputable section
open AlgebraicGeometry Matrix MvPolynomial
open scoped Classical TensorProduct

namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints Jets Monomial Overlap PolyModule SmoothJets PrimaryCertificate

attribute [local instance] varType

variable {K R P A : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Fintype P] [Fintype A] [Nonempty A] {m e n : ℕ} (i : Index m e n)
    (J : Ideal (Pol K m)) (z : PresentedChart i J →ₐ[K] R)

local notation "Frac" => FractionRing R
local notation "Closed" => AlgebraicClosure (FractionRing R)
local notation "S" => Pol K m ⧸ J
local notation "g" => AlgHom.comp (IsScalarTower.toAlgHom K R Closed) z

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A free intrinsic jet in an actual geometric generic primary factor
spreads with its rank, depth, and primary length to a dense chart open. -/
theorem presented_primary_family_of_actual_support {r : ℕ}
    [SmoothOfRelativeDimension r (Spec.algebraMap K S)]
    (x : P → S →ₐ[K] Closed) (len : P → ℕ)
    (N : ∀ t, Submodule (Jet (relativeAugmentation (x t)) (len t))
      (Fin e → Jet (relativeAugmentation (x t)) (len t)))
    (hx : Function.Injective x)
    (hW : glueSupport (localIdeal (relativeAugmentation ∘ x) len) N = actualTensorKernel i J g)
    (t : P) (ht : 0 < len t) (hlen : len t ≤ n)
    [Module.Finite Closed ((Fin e → Jet (relativeAugmentation (x t)) (len t)) ⧸ N t)]
    (hV : Module.finrank Closed ((Fin e → Jet (relativeAugmentation (x t)) (len t)) ⧸ N t) = len t)
    {d : ℕ} (hd : 0 < d) [FiniteDimensional Closed (Jet (relativeAugmentation (x t)) d)]
    (f :
      let M := (Fin e → Jet (relativeAugmentation (x t)) (len t)) ⧸ N t
      letI := restrictJetModule (v := len t) (relativeAugmentation (x t)) M
      letI := restrictJetModule_baseTower (v := len t) (relativeAugmentation (x t)) M
      letI := depthQuotientModule (M := M) (relativeAugmentation (x t)) d
      (A → Jet (relativeAugmentation (x t)) d) →ₗ[Jet (relativeAugmentation (x t)) d]
        depthQuotient (M := M) (relativeAugmentation (x t)) d)
    (hf : Function.Injective f) :
    GeometricPresentedPrimaryOpen i J z (len t) d A := by
  let M := (Fin e → Jet (relativeAugmentation (x t)) (len t)) ⧸ N t
  let B : (Fin (len t) → Closed) ≃ₗ[Closed] M :=
    ((Module.finBasis Closed M).reindex (finCongr hV)).equivFun.symm
  have haug := relativeAugmentation_injective.comp hx
  obtain ⟨U,hU⟩ := exists_presentedTensorChartEquiv i J g
  obtain ⟨E,hE⟩ := exists_crt_quotient_intertwining (relativeAugmentation ∘ x) len N
    haug (actualTensorKernel i J g) hW (presentedTensorAction i J g) U hU
  have hle : len t ≤ Fintype.card (Col i.L) := by simpa only [col_card _ i.h] using hlen
  obtain ⟨D,u,hD,_,hC⟩ := exists_crt_primary_certificate (relativeAugmentation ∘ x) len N
    haug (polynomialToTensor (F := Closed) J) (polynomialToTensor_surjective (F := Closed) J)
    t hle E B (presentedCoordinateMatrix i J g) (presentedGenerators i J g) (by
      intro j w k
      have h := hE (polynomialToTensor (F := Closed) J (X j)) w k
      rw [presentedTensorAction_polynomial,← presentedCoordinateMatrix_mulVec] at h
      exact h)
  exact presented_primary_family_of_generic_certificate (Q := Frac) (G := Closed) (r := r)
    i J z x len N t ht D B u hD hC hd f hf

end HilbertQuarter.QuotScheme
