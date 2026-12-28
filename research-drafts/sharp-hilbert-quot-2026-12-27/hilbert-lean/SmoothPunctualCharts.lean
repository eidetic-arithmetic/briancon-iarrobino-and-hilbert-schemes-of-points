import PunctualJetCharts
import MeshAffineBounds

open AlgebraicGeometry CategoryTheory HilbertQuarter.Overlap
open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

open PolyModule QuotFunctor

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
  Algebra.TensorProduct.rightAlgebra

section ChartTransport

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
    {m e n : ℕ} (L : MatrixChart.Frame m e) [Finite (Jets.Col L)]
    (F : B ≃ₐ[A] PolynomialJet A m n)
    (E : M ≃ₛₗ[(F.toRingEquiv : B →+* PolynomialJet A m n)] (Fin e → PolynomialJet A m n))

/-- The chosen polynomial words, pulled back to the actual jet module. -/
noncomputable def transportedFrame : ChartPoints.Space L A →ₗ[A] M :=
  (baseLinearEquiv F E).symm.toLinearMap.comp (reduceFreeLinear.comp (sectionMap L A))

/-- Quotient kernels on the actual module for which the transported frame is a basis. -/
def TransportedKernels :=
  { N : Submodule B M // Function.Bijective
      ((N.mkQ.restrictScalars A).comp (transportedFrame L F E)) }

/-- Transporting coordinates identifies the two charts of actual quotient kernels. -/
noncomputable def transportedKernelsEquiv :
    TransportedKernels L F E ≃ ReducedKernels L A n :=
  Equiv.subtypeEquiv (Submodule.orderIsoMapComap E).toEquiv (fun N => by
    let Q := quotientBaseLinearEquiv F E N
    have h : Q.toLinearMap.comp ((N.mkQ.restrictScalars A).comp (transportedFrame L F E)) =
        reducedBasisMap L (Submodule.orderIsoMapComap E N) := by
      ext x
      change Submodule.Quotient.mk (E ((baseLinearEquiv F E).symm
        (reduceFreeLinear ((sectionMap L A) x)))) = _
      have he : E ((baseLinearEquiv F E).symm (reduceFreeLinear ((sectionMap L A) x))) =
          reduceFreeLinear ((sectionMap L A) x) :=
        (baseLinearEquiv F E).apply_symm_apply _
      rw [he]
      rfl
    change _ ↔ Function.Bijective (reducedBasisMap L (Submodule.orderIsoMapComap E N))
    rw [← h]
    exact (Q.bijective.of_comp_iff' _).symm)

/-- The kernel chart and its identification, packaged together. -/
noncomputable def transportedChartData :
    Σ C : Type _, ReducedKernels L A n ≃ C :=
  ⟨TransportedKernels L F E, (transportedKernelsEquiv L F E).symm⟩

end ChartTransport

section Coordinates

open Monomial

variable (K : Type) [Field K] (X : Scheme.{0}) (z : X) (m e n : ℕ)
    (M : Type) [AddCommGroup M] [Module (X.presheaf.stalk z) M]
    [Algebra K (X.presheaf.stalk z)]

/-- Coordinates of a finite neighborhood together with its chosen bundle frame. -/
structure Coordinates where
  alg : StalkJet X z n ≃ₐ[K] PolynomialJet K m n
  basis : Module.Basis (Fin e) (StalkJet X z n)
    (StalkJet X z n ⊗[X.presheaf.stalk z] M)

namespace Coordinates

variable {K X z m e n M}
variable (D : Coordinates K X z m e n M) (A : Type) [CommRing A] [Algebra K A]

local notation "T" => StalkJet X z n
local notation "S" => (A ⊗[K] T)

/-- Jet coordinate isomorphism over an arbitrary affine test algebra. -/
noncomputable def baseAlg : S ≃ₐ[A] PolynomialJet A m n :=
  (Algebra.TensorProduct.congr (.refl : A ≃ₐ[A] A) D.alg).trans
    (polynomialJetBaseChange A (Var m) n)

/-- The actual restriction of the bundle, extended to an affine test algebra. -/
abbrev baseModule := S ⊗[T] (T ⊗[X.presheaf.stalk z] M)

/-- The same bundle generators over the test algebra. -/
noncomputable def baseEquiv : baseModule (K := K) (X := X) (z := z) (n := n) (M := M) A ≃ₛₗ[
    ((D.baseAlg A).toRingEquiv : S →+* PolynomialJet A m n)] (Fin e → PolynomialJet A m n) :=
  coordinatesEquiv (M := baseModule (K := K) (X := X) (z := z) (n := n) (M := M) A)
    (e := e) (D.baseAlg A) (D.basis.baseChange S)

/-- Punctual affine chart of quotients of the actual base-changed bundle. -/
noncomputable def chartData (L : MatrixChart.Frame m e) [Finite (Jets.Col L)] :
    Σ C : Type, ReducedKernels L A n ≃ C :=
  transportedChartData (A := A) (B := S)
    (M := baseModule (K := K) (X := X) (z := z) (n := n) (M := M) A)
    (m := m) (e := e) (n := n) L (D.baseAlg A) (D.baseEquiv A)

/-- The kernels in the chosen chart. -/
noncomputable abbrev chart (L : MatrixChart.Frame m e) [Finite (Jets.Col L)] :=
  (D.chartData A L).1

/-- Each affine patch represents the corresponding finite-neighborhood quotients. -/
noncomputable def chartEquiv (i : Index m e n) :
    (R i K true →ₐ[K] A) ≃ D.chart A i.L :=
  (represents_reduced i.L K i.h).trans (D.chartData A i.L).2

end Coordinates

private noncomputable def renameTrunc {m : ℕ} (n : ℕ) :
    (MvPolynomial (Fin (m + 1)) K ⧸ MvPolynomial.idealOfVars (Fin (m + 1)) K ^ n) ≃ₐ[K]
      PolynomialJet K m n := by
  letI := ChartRing.varType m
  let E := MvPolynomial.renameEquiv K
    (Fintype.equivFinOfCardEq (ChartRing.var_card m)).symm
  refine Ideal.quotientEquivAlg _ _ E ?_
  change _ = Ideal.map E.toRingHom _
  rw [Ideal.map_pow]
  congr 1
  unfold maximal MvPolynomial.idealOfVars
  rw [Ideal.map_span]
  congr 1
  have hx (i : Fin (m + 1)) : E (MvPolynomial.X i) =
      MvPolynomial.X ((Fintype.equivFinOfCardEq (ChartRing.var_card m)).symm i) := by simp [E]
  ext p
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨MvPolynomial.X (Fintype.equivFinOfCardEq (ChartRing.var_card m) j), ⟨_, rfl⟩,
      by
        change E (MvPolynomial.X _) = _
        rw [hx, Equiv.symm_apply_apply]⟩
  · rintro ⟨_, ⟨i,rfl⟩,rfl⟩
    exact ⟨_, (hx i).symm⟩

end Coordinates

section Smooth

variable {K : Type} [Field K] {X : Scheme.{0}}
local notation "SpecK" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

/-- A rational smooth point and a finite-flat bundle stalk supply the coordinates
for the punctual Quot atlas, simultaneously over every affine test algebra. -/
theorem smooth_coordinates {m e n : ℕ} (f : X ⟶ SpecK)
    [SmoothOfRelativeDimension (m + 1) f] (s : SpecK ⟶ X) (hs : s ≫ f = 𝟙 SpecK)
    (hn : 0 < n) (M : Type) [AddCommGroup M] [Module (X.presheaf.stalk (s o)) M]
    [Module.Finite (X.presheaf.stalk (s o)) M] [Module.Flat (X.presheaf.stalk (s o)) M]
    (he : Module.finrank (X.presheaf.stalk (s o)) M = e) :
    letI := (stalkScalars f (s o)).toAlgebra
    Nonempty (Coordinates K X (s o) m e n M) := by
  let : Algebra K (X.presheaf.stalk (s o)) := (stalkScalars f (s o)).toAlgebra
  obtain ⟨F⟩ := smooth_stalk_jet f (m+1) s hs hn
  obtain ⟨b⟩ := finite_flat_stalk_jet_basis (s o) n M
  exact ⟨⟨F.trans (renameTrunc K n), he ▸ b⟩⟩

/-- At a fixed rational smooth point, the actual glued punctual Quot atlas has the
sharp dimension bounds and each of its patches describes the indicated basis chart
of the actual finite-neighborhood bundle over every affine test algebra. -/
theorem smooth_punctual_atlas {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K))
      [SmoothOfRelativeDimension r f] (s : Spec (CommRingCat.of K) ⟶ X) (_hs : s ≫ f = 𝟙 _)
      (e n : ℕ), 0 < e → C * e ≤ n →
      ∀ (M : Type) [AddCommGroup M] [Module (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) M]
        [Module.Finite (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) M]
        [Module.Flat (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) M],
        Module.finrank (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) M = e →
        letI := (stalkScalars f (s (IsLocalRing.closedPoint K))).toAlgebra
        (∃ D : Coordinates K X (s (IsLocalRing.closedPoint K)) (r-1) e n M,
          ∀ (A : Type) [CommRing A] [Algebra K A] (i : Index (r-1) e n),
            Nonempty ((R i K true →ₐ[K] A) ≃ D.chart A i.L)) ∧
        (↑⌈(1-ε)*Mesh.affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤
          topologicalKrullDim (QuotScheme.scheme K true (r-1) e n) ∧
        topologicalKrullDim (QuotScheme.scheme K true (r-1) e n) ≤
          ↑⌊(1+ε)*Mesh.affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C, hC⟩ := QuotScheme.affine_dimension_bounds hr hε
  refine ⟨max C 1, ?_⟩
  intro K _ X f hf s hs e n he hn M _ _ _ _ hM
  let : Algebra K (X.presheaf.stalk (s (IsLocalRing.closedPoint K))) :=
    (stalkScalars f (s (IsLocalRing.closedPoint K))).toAlgebra
  let : SmoothOfRelativeDimension ((r-1)+1) f := by rwa [show r-1+1 = r by omega]
  have hn' : 0 < n := lt_of_lt_of_le he (by
    simpa using (Nat.mul_le_mul_right e (le_max_right C 1)).trans hn)
  obtain ⟨D⟩ := smooth_coordinates (m := r-1) f s hs hn' M hM
  exact ⟨⟨D, fun A _ _ i => ⟨D.chartEquiv A i⟩⟩,
    hC e n he ((Nat.mul_le_mul_right e (le_max_left C 1)).trans hn) K true⟩

end Smooth

end HilbertQuarter.SmoothJets
