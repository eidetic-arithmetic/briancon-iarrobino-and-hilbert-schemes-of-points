import SmoothPresentedGenericRigidity
import PresentedQuotientSupportPrimaryOpen
import PrimaryJetFromNormalizedPunctual

/-! # Uniform dense-open rigidity on actual integral smooth Quot charts -/

noncomputable section
open AlgebraicGeometry
open scoped Classical TensorProduct BigOperators

namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule SmoothJets Mesh
open PrimaryCertificate

attribute [local instance] varType

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Near-leading integral families in a normalized chart of a presented
smooth affine Quot scheme have a dense open with a fixed dominant
primary length, free jet rank and intrinsic depth. The thresholds are
uniform over the field, presentation, family, length and bundle rank. -/
theorem smooth_presented_uniform_primary_family {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧
      ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K R : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
        (a : ℕ) (J : Ideal (Pol K a))
        [SmoothOfRelativeDimension (m+1) (Spec.algebraMap K (Pol K a ⧸ J))]
        (i : Index a e n) (z : PresentedChart i J →ₐ[K] R), Function.Surjective z →
        (⌈(1-ζ)*rankDimension m e n⌉₊ : WithBot ℕ∞) ≤ ringKrullDim R →
        let d := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
        ∃ (v : ℕ) (A : Finset (Fin e)), d ≤ v ∧
          (1-ε)*(n : ℝ) < v ∧ (1-ε)*(e : ℝ) ≤ (A.card : ℝ) ∧
          GeometricPresentedPrimaryOpen i J z v d A := by
  obtain ⟨ζ,hζ,H,hH,hGeneric⟩ := smooth_affine_generic_primary_rigidity hm hε hε'
  refine ⟨ζ,hζ,max H (2^(m+1)),hH.trans_le (le_max_left _ _),?_⟩
  intro e n he hn K R _ _ _ _ a J _ i z hz hdim
  let D := presentedConditions (e := e) (n := n) J
  let S := Pol K a ⧸ J
  let G := AlgebraicClosure (FractionRing R)
  have hn' : H*e ≤ n := (Nat.mul_le_mul_right e (le_max_left _ _)).trans hn
  let z' : letI := D.cutPresentation.chartAlgebra i
      D.cutPresentation.ring i →ₐ[K] R :=
    letI := D.cutPresentation.chartAlgebra i
    ⟨z.toRingHom,fun a => z.commutes a⟩
  have hz' : Function.Surjective z' := hz
  obtain ⟨B,t,ht,hs,A,hA,f,hf⟩ := hGeneric e n he hn' K S R
    D.cutScheme D.cutBase (presentedRepresents J) D.cutPresentation i z' hz' hdim
  let d := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
  have hR₂ : (2 : ℝ) ≤ baseRadius m ((n : ℝ)/e) := by
    apply baseRadius_ge (by positivity)
    apply (le_div_iff₀ (by exact_mod_cast he : (0 : ℝ) < (e : ℝ))).mpr
    exact_mod_cast (Nat.mul_le_mul_right e (le_max_right H (2^(m+1)))).trans hn
  have hd : 0 < d := by
    apply Nat.le_floor
    change (1 : ℝ) ≤ (1-ε)*baseRadius m ((n : ℝ)/e)
    exact (show (1 : ℝ) ≤ (1-ε)*2 by linarith).trans (mul_le_mul_of_nonneg_left hR₂ (by linarith))
  have hle : B.v t ≤ n := calc
    B.v t ≤ ∑ j, B.v j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    _ = n := B.lengths
  have hAcR := (mul_pos (by linarith : 0 < 1-ε)
    (by exact_mod_cast he : (0 : ℝ) < (e : ℝ))).trans_le hA
  have hAc : 0 < A.card := by exact_mod_cast hAcR
  let _ : Nonempty A := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hAc
    exact ⟨⟨j,hj⟩⟩
  let _ := colType (B.L t) (B.valid t)
  let x := relativeAugmentation (B.x t)
  let hv := B.positive t
  obtain ⟨f',hf'⟩ := exists_intrinsicJet_of_normalizedPunctual
    (B.valid t) (B.a t) x (B.coordinate t) hv (B.N t) (B.kernel t) hs f hf
  let _ : Module.Finite G ((Fin e → Jet x (B.v t)) ⧸ B.N t) :=
    (B.localLength t).1
  let F₀ := Box.jetAlgebraCoeffs (F := G) (U := Var m) (n := d) (d := d) le_rfl
  let _ : Module.Finite G (PolynomialJet G m d) := Module.Finite.equiv F₀.symm
  let _ : Module.Finite G (Jet x d) :=
    Module.Finite.equiv (depthCoordinates x (B.coordinate t) hv hs).toLinearEquiv
  exact ⟨B.v t,A,hs,ht,hA,presented_primary_family_of_actual_support (r := m+1)
    i J z B.x B.v B.N B.distinct B.reconstruct t hv hle (B.localLength t).2 hd f' hf'⟩

end HilbertQuarter.QuotScheme
