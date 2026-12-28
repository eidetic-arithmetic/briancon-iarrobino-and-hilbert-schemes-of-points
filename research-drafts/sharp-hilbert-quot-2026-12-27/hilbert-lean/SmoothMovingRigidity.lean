import SmoothAffinePrincipalDescent
import SmoothPointParameters
import SmoothSupportNear
import MeshMovingRigidity

/-! # Dominant-support rigidity for actual smooth affine Quot points -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical BigOperators Cardinal TensorProduct

namespace HilbertQuarter.SmoothJets
open FieldPointDimension AffineTest Mesh MeshSupport PolyModule
open ChartRing ChartPoints MatrixChart Jets Monomial Parameters Box
attribute [local instance] varType

variable {K S G : Type} [Field K] [CommRing S] [Algebra K S]
  [Field G] [Algebra K G] {Y : Scheme.{0}} {q : Y ⟶ affine K} {m e n : ℕ}
  {p : Points q G} {W : Submodule (G ⊗[K] S) (Fin e → G ⊗[K] S)}

namespace AffineSupportRecords

variable (B : AffineSupportRecords (m := m) (n := n) p W)

def entries (i : Fin B.l) : Cell (B.L i) → G :=
  letI := colType (B.L i) (B.valid i)
  (ChartPoints.points B.E G (B.L i) (B.valid i) true (B.a i)).val

theorem normal (i : Fin B.l) :
    letI := colType (B.L i) (B.valid i)
    Normal (B.L i) (B.v i) true (ops (B.L i) (B.entries i)) (generators (B.L i) (B.entries i)) := by
  let := colType (B.L i) (B.valid i)
  exact (ChartPoints.points B.E G (B.L i) (B.valid i) true (B.a i)).property

def localCount (i : Fin B.l) : ℕ := (count B.E (B.entries i)).toNat

theorem count_eq (i : Fin B.l) : count B.E (B.entries i) = (B.localCount i : Cardinal) := by
  let := colType (B.L i) (B.valid i)
  exact (Cardinal.cast_toNat_of_lt_aleph0 (Parameters.finite B.E (B.entries i))).symm

theorem localCount_le (D : ℕ → ℕ)
    (hD : ∀ v, topologicalKrullDim (QuotScheme.scheme B.E true m e v) ≤ ↑(D v))
    (i : Fin B.l) : B.localCount i ≤ D (B.v i) := by
  let := colType (B.L i) (B.valid i)
  have h := (QuotScheme.upper_iff B.E true m e (B.v i) (D (B.v i))).1 (hD (B.v i))
    (B.L i) (B.valid i) G (B.entries i) (B.normal i)
  rw [B.count_eq] at h
  exact Nat.cast_le.mp h

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1200000 in
theorem cost (P : AffinePresentation q) (j : P.I)
    (g : letI := P.chartAlgebra j; P.ring j →ₐ[K] G) (hp : P.realize j g = p) :
    letI := P.chartAlgebra j
    Algebra.trdeg K g.range ≤ (((m+1)*B.l + ∑ i, B.localCount i : ℕ) : Cardinal) := by
  let := P.chartAlgebra j
  let c (i : (a : Fin B.l) × Cell (B.L a)) := B.entries i.1 i.2
  let C := generated B.E c
  obtain ⟨u,hu⟩ := B.descends C (fun i t => Parameters.mem B.E c ⟨i,t⟩)
  refine (P.realize_trdeg_le_of_descent j g (C.restrictScalars K).val u (hu.trans hp.symm)).trans ?_
  rw [← trdeg_add_eq K B.E (A := C.restrictScalars K)]
  rw [Nat.cast_add,Nat.cast_sum]
  apply add_le_add B.overhead
  change Algebra.trdeg B.E C ≤ _
  rw [← field_count B.E c]
  refine (count_family (K := B.E) B.entries).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (B.count_eq i).le

end AffineSupportRecords

/-- An almost leading parameter field forces a large primary quotient
with free jets in the actual support coordinates. -/
theorem smooth_affine_point_rigidity {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧
      ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K S G : Type) [Field K] [CommRing S] [Algebra K S]
        [Field G] [IsAlgClosed G] [Algebra K G]
        [SmoothOfRelativeDimension (m+1) (Spec.algebraMap K S)]
        (Y : Scheme.{0}) (q : Y ⟶ affine K) (D : RepresentsAffineKernels (S := S) q e n)
        (P : AffinePresentation q) (j : P.I)
        (g : letI := P.chartAlgebra j; P.ring j →ₐ[K] G),
        (letI := P.chartAlgebra j
         (1-ζ)*rankDimension m e n ≤ ((Algebra.trdeg K g.range).toNat : ℝ)) →
        ∃ (B : AffineSupportRecords (m := m) (n := n) (P.realize j g)
              (D.point G (P.realize j g)).val) (i : Fin B.l),
          (1-ε)*(n:ℝ) < B.v i ∧
          letI := colType (B.L i) (B.valid i)
          letI : NeZero (B.v i) := ⟨(B.positive i).ne'⟩
          let s := ⌊(1-ε)*baseRadius m ((n:ℝ)/e)⌋₊
          ∃ (hs : s ≤ B.v i) (J : Finset (Fin e)),
            (1-ε)*(e:ℝ) ≤ (J.card:ℝ) ∧
            Function.Injective (chartPositionJetAlgebraMap (B.L i) (B.normal i) (B.valid i) J hs) := by
  have hε₀ : 0 < ε/4 := by positivity
  have hε₁ : ε/4 ≤ 1/2 := by linarith
  obtain ⟨a,ha,A,hA⟩ := uniform_punctual_rigidity_up_to hm (strict_scalar_mesh hm) hε₀ hε₁
  obtain ⟨ζ,hζ,C,hC,hBudget⟩ := uniform_support_budget hm hε₀ ha
  let H := max C (2*A)
  refine ⟨ζ,hζ,H,hC.trans_le (le_max_left _ _),?_⟩
  intro e n he hn K S G _ _ _ _ _ _ _ Y q D P j g hnear
  let := P.chartAlgebra j
  obtain ⟨B⟩ := smooth_affine_support_records q (m := m) D G (P.realize j g)
  have hCn : C*e ≤ n := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hn
  obtain ⟨D',hD',hLocal⟩ := hBudget e n he hCn B.E
  have hcap := Cardinal.toNat_le_toNat (B.cost P j g rfl) Cardinal.natCast_lt_aleph0
  rw [Cardinal.toNat_natCast] at hcap
  have hnear' := hnear.trans (Nat.cast_le.mpr hcap)
  obtain ⟨i,hi,hhalf,hcount⟩ :=
    hLocal B.v B.localCount B.positive B.lengths (B.localCount_le D' hD') hnear'
  have hAn : 2*A*e ≤ n := (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hn
  have hAv : A*e ≤ B.v i := by rw [Nat.mul_assoc] at hAn; omega
  let s := ⌊(1-ε)*baseRadius m ((n:ℝ)/e)⌋₊
  have hs : s ≤ ⌊(1-ε/4)*baseRadius m ((B.v i:ℝ)/e)⌋₊ :=
    dominant_depth hε.le hε' hi.le
  let := colType (B.L i) (B.valid i)
  let : NeZero (B.v i) := ⟨(B.positive i).ne'⟩
  obtain ⟨hsv,J,hJ,hI,_⟩ := hA e (B.v i) he hAv (B.positive i) B.E G
    (B.L i) (B.valid i) (B.entries i) (B.normal i) hcount s hs
  have hmon : 1-ε ≤ 1-ε/4 := by linarith
  refine ⟨B,i,(mul_le_mul_of_nonneg_right hmon (Nat.cast_nonneg _)).trans_lt hi,hsv,J,
    (mul_le_mul_of_nonneg_right hmon (Nat.cast_nonneg _)).trans hJ,?_⟩
  exact chartPositionJetAlgebraMap_injective (B.L i) (B.normal i) (B.valid i) J hsv hI
end HilbertQuarter.SmoothJets
