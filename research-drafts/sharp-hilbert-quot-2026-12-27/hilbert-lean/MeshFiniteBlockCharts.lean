import MeshFiniteBlockPlanes
import MeshBlockGraphChart

/-! # Normalized charts from block relations with one reserved ray -/

noncomputable section
open scoped Classical BigOperators TensorProduct Cardinal
namespace HilbertQuarter.Mesh

open Algebra Box ChartRing ChartPoints MatrixChart Jets Monomial CoordinateChart Module MvPolynomial
attribute [local instance] varType

variable {K J B : Type} [Field K] [Fintype J] [DecidableEq J] [DecidableEq B]
  {m d : ℕ} (block : J → B) (exponent : J → Var m →₀ ℕ)
  (hd : ∀ j, (exponent j).degree = d) (p₀ : J) (i i' : Var m)
  (hi : i' ≠ i) (hd₀ : 0 < d) (h₀ : exponent p₀ = Finsupp.single i' d)

local notation "R₀" => MvPolynomial (Var m) K

set_option maxHeartbeats 300000 in
/-- Any half-layer graph on the part avoiding the reserved ray survives
in a normalized punctual chart of the extended block module. -/
theorem finiteBlock_generic_chart (k t a e n : ℕ)
    (hu : ∀ j l, block j = block l → exponent j = exponent l → j = l)
    (he : e = Fintype.card J)
    (ha : a ≤ finrank K
      ((RetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k).restrictScalars K))
    (hn : n = finrank K (ExtendedBlockRay (F := K) block exponent hd p₀ i i' hi hd₀ h₀
      (k+1) (k+d) t (by omega))-a) :
    let b := finrank K ((RetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k).restrictScalars K)
    ∃ (L : Frame m e) (hL : Valid L n),
      let _ := colType L hL
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : Cell L → F),
        Normal L n true (ops L x) (generators L x) ∧
        Parameters.count K x = ((a*(b-a) : ℕ) : Cardinal) ∧
        (∀ f : Space L F →ₗ[F] JetAlgebra F (Var m) (d+1),
          (∀ j z, f (ops L x j z) = (X j : MvPolynomial (Var m) F) • f z) → ¬ Function.Surjective f) ∧
        ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) := by
  subst e
  subst n
  let H : Type := (RetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k).restrictScalars K
  let M : Type := ExtendedBlockRay (F := K) block exponent hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t (by omega)
  let _ : Module.Finite K M := finiteExtendedBlock (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t
  let _ : Module.Finite K H := finiteRetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k
  let R := MvPolynomial (Var m) K
  let p := extendedBlockPresentation (F := K) block exponent hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t (by omega)
  let f : H →ₗ[K] M := retainedInclusion (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t
  have hp : Function.Surjective p :=
    extendedBlockPresentation_surjective (F := K) block exponent hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t (by omega)
  have hrel (b : B) : p (jetBlockRelation block exponent b) = 0 :=
    extendedBlockPresentation_relation (F := K) block exponent hd p₀ i i' hi hd₀ h₀
      (k+1) (k+d) t (by omega) b
  let cap := max (k+1+d) (1+(k+d+t))
  have hcap (z : R) (hz : z ∈ (idealOfVars (Var m) K)^cap) (x : M) : z • x = 0 :=
    extendedBlockRay_annihilated (F := K) block exponent hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t
      (by omega) z hz x
  have hf : Function.Injective f :=
    retainedInclusion_injective (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t
  have hzero (r : Var m) (z : H) : (X r : R) • f z = 0 := by
    change (X r : R) • retainedInclusion (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t z = 0
    rw [retainedInclusion_apply]
    exact retainedBlockTopInclusion_coord (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t r z
  have ha' : a ≤ finrank K H := ha
  exact blockGraphChart K (H := H) (M := M) block exponent hd hu p hp hrel cap hcap f hf hzero ha'

end HilbertQuarter.Mesh
