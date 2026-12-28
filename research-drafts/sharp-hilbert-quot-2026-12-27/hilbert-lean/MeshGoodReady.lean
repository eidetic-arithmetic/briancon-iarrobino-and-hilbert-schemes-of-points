import MeshGoodBudget
import MeshCentralPositive

/-! # Applying the joint budget to the ready positive-parent constructors -/

noncomputable section
namespace HilbertQuarter.Mesh.CentralReady
open scoped Classical BigOperators
open Box Branch Staircase MeshOptimize

variable {U : Type} [Fintype U] [DecidableEq U] {p q e n k j w : ℕ}
  {u : U ≃ Fin (p+(q+1)+1)} {S O : Finset (Idx U e n)} {pos : Fin e}

def numeratorCap (s : ℕ) (M ε : ℝ) : ℕ :=
  ⌈(denominator s : ℝ)*(M+ε)⌉₊

omit [DecidableEq U] in
/-- Price all positive labels constructed from the chosen central
parameters. The resulting plan is consumed directly by central_data. -/
theorem joint_positive_ready (T : CentralReady u S (height u O pos) k j w)
    {μ M ε η : ℝ} {s : ℕ} (hO : Down O) (hpos : T.layout.position = pos)
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hmean : ∀ l : T.PositiveParents μ, T.fit l.val =
      fun i => slope (fun x => (height u O pos x : ℝ)) (k*w) (T.layout.parentOrigin l.val) i)
    (hgrid : ∀ i, T.layout.root i+k^j*(k*w) ≤ n)
    (hdiv : denominator s ∣ k*w)
    (hp : q+1 ≤ p) (hq : p ≤ q+2)
    (P : ∀ l : T.PositiveParents μ, T.PositiveData l.val s M ε η)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hwidth : ∀ l : T.PositiveParents μ, ∀ i,
      ((k*w : ℕ) : ℝ) ≤ δ*((T.layout.parentOrigin l.val i : ℝ)+1))
    (hVolume : ((1+δ)/(1-ε))*(size O pos : ℝ) ≤
      R^(p+(q+1)+1)/(↑(p+(q+1)+1).factorial : ℝ)) :
    ∃ positiveData : ∀ l : T.PositiveParents μ, T.cells.LabelData (l.val,none),
      let d := denominator s
      let N := numeratorCap s M ε
      let C := (Fintype.card (Core (p+(q+1)) (fun _ : T.PositiveParents μ => k*w) d) : ℝ)
      let H := simplexArea (p+(q+1)) R
      let F := (positiveFee d N : ℝ)
      let ρ := (1+η)^(p+(q+1))-1
      let spill := Real.sqrt ((d : ℝ)*N*(ρ*C)^2+2*F*(ρ*C))
      (d : ℝ)*C ≤ H ∧
      T.positivePlanMass positiveData ≤ Real.sqrt (2*(H^2/4+((d : ℝ)*N+F)*C))+spill ∧
        ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1/2 → (d : ℝ)*C ≤ (1-ζ)*H →
          (d : ℝ)*N*C ≤ (ζ^2/(4*(↑(p+(q+1)+1) : ℝ)))*H^2/4 →
          T.positivePlanMass positiveData <
            Real.sqrt (2*((1-ζ^2/(4*(↑(p+(q+1)+1) : ℝ)))^2*H^2/4+F*C))+spill := by
  let d := denominator s
  let N := numeratorCap s M ε
  have hd : 0 < d := by unfold d denominator; positivity
  have hL : (0 : ℝ) < (k*w : ℕ) := by exact_mod_cast Nat.mul_pos T.layout.posChildren T.layout.posWidth
  have hN : (d : ℝ)*(M+ε) ≤ N := Nat.le_ceil _
  have hdN : d ≤ N := by
    have h : (d : ℝ) ≤ (N : ℝ) := (le_mul_of_one_le_right
      (Nat.cast_nonneg (α := ℝ) d) (by linarith)).trans hN
    exact_mod_cast h
  refine T.joint_positive μ O hO (by rw [hpos]) hmean hgrid hd hdN hdiv
    (fun l => (P l).extension) (fun l => (P l).a) (fun l => (P l).b) hp hq
    (fun l => (P l).den) (fun l => (P l).nums)
    (fun l => ⟨Nat.cast_le.mp ((P l).upper.1.trans hN),Nat.cast_le.mp ((P l).upper.2.trans hN)⟩)
    hδ hε hε₁ hR hwidth (fun l => (P l).leftPrice) (fun l => (P l).rightPrice)
    (fun l => (div_le_iff₀ hL).mpr (P l).spill) ?_ ?_
  · rwa [hpos]
  · intro l side
    exact (P l).emission side

end HilbertQuarter.Mesh.CentralReady
