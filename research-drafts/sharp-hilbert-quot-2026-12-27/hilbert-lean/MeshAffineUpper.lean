import MeshCentralSharp

/-!
# The sharp uniform upper bound for the affine Quot schemes
-/
noncomputable section
namespace HilbertQuarter.QuotScheme

/-- Punctual and unrestricted affine Quot satisfy the same leading upper
bound. The length-to-rank cutoff is independent of the field and rank. -/
theorem affine_upper {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (p : Bool),
        topologicalKrullDim (scheme K p m e n) ≤
          ↑⌊(1+ε)*Mesh.rankDimension m e n⌋₊ :=
  Mesh.uniform_upper hm (Mesh.scalar_mesh hm) hε

end HilbertQuarter.QuotScheme
