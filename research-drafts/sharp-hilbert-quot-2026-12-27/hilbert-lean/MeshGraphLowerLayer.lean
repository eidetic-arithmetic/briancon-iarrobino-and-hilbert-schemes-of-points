import MeshGraphBaseChange

/-! # Specialization of a graph chart to a lower layer -/

noncomputable section
open scoped Classical TensorProduct Cardinal
namespace HilbertQuarter.Mesh
open ChartPoints CoordinateChart ChartRing MatrixChart Jets Module Matrix Monomial
attribute [local instance] varType

/-- A map annihilating the two families of graph vectors annihilates
every relation between their graphs. -/
theorem graphRelationSubmodule_le_ker
    {F M N A J : Type} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [Fintype A] [Fintype J]
    (s : M →ₗ[F] N) (u : A → M) (v : J → M) (c : A × J → F)
    (hu : ∀ a, s (u a) = 0) (hv : ∀ j, s (v j) = 0) :
    GraphRelationSubmodule u v c ≤ LinearMap.ker s := by
  rintro _ ⟨a, rfl⟩
  rw [LinearMap.mem_ker]
  change s (Fintype.linearCombination F u a -
    Fintype.linearCombination F v ((Matrix.of fun j a => c (a,j)) *ᵥ a)) = 0
  simp [Fintype.linearCombination_apply, map_sum, hu, hv]

variable {K M A J : Type} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [Fintype A] [Fintype J] {m e : ℕ}
  (T : Var m → Module.End K M) (g : Fin e → M)

local notation "F" => GraphField K A J

/-- A normalized generic graph quotient admits any equivariant lower-layer
quotient of the scalar extension whose map kills the graph vectors. The
normalized comparison still has exactly the graph relations as its kernel. -/
theorem generic_graph_chart_with_lower_layer
    (hc : ∀ i j, Commute (T i) (T j)) (hg : Generates T g) (he : Ends T g)
    (u : A → M) (v : J → M) (hlin : LinearIndependent K (Sum.elim u v))
    (hu : ∀ i a, T i (u a) = 0) (hv : ∀ i j, T i (v j) = 0)
    (U : A → WordCombination K m e) (V : J → WordCombination K m e)
    (hU : ∀ a, wordRead T g (U a) = u a) (hV : ∀ j, wordRead T g (V j) = v j)
    {N : Type} [AddCommGroup N] [Module F N]
    (S : Var m → Module.End F N) (b : (F ⊗[K] M) →ₗ[F] N)
    (hs : Function.Surjective b)
    (hS : ∀ i y, b ((T i).baseChange F y) = S i (b y))
    (hbu : ∀ a, b ((1 : F) ⊗ₜ[K] u a) = 0)
    (hbv : ∀ j, b ((1 : F) ⊗ₜ[K] v j) = 0) :
    let n := finrank K M - Fintype.card A
    ∃ (L : Frame m e) (hL : Valid L n),
      let _ := colType L hL
      ∃ (x : Cell L → F) (R : (F ⊗[K] M) →ₗ[F] Space L F)
        (Q : Space L F →ₗ[F] N),
        Normal L n true (ops L x) (generators L x) ∧ Function.Surjective R ∧
        LinearMap.ker R = GraphRelationSubmodule (fun a => (1 : F) ⊗ₜ[K] u a)
          (fun j => (1 : F) ⊗ₜ[K] v j) (graphParameters K A J) ∧
        (∀ i y, R ((T i).baseChange F y) = ops L x i (R y)) ∧
        (∀ j, R ((1 : F) ⊗ₜ[K] g j) = generators L x j) ∧ Function.Surjective Q ∧
        (∀ i y, Q (ops L x i y) = S i (Q y)) ∧
        (∀ j, Q (generators L x j) = b ((1 : F) ⊗ₜ[K] g j)) ∧
        ((Fintype.card (A × J) : ℕ) : Cardinal) ≤ Parameters.count K x ∧
        ((Fintype.card (A × J) : ℕ) : WithBot ℕ∞) ≤
          ringKrullDim (ChartRing.Ring K L n true) := by
  obtain ⟨L, hL, x, R, hnorm, hR, hker, hcoord, hgen, hcount, hdim⟩ :=
    generic_graph_chart T g hc hg he u v hlin hu hv U V hU hV
  let _ := colType L hL
  have hb : LinearMap.ker R ≤ LinearMap.ker b :=
    hker ▸ graphRelationSubmodule_le_ker b _ _ _ hbu hbv
  let Q := R.liftOfSurjective hR ⟨b, hb⟩
  have hQ (z : F ⊗[K] M) : Q (R z) = b z :=
    LinearMap.equivOfSurjective_apply hR hb
  refine ⟨L, hL, x, R, Q, hnorm, hR, hker, hcoord, hgen, ?_, ?_, ?_, hcount, hdim⟩
  · intro y
    obtain ⟨z, hz⟩ := hs y
    exact ⟨R z, (hQ z).trans hz⟩
  · intro i y
    obtain ⟨z, rfl⟩ := hR y
    rw [← hcoord, hQ, hS, hQ]
  · intro j
    rw [← hgen, hQ]

end HilbertQuarter.Mesh
